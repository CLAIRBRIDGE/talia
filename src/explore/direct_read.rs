use super::*;

pub(in crate::explore) struct DirectReader {
    blocks: mpsc::Receiver<io::Result<(Block, usize)>>,
    give_back: mpsc::Sender<Block>,
    current: Option<(Block, usize)>,
    at: usize,
    ended: bool,
}

impl DirectReader {
    pub(in crate::explore) fn open(path: &Path, length: u64) -> io::Result<Self> {
        Self::open_with(path, length, refused_for_test())
    }

    pub(in crate::explore) fn open_with(
        path: &Path,
        length: u64,
        refuse: bool,
    ) -> io::Result<Self> {
        let (file, direct) = open(path, false, refuse)?;
        let (blocks, receive) = mpsc::sync_channel(1);
        let (give_back, returned) = mpsc::channel();
        let path = path.to_path_buf();
        thread::Builder::new()
            .name("talia-direct-read".into())
            .spawn(move || read_blocks(file, &path, direct, length, &blocks, &returned))
            .map_err(io::Error::other)?;
        Ok(Self {
            blocks: receive,
            give_back,
            current: None,
            at: 0,
            ended: false,
        })
    }
}

impl Read for DirectReader {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        loop {
            if let Some((block, length)) = &self.current
                && self.at < *length
            {
                let count = (length - self.at).min(out.len());
                out[..count].copy_from_slice(&block.get()[self.at..self.at + count]);
                self.at += count;
                return Ok(count);
            }
            if let Some((block, _)) = self.current.take() {
                let _ = self.give_back.send(block);
            }
            if self.ended || out.is_empty() {
                return Ok(0);
            }
            match self.blocks.recv() {
                Ok(Ok(block)) => {
                    self.current = Some(block);
                    self.at = 0;
                }
                Ok(Err(error)) => {
                    self.ended = true;
                    return Err(error);
                }
                Err(_) => self.ended = true,
            }
        }
    }
}

fn read_blocks(
    mut file: File,
    path: &Path,
    mut direct: bool,
    length: u64,
    blocks: &mpsc::SyncSender<io::Result<(Block, usize)>>,
    returned: &mpsc::Receiver<Block>,
) {
    crate::ledger_scope!(Storage);
    let mut at = 0u64;
    while at < length {
        let mut block = match returned.try_recv().map_or_else(|_| Block::new(), Ok) {
            Ok(block) => block,
            Err(error) => {
                let _ = blocks.send(Err(error));
                return;
            }
        };
        let want = (length - at).min(BLOCK as u64) as usize;
        let result = read_block(&mut file, path, &mut direct, at, &mut block, want);
        let failed = result.is_err();
        if blocks.send(result.map(|()| (block, want))).is_err() || failed {
            return;
        }
        at += want as u64;
    }
}

fn read_block(
    file: &mut File,
    path: &Path,
    direct: &mut bool,
    at: u64,
    block: &mut Block,
    want: usize,
) -> io::Result<()> {
    let mut filled = 0;
    while filled < want {
        let end = if *direct {
            want.next_multiple_of(ALIGN)
        } else {
            want
        };
        match file.read(&mut block.get_mut()[filled..end]) {
            Ok(0) => {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    format!("{} ends before its length", path.display()),
                ));
            }
            Ok(count) => filled += count.min(want - filled),
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            Err(error) if *direct && refuses_direct(&error) => {
                fell_back(path, &error);
                *direct = false;
                let mut again = File::open(path)?;
                again.seek(SeekFrom::Start(at + filled as u64))?;
                *file = again;
            }
            Err(error) => return Err(error),
        }
    }
    Ok(())
}
