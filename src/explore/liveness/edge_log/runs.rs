use super::*;

pub(super) enum Input {
    Run(std::io::BufReader<File>, PathBuf),
    Memory(std::vec::IntoIter<Pending>),
}

impl Input {
    pub(super) fn open(path: &PathBuf) -> Result<Self, String> {
        let file = File::open(path)
            .map_err(|error| format!("cannot open edge run {}: {error}", path.display()))?;
        Ok(Self::Run(std::io::BufReader::new(file), path.clone()))
    }

    pub(super) fn next(&mut self) -> Result<Option<Pending>, String> {
        match self {
            Self::Memory(records) => Ok(records.next()),
            Self::Run(reader, path) => {
                let mut bytes = [0u8; 20];
                match reader.read_exact(&mut bytes) {
                    Ok(()) => Ok(Some(std::array::from_fn(|word| u32_at(&bytes, 4 * word)))),
                    Err(error) if error.kind() == std::io::ErrorKind::UnexpectedEof => Ok(None),
                    Err(error) => Err(format!("cannot read edge run {}: {error}", path.display())),
                }
            }
        }
    }
}

pub(super) fn merge(
    inputs: &mut [Input],
    mut emit: impl FnMut(Pending) -> Result<(), String>,
) -> Result<(), String> {
    let mut heads = std::collections::BinaryHeap::new();
    for (index, input) in inputs.iter_mut().enumerate() {
        if let Some(record) = input.next()? {
            heads.push(std::cmp::Reverse((record[0], index, record)));
        }
    }
    while let Some(std::cmp::Reverse((_, index, record))) = heads.pop() {
        emit(record)?;
        if let Some(next) = inputs[index].next()? {
            heads.push(std::cmp::Reverse((next[0], index, next)));
        }
    }
    Ok(())
}

pub(super) struct RunWriter<'p> {
    writer: std::io::BufWriter<crate::explore::io_sites::Counted<File>>,
    path: &'p PathBuf,
}

impl<'p> RunWriter<'p> {
    pub(super) fn create(path: &'p PathBuf) -> Result<Self, String> {
        let creating = crate::clock::Instant::now();
        let file = OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(path)
            .map_err(|error| format!("cannot create edge run {}: {error}", path.display()))?;
        crate::explore::io_sites::count_file(
            crate::explore::io_sites::WSite::EdgeRun,
            creating.elapsed(),
        );
        Ok(Self {
            writer: std::io::BufWriter::new(crate::explore::io_sites::Counted {
                inner: file,
                site: crate::explore::io_sites::WSite::EdgeRun,
            }),
            path,
        })
    }

    pub(super) fn write(&mut self, record: &Pending) -> Result<(), String> {
        for word in record {
            self.writer
                .write_all(&word.to_le_bytes())
                .map_err(|error| {
                    format!("cannot write edge run {}: {error}", self.path.display())
                })?;
        }
        Ok(())
    }

    pub(super) fn finish(mut self) -> Result<(), String> {
        self.writer
            .flush()
            .map_err(|error| format!("cannot write edge run {}: {error}", self.path.display()))
    }
}
