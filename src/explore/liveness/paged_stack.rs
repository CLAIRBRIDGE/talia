use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static FILES: AtomicU64 = AtomicU64::new(0);

pub(super) struct PagedStack {
    width: usize,
    ram: Vec<u64>,
    page: usize,
    spilled: usize,
    folder: Option<PathBuf>,
    name: &'static str,
    file: Option<(File, PathBuf)>,
    fault: Option<String>,
    pub(super) max_len: usize,
    pub(super) max_spilled: usize,
    pub(super) pages_written: u64,
    pub(super) pages_read: u64,
}

impl PagedStack {
    pub(super) fn new(
        width: usize,
        budget: usize,
        folder: Option<&Path>,
        name: &'static str,
    ) -> Self {
        let page = (budget / (16 * width)).max(1);
        PagedStack {
            width,
            ram: Vec::new(),
            page,
            spilled: 0,
            folder: folder.map(Path::to_path_buf),
            name,
            file: None,
            fault: None,
            max_len: 0,
            max_spilled: 0,
            pages_written: 0,
            pages_read: 0,
        }
    }

    pub(super) fn len(&self) -> usize {
        self.spilled + self.ram.len() / self.width
    }

    pub(super) fn fault(&self) -> Option<&str> {
        self.fault.as_deref()
    }

    pub(super) fn memory_bytes(&self) -> usize {
        self.ram.capacity() * 8
    }

    fn fail(&mut self, error: String) {
        self.fault.get_or_insert(error);
    }

    pub(super) fn push(&mut self, record: &[u64]) {
        debug_assert_eq!(record.len(), self.width);
        if self.folder.is_some() && self.ram.len() >= 2 * self.page * self.width {
            self.write_page();
        }
        self.ram.extend_from_slice(record);
        self.max_len = self.max_len.max(self.len());
    }

    fn write_page(&mut self) {
        let words = self.page * self.width;
        let offset = (self.spilled * self.width * 8) as u64;
        let written = self.open().and_then(|()| {
            let mut file: &File = &self.file.as_ref().unwrap().0;
            file.seek(SeekFrom::Start(offset))?;
            crate::explore::io_sites::count_write(
                crate::explore::io_sites::WSite::Stack,
                words * 8,
            );
            file.write_all(words_as_bytes(&self.ram[..words]))
        });
        if let Err(error) = written {
            let error = format!("cannot write the liveness {} stack: {error}", self.name);
            self.fail(error);
        }
        self.ram.drain(..words);
        self.spilled += self.page;
        self.max_spilled = self.max_spilled.max(self.spilled);
        self.pages_written += 1;
    }

    fn open(&mut self) -> std::io::Result<()> {
        if self.file.is_none() {
            let folder = self.folder.as_ref().expect("a paged stack with a folder");
            let path = folder.join(format!(
                "stack-{}-{}.bin",
                self.name,
                FILES.fetch_add(1, Ordering::Relaxed)
            ));
            let file = std::fs::OpenOptions::new()
                .read(true)
                .write(true)
                .create_new(true)
                .open(&path)?;
            self.file = Some((file, path));
        }
        Ok(())
    }

    fn read(&mut self, first: usize, out: &mut [u64]) {
        let offset = (first * self.width * 8) as u64;
        let result = match &self.file {
            Some((file, _)) => {
                let mut file: &File = file;
                file.seek(SeekFrom::Start(offset))
                    .and_then(|_| file.read_exact(words_as_bytes_mut(out)))
            }
            None => Err(std::io::Error::other("no stack file")),
        };
        if let Err(error) = result {
            out.fill(0);
            let error = format!("cannot read the liveness {} stack: {error}", self.name);
            self.fail(error);
        }
    }

    fn load(&mut self) {
        if self.ram.is_empty() && self.spilled > 0 {
            let count = self.page.min(self.spilled);
            self.spilled -= count;
            let mut words = vec![0u64; count * self.width];
            self.read(self.spilled, &mut words);
            self.ram = words;
            self.pages_read += 1;
        }
    }

    pub(super) fn top(&mut self) -> &mut [u64] {
        self.load();
        let at = self.ram.len() - self.width;
        &mut self.ram[at..]
    }

    pub(super) fn pop_into(&mut self, out: &mut [u64]) {
        self.load();
        let at = self.ram.len() - self.width;
        out.copy_from_slice(&self.ram[at..]);
        self.ram.truncate(at);
    }

    pub(super) fn truncate(&mut self, len: usize) {
        if len >= self.spilled {
            self.ram.truncate((len - self.spilled) * self.width);
        } else {
            self.ram.clear();
            self.spilled = len;
        }
    }

    pub(super) fn get(&mut self, index: usize, word: usize) -> u64 {
        if index >= self.spilled {
            self.ram[(index - self.spilled) * self.width + word]
        } else {
            let mut record = vec![0u64; self.width];
            self.read(index, &mut record);
            record[word]
        }
    }

    pub(super) fn firsts(&mut self, first: usize) -> Vec<u64> {
        let mut out = Vec::with_capacity(self.len().saturating_sub(first));
        if first < self.spilled {
            let mut words = vec![0u64; (self.spilled - first) * self.width];
            self.read(first, &mut words);
            out.extend(words.chunks(self.width).map(|record| record[0]));
        }
        let from = first.saturating_sub(self.spilled) * self.width;
        out.extend(self.ram[from..].chunks(self.width).map(|record| record[0]));
        out
    }
}

impl Drop for PagedStack {
    fn drop(&mut self) {
        if let Some((_, path)) = self.file.take() {
            let _ = std::fs::remove_file(path);
        }
    }
}

fn words_as_bytes(words: &[u64]) -> &[u8] {
    // SAFETY: u64 has no padding and every byte of it is initialized; u8 has alignment 1.
    unsafe { std::slice::from_raw_parts(words.as_ptr().cast(), words.len() * 8) }
}

fn words_as_bytes_mut(words: &mut [u64]) -> &mut [u8] {
    // SAFETY: as above; every byte pattern is a valid u64.
    unsafe { std::slice::from_raw_parts_mut(words.as_mut_ptr().cast(), words.len() * 8) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_paged_stack_pops_the_last_record_pushed_for_any_budget() {
        let folder = std::env::temp_dir().join(format!("talia-paged-stack-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        for page in 1..=4usize {
            let width = 2;
            let mut stack = PagedStack::new(width, page * 16 * width, Some(&folder), "test");
            let mut model: Vec<[u64; 2]> = Vec::new();
            let mut seed = 0x9e37_79b9_7f4a_7c15u64 ^ page as u64;
            for step in 0..20_000u64 {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                match seed % 10 {
                    0..=4 => {
                        let record = [step, seed];
                        stack.push(&record);
                        model.push(record);
                    }
                    5..=6 if !model.is_empty() => {
                        let mut out = [0; 2];
                        stack.pop_into(&mut out);
                        assert_eq!(out, model.pop().unwrap());
                    }
                    7 if !model.is_empty() => {
                        stack.top()[1] ^= 1;
                        model.last_mut().unwrap()[1] ^= 1;
                    }
                    8 => {
                        let len = (seed as usize / 16) % (model.len() + 1);
                        stack.truncate(len);
                        model.truncate(len);
                    }
                    _ if !model.is_empty() => {
                        let index = (seed as usize / 16) % model.len();
                        assert_eq!(stack.get(index, 1), model[index][1]);
                        let first = (seed as usize / 64) % (model.len() + 1);
                        let expected: Vec<u64> = model[first..].iter().map(|r| r[0]).collect();
                        assert_eq!(stack.firsts(first), expected);
                    }
                    _ => {}
                }
                assert_eq!(stack.len(), model.len());
                assert!(stack.ram.len() <= 2 * page * width + width);
            }
            assert!(stack.pages_written > 0 && stack.pages_read > 0);
            assert!(stack.fault().is_none());
        }
        let _ = std::fs::remove_dir_all(&folder);
    }
}
