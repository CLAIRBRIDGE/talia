use super::*;
use crate::explore::storage::FixedColumn;
use std::collections::HashMap as Map;
use std::io::{Seek, SeekFrom, Write};

const TAIL_BYTES: usize = 1 << 20;
const CACHE_RECORDS: usize = 4096;

pub(super) struct Extras<'a> {
    variables: usize,
    instances: Vec<ActionInstance<'a>>,
    file: File,
    path: PathBuf,
    offsets: FixedColumn<8>,
    flushed: u64,
    tail: Vec<u8>,
    fault: Option<String>,
    cache: std::sync::Mutex<Map<u32, Vec<u8>>>,
}

pub(super) struct Extra {
    pub changed: Vec<bool>,
    pub matched: Vec<usize>,
    pub concrete: Option<Vec<u8>>,
}

impl<'a> Extras<'a> {
    pub(super) fn create(
        folder: &std::path::Path,
        conditions: &[FairCondition<'a>],
        variables: usize,
    ) -> Result<Self, String> {
        let instances = conditions
            .iter()
            .map(|condition| ActionInstance {
                symbol: condition.target,
                arguments: condition.arguments.clone(),
            })
            .collect();
        Self::create_with(folder, instances, variables)
    }

    fn create_with(
        folder: &std::path::Path,
        instances: Vec<ActionInstance<'a>>,
        variables: usize,
    ) -> Result<Self, String> {
        let path = folder.join("extras.bin");
        let file = std::fs::OpenOptions::new()
            .create(true)
            .truncate(true)
            .read(true)
            .write(true)
            .open(&path)
            .map_err(|error| format!("cannot create {}: {error}", path.display()))?;
        Ok(Self {
            variables,
            instances,
            file,
            offsets: FixedColumn::<8>::create(folder.join("extras-offsets.col"))?,
            path,
            flushed: 0,
            tail: Vec::new(),
            fault: None,
            cache: std::sync::Mutex::new(Map::default()),
        })
    }

    fn head(&self) -> usize {
        8 * (self.variables.div_ceil(64) + self.instances.len().div_ceil(64)) + 4
    }

    pub(super) fn push(&mut self, edge: usize, record: &[u8]) {
        if self.fault.is_some() {
            return;
        }
        if self.offsets.len() != edge {
            self.fault = Some(format!(
                "edge {edge} out of order in the extras ({} written)",
                self.offsets.len()
            ));
            return;
        }
        let at = self.flushed + self.tail.len() as u64;
        let pushed = self.offsets.push(at.to_le_bytes());
        self.tail.extend_from_slice(record);
        let written = pushed.and_then(|()| {
            if self.tail.len() >= TAIL_BYTES {
                self.flush()
            } else {
                Ok(())
            }
        });
        if let Err(error) = written {
            self.fault = Some(error);
        }
    }

    pub(super) fn empty_record(&self) -> Vec<u8> {
        vec![0u8; self.head()]
    }

    fn flush(&mut self) -> Result<(), String> {
        let mut file = &self.file;
        crate::explore::io_sites::count_write(
            crate::explore::io_sites::WSite::Extras,
            self.tail.len(),
        );
        file.seek(SeekFrom::Start(self.flushed))
            .and_then(|_| file.write_all(&self.tail))
            .map_err(|error| format!("cannot write {}: {error}", self.path.display()))?;
        self.flushed += self.tail.len() as u64;
        self.tail.clear();
        Ok(())
    }

    pub(super) fn memory_bytes(&self) -> usize {
        self.tail.capacity()
            + self
                .cache
                .lock()
                .unwrap_or_else(|poison| poison.into_inner())
                .values()
                .map(|record| record.capacity() + 16)
                .sum::<usize>()
    }

    pub(super) fn bytes(&self) -> u64 {
        self.flushed + self.tail.len() as u64
    }

    pub(super) fn fault(&self) -> Option<&str> {
        self.fault.as_deref()
    }

    pub(super) fn get(&self, edge: u32) -> Result<Extra, String> {
        if let Some(fault) = &self.fault {
            return Err(fault.clone());
        }
        let bytes = {
            let mut cache = self
                .cache
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            match cache.get(&edge) {
                Some(bytes) => bytes.clone(),
                None => {
                    let bytes = self.read(edge)?;
                    if cache.len() >= CACHE_RECORDS {
                        cache.clear();
                    }
                    cache.insert(edge, bytes.clone());
                    bytes
                }
            }
        };
        self.parse(&bytes)
    }

    fn read(&self, edge: u32) -> Result<Vec<u8>, String> {
        let offset = |index: usize| -> Result<Option<u64>, String> {
            Ok(self.offsets.get(index)?.map(u64::from_le_bytes))
        };
        let start =
            offset(edge as usize)?.ok_or_else(|| format!("no extras for graph edge {edge}"))?;
        let end = offset(edge as usize + 1)?.unwrap_or(self.flushed + self.tail.len() as u64);
        let mut bytes = vec![0u8; (end - start) as usize];
        let on_disk = self.flushed.saturating_sub(start).min(end - start) as usize;
        if on_disk > 0 {
            edge_log::read_at(&self.file, &mut bytes[..on_disk], start)
                .map_err(|error| format!("cannot read {}: {error}", self.path.display()))?;
        }
        if on_disk < bytes.len() {
            let from = (start + on_disk as u64 - self.flushed) as usize;
            let rest = bytes.len() - on_disk;
            bytes[on_disk..].copy_from_slice(&self.tail[from..from + rest]);
        }
        Ok(bytes)
    }

    fn parse(&self, bytes: &[u8]) -> Result<Extra, String> {
        let (changed_words, matched_words) = (
            self.variables.div_ceil(64),
            self.instances.len().div_ceil(64),
        );
        let at = 8 * (changed_words + matched_words);
        if bytes.len() < at + 4 {
            return Err("a record of the extras is shorter than its fixed part".into());
        }
        let word = |first: usize, index: usize| {
            let at = first + 8 * (index / 64);
            u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) >> (index % 64) & 1 == 1
        };
        let length = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        if bytes.len() != at + 4 + length.saturating_sub(1) {
            return Err("a record of the extras has the wrong length".into());
        }
        Ok(Extra {
            changed: (0..self.variables).map(|i| word(0, i)).collect(),
            matched: (0..self.instances.len())
                .filter(|i| word(8 * changed_words, *i))
                .collect(),
            concrete: (length > 0).then(|| bytes[at + 4..].to_vec()),
        })
    }

    pub(super) fn instances_of(&self, matched: &[usize]) -> Vec<ActionInstance<'a>> {
        let mut out: Vec<ActionInstance<'a>> = Vec::new();
        for index in matched {
            let instance = &self.instances[*index];
            if !out.contains(instance) {
                out.push(instance.clone());
            }
        }
        out
    }
}

impl Drop for Extras<'_> {
    fn drop(&mut self) {
        let _ = self.file.flush();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(changed: u64, matched: [u64; 2], concrete: Option<&[u8]>) -> Vec<u8> {
        let mut bytes = Vec::new();
        for word in [changed, matched[0], matched[1]] {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        match concrete {
            Some(concrete) => {
                bytes.extend_from_slice(&(concrete.len() as u32 + 1).to_le_bytes());
                bytes.extend_from_slice(concrete);
            }
            None => bytes.extend_from_slice(&0u32.to_le_bytes()),
        }
        bytes
    }

    fn extras(name: &str) -> (Extras<'static>, PathBuf) {
        let folder =
            std::env::temp_dir().join(format!("talia-extras-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let instances = (0..70)
            .map(|n| ActionInstance {
                symbol: SymbolId(n % 2),
                arguments: vec![],
            })
            .collect();
        (Extras::create_with(&folder, instances, 3).unwrap(), folder)
    }

    #[test]
    fn records_read_back_from_the_tail_and_from_the_file() {
        let (mut extras, folder) = extras("roundtrip");
        let big = vec![7u8; 2 << 20];
        let sent = [
            record(0b101, [1 << 3 | 1, 1], None),
            record(0b010, [0, 0], Some(&[9, 8, 7, 6, 5])),
            record(0b111, [2, 0], Some(&big)),
            record(0, [0, 0], None),
        ];
        for (edge, bytes) in sent.iter().enumerate() {
            extras.push(edge, bytes);
            for (earlier, expected) in sent[..=edge].iter().enumerate() {
                let got = extras.get(earlier as u32).unwrap();
                assert_eq!(got.changed.len(), 3);
                let again = extras.read(earlier as u32).unwrap();
                assert_eq!(&again, expected, "edge {earlier} after edge {edge}");
            }
        }
        assert!(extras.fault().is_none());
        assert!(extras.flushed > 0, "the large records went to the file");
        let second = extras.get(1).unwrap();
        assert_eq!(second.changed, vec![false, true, false]);
        assert_eq!(second.concrete.as_deref(), Some(&[9u8, 8, 7, 6, 5][..]));
        let first = extras.get(0).unwrap();
        assert_eq!(first.matched, vec![0, 3, 64]);
        assert_eq!(first.changed, vec![true, false, true]);
        assert!(first.concrete.is_none());
        assert_eq!(extras.get(2).unwrap().concrete.unwrap().len(), 2 << 20);
        assert_eq!(extras.empty_record().len(), 28);
        assert!(extras.get(4).is_err(), "no record for an edge not pushed");
        let _ = std::fs::remove_dir_all(folder);
    }

    #[test]
    fn an_edge_out_of_order_is_a_fault() {
        let (mut extras, folder) = extras("order");
        extras.push(0, &record(0, [0, 0], None));
        extras.push(2, &record(0, [0, 0], None));
        assert!(extras.fault().unwrap().contains("out of order"));
        assert!(extras.get(0).is_err());
        let _ = std::fs::remove_dir_all(folder);
    }
}
