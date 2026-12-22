use super::*;

pub(in super::super) struct RunReader<'m> {
    meta: &'m RunMeta,
    file: File,
    page: usize,
    entries: std::vec::IntoIter<RunEntry>,
    entries_capacity: usize,
    read: u64,
}

impl<'m> RunReader<'m> {
    pub(in super::super) fn open(meta: &'m RunMeta) -> Result<Self, String> {
        Ok(Self {
            meta,
            file: meta.open_checked()?,
            page: 0,
            entries: Vec::new().into_iter(),
            entries_capacity: 0,
            read: 0,
        })
    }

    pub(in super::super) fn next(&mut self) -> Result<Option<RunEntry>, String> {
        loop {
            if let Some(entry) = self.entries.next() {
                self.read += 1;
                return Ok(Some(entry));
            }
            if self.page == self.meta.page_count() {
                if self.read != self.meta.entries {
                    return Err(damaged(
                        &self.meta.path,
                        format!(
                            "{} entries read where {} were written",
                            self.read, self.meta.entries
                        ),
                    ));
                }
                return Ok(None);
            }
            self.entries = Vec::new().into_iter();
            let entries = self.meta.read_page(&self.file, self.page)?;
            self.page += 1;
            self.entries_capacity = entries.capacity();
            self.entries = entries.into_iter();
        }
    }

    pub(in super::super) fn entry_backing_bytes(&self) -> usize {
        self.entries_capacity * std::mem::size_of::<RunEntry>()
    }
}
