use super::*;

pub(in super::super) fn late_buffer() -> usize {
    static SIZE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *SIZE.get_or_init(|| {
        crate::test_hook!("LATE_BUFFER")
            .ok()
            .and_then(|value| value.parse().ok())
            .filter(|&size| size > 0)
            .unwrap_or(8 << 20)
    })
}

pub(in super::super) struct LateBuffer {
    pub(in super::super) entries: Vec<Cand>,
    bytes: usize,
    limit: usize,
}

impl LateBuffer {
    pub(in super::super) fn new(limit: usize) -> Self {
        Self {
            entries: Vec::new(),
            bytes: 0,
            limit,
        }
    }

    pub(in super::super) fn held(cand: &Cand) -> usize {
        std::mem::size_of::<Cand>() + cand.key.as_ref().map_or(0, EncodedState::allocated_bytes)
    }

    pub(in super::super) fn push(&mut self, cand: Cand) -> bool {
        self.bytes += Self::held(&cand);
        self.entries.push(cand);
        self.bytes >= self.limit
    }

    pub(in super::super) fn flush(
        &mut self,
        flush: &mut dyn FnMut(&mut Vec<Cand>) -> Result<(), String>,
    ) -> Result<(), String> {
        self.bytes = 0;
        flush(&mut self.entries)
    }
}
