#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
use super::diagnostics;
use super::{EncodedState, Fingerprint, Ordering};

pub(super) const FINGERPRINT_KEY: [u8; 16] = [
    0xf1, 0x8e, 0xbd, 0x0e, 0x39, 0x44, 0x05, 0xae, 0x61, 0x33, 0x3a, 0x33, 0x19, 0x23, 0x7c, 0xa2,
];

static FINGERPRINT_HASH: std::sync::LazyLock<polyval::Polyval> =
    std::sync::LazyLock::new(|| polyval::Polyval::new(&FINGERPRINT_KEY.into()));

pub(in crate::explore) fn fingerprint(bytes: &[u8]) -> Fingerprint {
    use polyval::universal_hash::UniversalHash;
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    let _timer = diagnostics::Timer::start();
    let mut hash = FINGERPRINT_HASH.clone();
    hash.update_padded(bytes);
    let mut length = polyval::Block::default();
    length[..8].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
    hash.update(&[length]);
    let tag: [u8; 16] = hash.finalize().into();
    let [left, right] = [&tag[..8], &tag[8..]]
        .map(|word| u64::from_le_bytes(word.try_into().expect("8 bytes of the 16-byte tag")));
    Fingerprint(left, right)
}

pub(in crate::explore) fn row_bytes(Fingerprint(left, right): Fingerprint) -> [u8; 16] {
    let mut bytes = [0; 16];
    bytes[..8].copy_from_slice(&left.to_le_bytes());
    bytes[8..].copy_from_slice(&right.to_le_bytes());
    bytes
}

#[derive(Default)]
pub(in crate::explore) struct LongestKey {
    bytes: std::sync::atomic::AtomicUsize,
    pub(super) parts: Option<PartCounts>,
}

impl LongestKey {
    pub(in crate::explore) fn for_parts(tagged: bool, arity: usize) -> Self {
        Self {
            parts: Some(PartCounts {
                tagged,
                examined: std::sync::atomic::AtomicU64::new(0),
                classified: std::sync::atomic::AtomicU64::new(0),
                cache_bytes: std::sync::atomic::AtomicUsize::new(0),
                max_lengths: (0..arity).map(|_| 0.into()).collect(),
            }),
            ..Self::default()
        }
    }

    pub(in crate::explore) fn note(&self, key: &EncodedState) {
        self.note_len(key.as_bytes().len());
    }

    pub(in crate::explore) fn note_len(&self, length: usize) {
        if length > self.bytes.load(Ordering::Relaxed) {
            self.bytes.fetch_max(length, Ordering::Relaxed);
        }
    }

    pub(in crate::explore) fn get(&self) -> usize {
        self.bytes.load(Ordering::Relaxed)
    }

    pub(in crate::explore) fn parts(&self) -> Option<&PartCounts> {
        self.parts.as_ref()
    }

    pub(in crate::explore) fn row(&self, state: &EncodedState) -> [u8; 16] {
        row_bytes(if self.parts.is_some() {
            super::parts::from_bytes(state.as_bytes(), false, |_, _| {})
        } else {
            fingerprint(state.as_bytes())
        })
    }
}

pub(in crate::explore) struct PartCounts {
    pub(in crate::explore) tagged: bool,
    examined: std::sync::atomic::AtomicU64,
    classified: std::sync::atomic::AtomicU64,
    cache_bytes: std::sync::atomic::AtomicUsize,
    max_lengths: Box<[std::sync::atomic::AtomicUsize]>,
}

pub(in crate::explore) struct CacheCharge<'a>(&'a std::sync::atomic::AtomicUsize, usize);

impl Drop for CacheCharge<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(self.1, Ordering::Relaxed);
    }
}

impl PartCounts {
    pub(in crate::explore) fn note_examined(&self, count: u64) {
        self.examined.fetch_add(count, Ordering::Relaxed);
    }

    pub(in crate::explore) fn note_classification(&self, count: u64) {
        self.classified.fetch_add(count, Ordering::Relaxed);
    }

    pub(in crate::explore) fn reserve_cache(&self, bytes: usize) -> CacheCharge<'_> {
        self.cache_bytes.fetch_add(bytes, Ordering::Relaxed);
        CacheCharge(&self.cache_bytes, bytes)
    }

    pub(in crate::explore) fn cache_bytes(&self) -> usize {
        self.cache_bytes.load(Ordering::Relaxed)
    }

    pub(in crate::explore) fn arity(&self) -> usize {
        self.max_lengths.len()
    }

    pub(in crate::explore) fn note_field(&self, field: usize, length: usize) {
        let max = &self.max_lengths[field];
        if length > max.load(Ordering::Relaxed) {
            max.fetch_max(length, Ordering::Relaxed);
        }
    }

    pub(in crate::explore) fn report(&self) -> (u64, u64, u64) {
        let inner: u64 = self
            .max_lengths
            .iter()
            .map(|length| (length.load(Ordering::Relaxed) as u64).div_ceil(16) + 1)
            .sum();
        (
            self.examined.load(Ordering::Relaxed),
            self.classified.load(Ordering::Relaxed),
            inner + self.max_lengths.len() as u64 + 1,
        )
    }
}
