use super::*;
use polyval::{Polyval, universal_hash::UniversalHash};

const OUTER_KEY: [u8; 16] = 0xb52a1ce7c588322011efe99554143954u128.to_be_bytes();
const FIELD_KEY: [u8; 16] = 0x83058e693adf249a3779cd2b55f16ccau128.to_be_bytes();
static OUTER: std::sync::LazyLock<Polyval> =
    std::sync::LazyLock::new(|| Polyval::new(&OUTER_KEY.into()));
static FIELD: std::sync::LazyLock<Polyval> =
    std::sync::LazyLock::new(|| Polyval::new(&FIELD_KEY.into()));

fn digest(bytes: &[u8]) -> [u8; 16] {
    let mut hash = FIELD.clone();
    hash.update_padded(bytes);
    hash.update(&[(bytes.len() as u64 as u128).to_le_bytes().into()]);
    hash.finalize().into()
}

pub(in crate::explore) struct StateParts {
    hash: Polyval,
    fields: usize,
}

impl StateParts {
    fn new(fields: usize) -> Self {
        Self {
            hash: OUTER.clone(),
            fields,
        }
    }

    pub(in crate::explore) fn finish(&self, tag: u8) -> Fingerprint {
        let mut last = [0u8; 16];
        last[..8].copy_from_slice(&(self.fields as u64).to_le_bytes());
        last[8] = tag;
        let mut hash = self.hash.clone();
        hash.update(&[last.into()]);
        let sum = u128::from_le_bytes(hash.finalize().into());
        Fingerprint(sum as u64, (sum >> 64) as u64)
    }
}

pub(in crate::explore) fn from_bytes(
    mut bytes: &[u8],
    tagged: bool,
    mut note: impl FnMut(usize, usize),
) -> Fingerprint {
    let tag = if tagged {
        let (tag, rest) = bytes.split_first().expect("a tagged state has a tag");
        assert!(*tag <= 1, "a state key tag is 0 or 1");
        bytes = rest;
        *tag
    } else {
        0
    };
    let fields = read_varint(&mut bytes).expect("a state has a field count") as usize;
    let mut parts = StateParts::new(fields);
    for i in 0..fields {
        let rest = skip_value(bytes).expect("a state field has canonical framing");
        let len = bytes.len() - rest.len();
        note(i, len);
        parts.hash.update(&[digest(&bytes[..len]).into()]);
        bytes = rest;
    }
    assert!(bytes.is_empty(), "compact state has trailing bytes");
    parts.finish(tag)
}

fn skip_value(mut bytes: &[u8]) -> Option<&[u8]> {
    let (tag, rest) = bytes.split_first()?;
    bytes = rest;
    let count = match tag {
        0 => {
            read_varint(&mut bytes)?;
            return Some(bytes);
        }
        1 | 2 => return Some(bytes),
        3 => {
            let length = read_varint(&mut bytes)? as usize;
            return bytes.get(length..);
        }
        4 => {
            read_varint(&mut bytes)?;
            read_varint(&mut bytes)?;
            return Some(bytes);
        }
        5 | 8 | 10 => read_varint(&mut bytes)?,
        6 => read_varint(&mut bytes)?.checked_mul(2)?,
        7 | 9 => {
            read_varint(&mut bytes)?;
            if *tag == 9 {
                let length = read_varint(&mut bytes)? as usize;
                bytes = bytes.get(length..)?;
            }
            read_varint(&mut bytes)?
        }
        _ => return None,
    };
    for _ in 0..count {
        bytes = skip_value(bytes)?;
    }
    Some(bytes)
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
struct Sizes {
    hist: [[u64; super::codec_sites::CLASSES]; super::codec_sites::POSITIONS],
    max: [u64; super::codec_sites::POSITIONS],
}

#[path = "parts_cache.rs"]
mod cache;
#[cfg(test)]
use cache::NARROW_FIELD_BYTES;
pub(in crate::explore) use cache::set_field_cache;
use cache::{SLOT_BYTES, SLOTS, budget, max_field};
const CONSTRAINT_SLOTS: usize = 64;
const MAX_CONSTRAINT_BYTES: usize = 2048;

struct Field {
    identity: [u64; 4],
    digest: [u8; 16],
    bytes: Box<[u8]>,
}

const _: () = assert!(std::mem::size_of::<Option<Field>>() <= 64);

pub(in crate::explore) struct Memo {
    context: (u64, u64),
    hasher: Builder,
    entries: Box<[Option<Field>]>,
    hits: u64,
    misses: u64,
    oversized: u64,
    max_field: usize,
    budget: usize,
    held_bytes: usize,
    hand: usize,
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    sizes: Option<Box<Sizes>>,
    encoded: u64,
    materialized: u64,
    materialized_bytes: u64,
    deferred: Option<Box<Deferred>>,
    constraints: Option<Box<[Option<ConstraintEntry>]>>,
    constraint_lookups: u64,
    constraint_hits: u64,
}

enum Piece {
    Cache(usize),
    Scratch(std::ops::Range<usize>),
}

struct Deferred {
    touched: [u64; SLOTS],
    pieces: Vec<Piece>,
    prefix: usize,
    length: usize,
}

struct ConstraintEntry {
    key: Fingerprint,
    failed: Vec<String>,
}

#[cfg(feature = "native")]
type Builder = rustc_hash::FxBuildHasher;
#[cfg(not(feature = "native"))]
type Builder = std::collections::hash_map::RandomState;

impl Memo {
    pub(in crate::explore) fn new(arena: &ArenaStorage) -> Self {
        Self {
            context: arena.cache_context(),
            hasher: Builder::default(),
            entries: std::iter::repeat_with(|| None).take(SLOTS).collect(),
            hits: 0,
            misses: 0,
            oversized: 0,
            max_field: max_field(),
            budget: budget(),
            held_bytes: 0,
            hand: 0,
            #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
            sizes: crate::observe::engine_counters_on().then(|| {
                Box::new(Sizes {
                    hist: [[0; super::codec_sites::CLASSES]; super::codec_sites::POSITIONS],
                    max: [0; super::codec_sites::POSITIONS],
                })
            }),
            encoded: 0,
            materialized: 0,
            materialized_bytes: 0,
            deferred: None,
            constraints: None,
            constraint_lookups: 0,
            constraint_hits: 0,
        }
    }

    pub(in crate::explore) fn max_heap_bytes() -> usize {
        budget() + SLOTS * SLOT_BYTES
    }

    pub(in crate::explore) fn deferred_heap_bytes(arity: usize, constraints: bool) -> usize {
        std::mem::size_of::<Deferred>()
            + arity * std::mem::size_of::<Piece>()
            + usize::from(constraints)
                * CONSTRAINT_SLOTS
                * (std::mem::size_of::<Option<ConstraintEntry>>() + MAX_CONSTRAINT_BYTES + 16)
    }

    pub(in crate::explore) fn encode(
        &mut self,
        state: &State<'_>,
        tagged: bool,
        arena: &ArenaStorage,
        bytes: &mut Vec<u8>,
        mut note: impl FnMut(usize, usize),
    ) -> (EncodedState, StateParts) {
        let parts = self.collect(state, tagged, arena, bytes, &mut note, false);
        let raw_len = bytes.len() - usize::from(tagged);
        self.note_materialized(raw_len);
        let encoded = if tagged && raw_len > INLINE_STATE_BYTES {
            EncodedState::Tail(RowBlock::copy(bytes))
        } else {
            EncodedState::from_slice(&bytes[usize::from(tagged)..])
        };
        (encoded, parts)
    }

    pub(in crate::explore) fn defer(
        &mut self,
        state: &State<'_>,
        arena: &ArenaStorage,
        bytes: &mut Vec<u8>,
        mut note: impl FnMut(usize, usize),
    ) -> (StateParts, usize) {
        self.deferred.get_or_insert_with(|| {
            Box::new(Deferred {
                touched: [0; SLOTS],
                pieces: Vec::with_capacity(state.0.len()),
                prefix: 0,
                length: 0,
            })
        });
        let parts = self.collect(state, false, arena, bytes, &mut note, true);
        (parts, self.deferred.as_ref().unwrap().length)
    }

    fn collect(
        &mut self,
        state: &State<'_>,
        tagged: bool,
        arena: &ArenaStorage,
        bytes: &mut Vec<u8>,
        note: &mut impl FnMut(usize, usize),
        defer: bool,
    ) -> StateParts {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        let _timer = diagnostics::Timer::start();
        let context = arena.cache_context();
        if self.context != context {
            self.entries.fill_with(|| None);
            self.held_bytes = 0;
            self.context = context;
        }
        bytes.clear();
        if tagged {
            bytes.push(0);
        }
        write_varint(state.0.len() as u64, bytes);
        self.encoded += 1;
        if defer {
            let deferred = self.deferred.as_mut().unwrap();
            deferred.pieces.clear();
            deferred.prefix = bytes.len();
            deferred.length = bytes.len();
        }
        let mut parts = StateParts::new(state.0.len());
        for (i, value) in state.0.iter().enumerate() {
            let (digest, len) = self.field(*value, arena, bytes, defer);
            #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
            if let Some(sizes) = self.sizes.as_mut()
                && i < super::codec_sites::POSITIONS
            {
                sizes.hist[i][super::codec_sites::class_of(len)] += 1;
                sizes.max[i] = sizes.max[i].max(len as u64);
            }
            note(i, len);
            parts.hash.update(&[digest.into()]);
        }
        parts
    }

    fn note_materialized(&mut self, raw_len: usize) {
        self.materialized += 1;
        self.materialized_bytes += raw_len as u64;
        crate::count!(state_encodes);
        crate::count!(state_encode_bytes, raw_len);
    }

    pub(in crate::explore) fn materialize(&mut self, scratch: &[u8]) -> EncodedState {
        let deferred = self
            .deferred
            .as_ref()
            .expect("a deferred state is prepared");
        let pieces = std::iter::once(&scratch[..deferred.prefix]).chain(
            deferred.pieces.iter().map(|piece| match piece {
                Piece::Cache(at) => self.entries[*at].as_ref().unwrap().bytes.as_ref(),
                Piece::Scratch(range) => &scratch[range.clone()],
            }),
        );
        let len = deferred.length;
        let encoded = if len > INLINE_STATE_BYTES {
            EncodedState::Heap(RowBlock::from_parts(len, pieces))
        } else {
            let mut bytes = [0; INLINE_STATE_BYTES];
            let mut at = 0;
            for piece in pieces {
                let end = at + piece.len();
                bytes[at..end].copy_from_slice(piece);
                at = end;
            }
            debug_assert_eq!(at, len);
            EncodedState::Inline {
                len: len as u8,
                bytes,
            }
        };
        self.note_materialized(len);
        encoded
    }

    fn field(
        &mut self,
        value: Value<'_>,
        arena: &ArenaStorage,
        bytes: &mut Vec<u8>,
        defer: bool,
    ) -> ([u8; 16], usize) {
        use std::hash::BuildHasher;
        let slot = if value.storage_arena().is_some() && arena.owns(&value) {
            let identity = value.cache_identity();
            let index = self.hasher.hash_one(identity) as usize % SLOTS;
            let entry = &mut self.entries[index];
            if let Some(field) = entry.as_ref().filter(|entry| entry.identity == identity) {
                self.hits += 1;
                if defer {
                    let deferred = self.deferred.as_mut().unwrap();
                    deferred.touched[index] = self.encoded;
                    deferred.pieces.push(Piece::Cache(index));
                    deferred.length += field.bytes.len();
                } else {
                    bytes.extend_from_slice(&field.bytes);
                }
                return (field.digest, field.bytes.len());
            }
            self.misses += 1;
            Some((index, identity))
        } else {
            None
        };
        let start = bytes.len();
        encode_value(&value, bytes);
        let field = &bytes[start..];
        let digest = digest(field);
        if let Some((index, identity)) = slot {
            let held = defer && self.deferred.as_ref().unwrap().touched[index] == self.encoded;
            if field.len() <= self.max_field && field.len() <= self.budget {
                if !held {
                    let fields = Field {
                        identity,
                        digest,
                        bytes: field.into(),
                    };
                    if !self.insert(index, fields, defer) {
                        self.oversized += 1;
                    }
                }
            } else {
                self.oversized += 1;
            }
        }
        if defer {
            let deferred = self.deferred.as_mut().unwrap();
            deferred.pieces.push(Piece::Scratch(start..bytes.len()));
            deferred.length += field.len();
        }
        (digest, field.len())
    }

    fn insert(&mut self, index: usize, field: Field, defer: bool) -> bool {
        if let Some(old) = self.entries[index].take() {
            self.held_bytes -= old.bytes.len();
        }
        let size = field.bytes.len();
        let mut swept = 0;
        while self.held_bytes + size > self.budget && swept < SLOTS {
            let at = self.hand;
            self.hand = (self.hand + 1) % SLOTS;
            swept += 1;
            let in_use = defer && self.deferred.as_ref().unwrap().touched[at] == self.encoded;
            if !in_use && let Some(old) = self.entries[at].take() {
                self.held_bytes -= old.bytes.len();
            }
        }
        if self.held_bytes + size > self.budget {
            return false;
        }
        self.held_bytes += size;
        self.entries[index] = Some(field);
        true
    }

    pub(in crate::explore) fn classify(
        &mut self,
        key: Fingerprint,
        build: impl FnOnce() -> Result<Vec<String>, RuntimeError>,
    ) -> Result<Vec<String>, RuntimeError> {
        self.constraint_lookups += 1;
        let entries = self.constraints.get_or_insert_with(|| {
            std::iter::repeat_with(|| None)
                .take(CONSTRAINT_SLOTS)
                .collect()
        });
        let at = (key.0 ^ key.1) as usize % CONSTRAINT_SLOTS;
        let slot = &mut entries[at];
        if let Some(entry) = slot.as_ref().filter(|entry| entry.key == key) {
            self.constraint_hits += 1;
            crate::count!(classification_cache_hits);
            return Ok(entry.failed.clone());
        }
        let failed = build()?;
        let capacity = failed.len() * std::mem::size_of::<String>()
            + failed.iter().map(String::len).sum::<usize>();
        if capacity <= MAX_CONSTRAINT_BYTES {
            *slot = None;
            *slot = Some(ConstraintEntry {
                key,
                failed: failed.clone(),
            });
        }
        Ok(failed)
    }

    pub(in crate::explore) fn report(&mut self, base: usize) {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        if let Some(sizes) = self.sizes.as_mut() {
            super::codec_sites::flush_field_sizes(&mut sizes.hist, &mut sizes.max);
        }
        if self.encoded != 0 {
            crate::observe::engine_event("incremental_encoding", || {
                serde_json::json!({
                    "chunk_base": base,
                    "successors": self.encoded,
                    "digest_cache_hits": self.hits,
                    "digest_cache_misses": self.misses,
                    "oversized_fields": self.oversized,
                    "materialized": self.materialized,
                    "materialized_bytes": self.materialized_bytes,
                    "classification_lookups": self.constraint_lookups,
                    "classification_hits": self.constraint_hits,
                    "cache_capacity_bytes": Self::max_heap_bytes(),
                })
            });
        }
    }

    pub(in crate::explore) fn examined(&self) -> u64 {
        self.encoded
    }

    pub(in crate::explore) fn classification_examined(&self) -> u64 {
        self.constraint_lookups
    }
}

#[cfg(test)]
#[path = "parts_tests.rs"]
mod tests;
