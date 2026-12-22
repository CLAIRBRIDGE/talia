use super::*;
use row_slab::RowBlock;

impl EncodedState {
    pub(super) fn encode<'a>(state: &State<'a>) -> Self {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        let _timer = diagnostics::Timer::start();
        let mut bytes = Vec::new();
        write_varint(state.0.len() as u64, &mut bytes);
        for value in &state.0 {
            encode_value(value, &mut bytes);
        }
        crate::count!(state_encodes);
        crate::count!(state_encode_bytes, bytes.len());
        Self::from_bytes(bytes)
    }

    pub(super) fn encode_reusing(state: &State<'_>, bytes: &mut Vec<u8>) -> Self {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        let _timer = diagnostics::Timer::start();
        bytes.clear();
        write_varint(state.0.len() as u64, bytes);
        for value in &state.0 {
            encode_value(value, bytes);
        }
        crate::count!(state_encodes);
        crate::count!(state_encode_bytes, bytes.len());
        Self::from_slice(bytes)
    }

    pub(super) fn encode_tagged_reusing(state: &State<'_>, bytes: &mut Vec<u8>) -> Self {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        let _timer = diagnostics::Timer::start();
        bytes.clear();
        bytes.push(0);
        write_varint(state.0.len() as u64, bytes);
        for value in &state.0 {
            encode_value(value, bytes);
        }
        crate::count!(state_encodes);
        crate::count!(state_encode_bytes, bytes.len() - 1);
        if bytes.len() - 1 <= INLINE_STATE_BYTES {
            Self::from_slice(&bytes[1..])
        } else {
            Self::Tail(RowBlock::copy(bytes))
        }
    }

    pub(super) fn from_slice(bytes: &[u8]) -> Self {
        if bytes.len() <= INLINE_STATE_BYTES {
            let mut inline = [0; INLINE_STATE_BYTES];
            inline[..bytes.len()].copy_from_slice(bytes);
            Self::Inline {
                len: bytes.len() as u8,
                bytes: inline,
            }
        } else {
            Self::Heap(RowBlock::copy(bytes))
        }
    }

    pub(super) fn from_bytes(bytes: Vec<u8>) -> Self {
        if bytes.len() <= INLINE_STATE_BYTES {
            let mut inline = [0; INLINE_STATE_BYTES];
            inline[..bytes.len()].copy_from_slice(&bytes);
            Self::Inline {
                len: bytes.len() as u8,
                bytes: inline,
            }
        } else {
            Self::Heap(RowBlock::copy(&bytes))
        }
    }

    pub(super) fn as_bytes(&self) -> &[u8] {
        match self {
            Self::Inline { len, bytes } => &bytes[..usize::from(*len)],
            Self::Heap(bytes) => bytes,
            Self::Tail(bytes) => &bytes[1..],
        }
    }

    pub(super) fn allocated_bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            + match self {
                Self::Inline { .. } => 0,
                Self::Heap(bytes) => bytes.heap_len(),
                Self::Tail(bytes) => bytes.heap_len().saturating_sub(1),
            }
    }

    pub(super) fn block_bytes(&self) -> usize {
        self.allocated_bytes() - std::mem::size_of::<Self>()
    }

    pub(super) fn parked_heap_bytes(&self) -> usize {
        match self {
            Self::Inline { .. } => 0,
            Self::Heap(block) | Self::Tail(block) => block.parked_heap_bytes(),
        }
    }

    pub(super) fn shares_block(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Heap(left) | Self::Tail(left), Self::Heap(right) | Self::Tail(right)) => {
                left.ptr_eq(right)
            }
            _ => false,
        }
    }

    #[track_caller]
    pub(super) fn decode<'a>(&self, arena: &'a ValueArena) -> State<'a> {
        self.decode_with_strings(arena, None, false)
    }

    #[track_caller]
    pub(super) fn decode_in<'a>(&self, explorer: &Explorer<'a>) -> State<'a> {
        self.decode_with_strings(
            explorer.arena,
            Some(&explorer.cached_strings),
            !explorer.no_decode_arrays,
        )
    }

    #[track_caller]
    fn decode_with_strings<'a>(
        &self,
        arena: &'a ValueArena,
        strings: Option<&HashMap<&str, ArenaString<'a>>>,
        canonical: bool,
    ) -> State<'a> {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        let at = std::panic::Location::caller();
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        let site = crate::observe::engine_counters_on().then(|| (at, crate::clock::Instant::now()));
        let mut input = self.as_bytes();
        crate::count!(state_decodes);
        #[cfg(feature = "counters")]
        super::counters::exprs::begin_state();
        let count = read_varint(&mut input).expect("compact state has a value count") as usize;
        let mut values = super::scratch::take_state_vec(count);
        values.reserve(count);
        values.extend((0..count).map(|_| {
            decode_value(arena, &mut input, strings, canonical)
                .expect("compact state value is valid")
        }));
        assert!(input.is_empty(), "compact state has trailing bytes");
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        if let Some((at, started)) = site {
            super::codec_sites::count_decode(
                at,
                self.as_bytes().len(),
                started.elapsed().as_nanos() as u64,
            );
        }
        State(values)
    }

    pub(super) fn fingerprint_row(state: &Self) -> [u8; 16] {
        row_bytes(fingerprint(state.as_bytes()))
    }

    pub(super) fn tagged(&self, tag: u8) -> Self {
        if let Self::Tail(bytes) = self
            && bytes[0] == tag
        {
            return Self::Heap(bytes.clone());
        }
        let source = self.as_bytes();
        if source.len() < INLINE_STATE_BYTES {
            let mut inline = [0; INLINE_STATE_BYTES];
            inline[0] = tag;
            inline[1..=source.len()].copy_from_slice(source);
            return Self::Inline {
                len: (source.len() + 1) as u8,
                bytes: inline,
            };
        }
        Self::Heap(RowBlock::tagged(tag, source))
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<EncodedState>() == 24);
const _: () = assert!(std::mem::size_of::<Option<Parent>>() == 8);

impl PartialEq for EncodedState {
    fn eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl Eq for EncodedState {}

impl PartialOrd for EncodedState {
    fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
        Some(self.cmp(other))
    }
}

impl Ord for EncodedState {
    fn cmp(&self, other: &Self) -> CmpOrdering {
        self.as_bytes().cmp(other.as_bytes())
    }
}

impl Hash for EncodedState {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_bytes().hash(state);
    }
}

pub(super) fn write_varint(mut value: u64, output: &mut Vec<u8>) {
    while value >= 0x80 {
        output.push((value as u8) | 0x80);
        value >>= 7;
    }
    output.push(value as u8);
}

pub(super) fn read_varint(input: &mut &[u8]) -> Option<u64> {
    let mut value = 0u64;
    for shift in (0..=63).step_by(7) {
        let (&byte, rest) = input.split_first()?;
        *input = rest;
        value |= u64::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return Some(value);
        }
    }
    None
}

pub(super) fn encode_value<'a>(value: &Value<'a>, output: &mut Vec<u8>) {
    match value {
        Value::Int(value) => {
            output.push(0);
            write_varint((value << 1 ^ value >> 63) as u64, output);
        }
        Value::Bool(false) => output.push(1),
        Value::Bool(true) => output.push(2),
        Value::String(value) => {
            output.push(3);
            write_varint(value.len() as u64, output);
            output.extend_from_slice(value.as_bytes());
        }
        Value::Enum(owner, variant) => {
            output.push(4);
            write_varint(owner.0 as u64, output);
            write_varint(*variant as u64, output);
        }
        Value::Set(values) => {
            output.push(5);
            write_varint(values.len() as u64, output);
            for value in values.iter() {
                encode_value(value, output);
            }
        }
        Value::Map(values) => {
            output.push(6);
            write_varint(values.len() as u64, output);
            for (key, value) in values.iter() {
                encode_value(key, output);
                encode_value(value, output);
            }
        }
        Value::Record(owner, fields) => {
            output.push(7);
            write_varint(owner.0 as u64, output);
            write_varint(fields.len() as u64, output);
            for value in fields.iter() {
                encode_value(value, output);
            }
        }
        Value::Message(owner, constructor, fields) => {
            output.push(9);
            write_varint(owner.0 as u64, output);
            write_varint(constructor.len() as u64, output);
            output.extend_from_slice(constructor.as_bytes());
            write_varint(fields.len() as u64, output);
            for value in fields.iter() {
                encode_value(value, output);
            }
        }
        Value::List(values) => {
            output.push(8);
            write_varint(values.len() as u64, output);
            for value in values.iter() {
                encode_value(value, output);
            }
        }
        Value::Tuple(values) => {
            output.push(10);
            write_varint(values.len() as u64, output);
            for value in values.iter() {
                encode_value(value, output);
            }
        }
        Value::Function(_) => unreachable!("function values cannot be stored in state"),
    }
}

fn decode_value<'a>(
    arena: &'a ValueArena,
    input: &mut &[u8],
    strings: Option<&HashMap<&str, ArenaString<'a>>>,
    canonical: bool,
) -> Option<Value<'a>> {
    let (&tag, rest) = input.split_first()?;
    *input = rest;
    match tag {
        0 => {
            let value = read_varint(input)?;
            Some(Value::Int(((value >> 1) as i64) ^ -((value & 1) as i64)))
        }
        1 => Some(Value::Bool(false)),
        2 => Some(Value::Bool(true)),
        3 => {
            let length = read_varint(input)? as usize;
            let (value, rest) = input.split_at_checked(length)?;
            *input = rest;
            Some(Value::String(decode_string(
                arena,
                std::str::from_utf8(value).ok()?,
                strings,
            )))
        }
        4 => Some(Value::Enum(
            SymbolId(read_varint(input)? as usize),
            read_varint(input)? as usize,
        )),
        5 => {
            let count = read_varint(input)? as usize;
            if canonical {
                let mut values = ValueBuf::new();
                for _ in 0..count {
                    values.push(decode_value(arena, input, strings, canonical)?);
                }
                return Some(Value::Set(ValueSet::from_sorted_slice(
                    arena,
                    values.as_slice(),
                )));
            }
            let values = (0..count)
                .map(|_| decode_value(arena, input, strings, canonical))
                .collect::<Option<Vec<_>>>()?;
            Some(Value::Set(ValueSet::new(arena, values)))
        }
        6 => {
            let count = read_varint(input)? as usize;
            if canonical {
                let mut keys = ValueBuf::new();
                let mut values = ValueBuf::new();
                for _ in 0..count {
                    keys.push(decode_value(arena, input, strings, canonical)?);
                    values.push(decode_value(arena, input, strings, canonical)?);
                }
                return Some(Value::Map(ValueMap::from_sorted_slices(
                    arena,
                    keys.as_slice(),
                    values.as_slice(),
                )));
            }
            let values = (0..count)
                .map(|_| {
                    Some((
                        decode_value(arena, input, strings, canonical)?,
                        decode_value(arena, input, strings, canonical)?,
                    ))
                })
                .collect::<Option<Vec<_>>>()?;
            Some(Value::Map(ValueMap::new(arena, values)))
        }
        7 => {
            let owner = SymbolId(read_varint(input)? as usize);
            let count = read_varint(input)? as usize;
            let mut fields = ValueBuf::new();
            for _ in 0..count {
                fields.push(decode_value(arena, input, strings, canonical)?);
            }
            Some(Value::Record(
                owner,
                arena.values_from_slice(fields.as_slice()),
            ))
        }
        8 => {
            let count = read_varint(input)? as usize;
            let mut values = ValueBuf::new();
            for _ in 0..count {
                values.push(decode_value(arena, input, strings, canonical)?);
            }
            Some(Value::List(arena.values_from_slice(values.as_slice())))
        }
        9 => {
            let owner = SymbolId(read_varint(input)? as usize);
            let length = read_varint(input)? as usize;
            let (constructor, rest) = input.split_at_checked(length)?;
            *input = rest;
            let constructor = std::str::from_utf8(constructor).ok()?;
            let constructor = if arena.constructor_cache_enabled {
                decode_string(arena, constructor, strings)
            } else {
                arena.string(constructor)
            };
            let count = read_varint(input)? as usize;
            let mut fields = ValueBuf::new();
            for _ in 0..count {
                fields.push(decode_value(arena, input, strings, canonical)?);
            }
            Some(Value::Message(
                owner,
                constructor,
                arena.values_from_slice(fields.as_slice()),
            ))
        }
        10 => {
            let count = read_varint(input)? as usize;
            let mut values = ValueBuf::new();
            for _ in 0..count {
                values.push(decode_value(arena, input, strings, canonical)?);
            }
            Some(Value::Tuple(arena.values_from_slice(values.as_slice())))
        }
        _ => None,
    }
}

fn decode_string<'a>(
    arena: &'a ValueArena,
    value: &str,
    strings: Option<&HashMap<&str, ArenaString<'a>>>,
) -> ArenaString<'a> {
    strings
        .and_then(|strings| strings.get(value))
        .copied()
        .unwrap_or_else(|| arena.string(value))
}

mod fingerprint;
pub(super) use fingerprint::row_bytes;
pub(super) use fingerprint::{LongestKey, fingerprint};
pub(super) mod parts;

#[cfg(test)]
#[path = "fingerprint_tests.rs"]
mod fingerprint_tests;

impl State<'_> {
    pub fn store(&self) -> StoredState {
        StoredState(EncodedState::encode(self))
    }
}
impl StoredState {
    pub fn load<'a>(&self, arena: &'a ValueArena) -> State<'a> {
        self.0.decode(arena)
    }
}
