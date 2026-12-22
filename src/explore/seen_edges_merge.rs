use super::*;

pub(super) fn pack(row: EdgeRow) -> Cand {
    let key = row
        .target_key
        .as_ref()
        .map_or(&[][..], EncodedState::as_bytes);
    let mut bytes = Vec::with_capacity(4 + key.len() + row.payload.len());
    bytes.extend_from_slice(&(key.len() as u32).to_le_bytes());
    bytes.extend_from_slice(key);
    bytes.extend_from_slice(&row.payload);
    Cand {
        fp: row.target_fp,
        position: row.source,
        t: row.t,
        token: 0,
        key: Some(EncodedState::from_bytes(bytes)),
    }
}

pub(super) fn split(cand: &Cand) -> (&[u8], &[u8]) {
    let bytes = cand.key.as_ref().map_or(&[][..], EncodedState::as_bytes);
    let length = bytes
        .first_chunk::<4>()
        .map_or(0, |prefix| u32::from_le_bytes(*prefix) as usize);
    let rest = bytes.get(4..).unwrap_or(&[]);
    rest.split_at(length.min(rest.len()))
}

pub(super) fn spool_order(left: &Cand, right: &Cand) -> Cmp {
    left.fp
        .cmp(&right.fp)
        .then_with(|| split(left).0.cmp(split(right).0))
        .then_with(|| (left.position, left.t).cmp(&(right.position, right.t)))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Order {
    Spool,
    Source,
}

struct Head {
    cand: Cand,
    stream: usize,
    order: Order,
}

impl Head {
    fn order(&self, other: &Self) -> Cmp {
        let cand = match self.order {
            Order::Source => {
                (self.cand.position, self.cand.t).cmp(&(other.cand.position, other.cand.t))
            }
            Order::Spool => spool_order(&self.cand, &other.cand),
        };
        cand.then_with(|| self.stream.cmp(&other.stream))
    }
}

impl PartialEq for Head {
    fn eq(&self, other: &Self) -> bool {
        self.order(other) == Cmp::Equal
    }
}
impl Eq for Head {}
impl PartialOrd for Head {
    fn partial_cmp(&self, other: &Self) -> Option<Cmp> {
        Some(self.cmp(other))
    }
}
impl Ord for Head {
    fn cmp(&self, other: &Self) -> Cmp {
        self.order(other)
    }
}

pub(super) struct Merge<'f> {
    readers: Vec<SegmentReader<'f>>,
    heap: BinaryHeap<Reverse<Head>>,
    order: Order,
}

impl<'f> Merge<'f> {
    pub(super) fn new(
        file: &'f File,
        path: &'f Path,
        segments: &[Segment],
        by_source: bool,
    ) -> Result<Self, String> {
        let order = if by_source {
            Order::Source
        } else {
            Order::Spool
        };
        Self::with_order(file, path, segments, order, true)
    }

    pub(super) fn with_order(
        file: &'f File,
        path: &'f Path,
        segments: &[Segment],
        order: Order,
        exact: bool,
    ) -> Result<Self, String> {
        let mut readers: Vec<SegmentReader<'f>> = segments
            .iter()
            .map(|segment| SegmentReader::new(file, path, exact, *segment))
            .collect();
        let mut heap = BinaryHeap::new();
        for (stream, reader) in readers.iter_mut().enumerate() {
            if let Some(cand) = reader.next()? {
                heap.push(Reverse(Head {
                    cand,
                    stream,
                    order,
                }));
            }
        }
        Ok(Self {
            readers,
            heap,
            order,
        })
    }

    pub(super) fn next(&mut self) -> Result<Option<Cand>, String> {
        let Some(Reverse(head)) = self.heap.pop() else {
            return Ok(None);
        };
        if let Some(cand) = self.readers[head.stream].next()? {
            self.heap.push(Reverse(Head {
                cand,
                stream: head.stream,
                order: self.order,
            }));
        }
        Ok(Some(head.cand))
    }

    pub(super) fn owned_bytes(&self) -> usize {
        self.readers
            .iter()
            .fold(0usize, |sum, reader| {
                sum.saturating_add(reader.owned_bytes())
            })
            .saturating_add(self.heap.capacity() * std::mem::size_of::<Reverse<Head>>())
    }
}
