use super::order::order;
use super::*;
use crate::explore::encoding::{encode_value, write_varint};

#[derive(Clone, Debug, Default)]
pub(super) struct Tables {
    owners: Vec<(SymbolId, usize, usize)>,
    width: usize,
    count: usize,
    rows: Vec<u16>,
    set_of: Vec<u8>,
    pub(super) sets: Vec<SetRow>,
}

#[derive(Clone, Debug)]
pub(super) struct SetRow {
    pub(super) offset: usize,
    pub(super) owner: SymbolId,
    pub(super) members: Vec<u16>,
}

#[derive(Clone, Copy)]
pub(super) struct Ren<'t> {
    owners: &'t [(SymbolId, usize, usize)],
    pub(super) row: &'t [u16],
}

impl Ren<'_> {
    #[inline]
    pub(super) fn slot(&self, owner: SymbolId) -> Option<(usize, usize)> {
        self.owners
            .iter()
            .find(|slot| slot.0 == owner)
            .map(|slot| (slot.1, slot.2))
    }

    #[inline]
    pub(super) fn image(&self, owner: SymbolId, variant: usize) -> usize {
        match self.slot(owner) {
            Some((offset, count)) if variant < count => usize::from(self.row[offset + variant]),
            _ => variant,
        }
    }
}

impl Tables {
    pub(super) fn owned_buffer_bytes(&self) -> usize {
        let rows = vec_bytes(&self.owners)
            .saturating_add(vec_bytes(&self.rows))
            .saturating_add(vec_bytes(&self.set_of))
            .saturating_add(vec_bytes(&self.sets));
        self.sets
            .iter()
            .fold(rows, |sum, set| sum.saturating_add(vec_bytes(&set.members)))
    }

    pub(super) fn new(sets: &[SetSpec], group: &[BTreeMap<(SymbolId, usize), usize>]) -> Self {
        let mut tables = Self::default();
        for set in sets {
            if !tables.owners.iter().any(|slot| slot.0 == set.owner) {
                tables.owners.push((set.owner, tables.width, set.variants));
                tables.width += set.variants;
            }
        }
        tables.set_of = vec![0; tables.width];
        for (index, set) in sets.iter().enumerate() {
            let offset = tables.offset(set.owner);
            let mut members = set
                .members
                .iter()
                .map(|member| u16::try_from(*member).expect("enum variant fits u16"))
                .collect::<Vec<_>>();
            members.sort_unstable();
            for member in &members {
                tables.set_of[offset + usize::from(*member)] =
                    u8::try_from(index + 1).expect("fewer than 255 symmetric sets");
            }
            tables.sets.push(SetRow {
                offset,
                owner: set.owner,
                members,
            });
        }
        tables.count = group.len();
        for permutation in group {
            let start = tables.rows.len();
            for (_, _, count) in &tables.owners {
                tables
                    .rows
                    .extend((0..*count).map(|variant| variant as u16));
            }
            for ((owner, from), to) in permutation {
                let offset = tables.offset(*owner);
                tables.rows[start + offset + from] = u16::try_from(*to).unwrap();
            }
        }
        tables
    }

    fn offset(&self, owner: SymbolId) -> usize {
        self.owners.iter().find(|slot| slot.0 == owner).unwrap().1
    }

    pub(super) fn row(&self, index: usize) -> &[u16] {
        &self.rows[index * self.width..(index + 1) * self.width]
    }

    pub(super) fn ren<'t>(&'t self, row: &'t [u16]) -> Ren<'t> {
        Ren {
            owners: &self.owners,
            row,
        }
    }

    fn count(&self) -> usize {
        self.count
    }

    pub(super) fn least(
        &self,
        identity: usize,
        state: &State<'_>,
        concrete: &[u8],
        work: &mut Work,
    ) -> (Vec<u8>, u64) {
        work.least.reset(concrete, Goal::Least);
        for index in (0..self.count()).filter(|index| *index != identity) {
            candidate(
                state,
                self.ren(self.row(index)),
                &mut work.least,
                &mut work.scratch,
            );
        }
        (
            std::mem::take(&mut work.least.best),
            self.count().saturating_sub(1) as u64,
        )
    }

    pub(super) fn first_equal(
        &self,
        state: &State<'_>,
        target: &[u8],
        work: &mut Work,
    ) -> Option<usize> {
        work.equal.reset(target, Goal::Equal);
        (0..self.count()).find(|index| {
            candidate(
                state,
                self.ren(self.row(*index)),
                &mut work.equal,
                &mut work.scratch,
            )
        })
    }

    pub(super) fn mentions(&self, value: &Value<'_>, set: Option<usize>) -> bool {
        match value {
            Value::Enum(owner, variant) => self.owners.iter().any(|(id, offset, count)| {
                *id == *owner && *variant < *count && {
                    let holder = self.set_of[offset + variant];
                    holder != 0 && set.is_none_or(|set| usize::from(holder) == set + 1)
                }
            }),
            Value::Record(_, items)
            | Value::Message(_, _, items)
            | Value::Tuple(items)
            | Value::List(items) => items.iter().any(|item| self.mentions(item, set)),
            Value::Set(members) => members.iter().any(|member| self.mentions(member, set)),
            Value::Map(map) => map
                .iter()
                .any(|(key, item)| self.mentions(key, set) || self.mentions(item, set)),
            Value::Int(_) | Value::Bool(_) | Value::String(_) | Value::Function(_) => false,
        }
    }
}

#[derive(Default)]
pub(super) struct Work {
    pub(super) scratch: Vec<u32>,
    pub(super) least: Sink,
    pub(super) equal: Sink,
    pub(super) prune: super::prune::Buffers,
}

impl Work {
    pub(super) fn owned_buffer_bytes(&self) -> usize {
        vec_bytes(&self.scratch)
            .saturating_add(self.least.out.capacity())
            .saturating_add(self.least.best.capacity())
            .saturating_add(self.equal.out.capacity())
            .saturating_add(self.equal.best.capacity())
            .saturating_add(self.prune.owned_buffer_bytes())
    }
}

thread_local! {
    pub(super) static WORK: std::cell::RefCell<Work> = std::cell::RefCell::default();
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum Goal {
    #[default]
    Least,
    Equal,
}

#[derive(Default)]
pub(super) struct Sink {
    out: Vec<u8>,
    pub(super) best: Vec<u8>,
    checked: usize,
    less: bool,
    goal: Goal,
}

impl Sink {
    pub(super) fn reset(&mut self, best: &[u8], goal: Goal) {
        self.best.clear();
        self.best.extend_from_slice(best);
        self.goal = goal;
    }

    #[inline]
    fn keep(&mut self) -> bool {
        if self.less {
            return true;
        }
        let written = self.out.len();
        let common = written.min(self.best.len());
        if self.checked < common {
            match self.out[self.checked..common].cmp(&self.best[self.checked..common]) {
                CmpOrdering::Equal => self.checked = common,
                CmpOrdering::Less if self.goal == Goal::Least => {
                    self.less = true;
                    return true;
                }
                _ => return false,
            }
        }
        written <= self.best.len()
    }

    fn finish(&mut self) -> bool {
        if !self.keep() {
            return false;
        }
        match self.goal {
            Goal::Equal => self.out.len() == self.best.len(),
            Goal::Least => {
                let below = self.less || self.out.len() < self.best.len();
                if below {
                    std::mem::swap(&mut self.out, &mut self.best);
                }
                below
            }
        }
    }
}

pub(super) fn candidate(
    state: &State<'_>,
    ren: Ren<'_>,
    sink: &mut Sink,
    scratch: &mut Vec<u32>,
) -> bool {
    sink.out.clear();
    sink.checked = 0;
    sink.less = false;
    scratch.clear();
    write_varint(state.0.len() as u64, &mut sink.out);
    for value in &state.0 {
        if !write(value, ren, sink, scratch) || !sink.keep() {
            return false;
        }
    }
    sink.finish()
}

fn write(value: &Value<'_>, ren: Ren<'_>, sink: &mut Sink, scratch: &mut Vec<u32>) -> bool {
    match value {
        Value::Enum(owner, variant) => {
            encode_value(
                &Value::Enum(*owner, ren.image(*owner, *variant)),
                &mut sink.out,
            );
            true
        }
        Value::Set(set) => {
            let members = set.iter().as_slice();
            let Some(base) = order(members, ren, scratch) else {
                encode_value(value, &mut sink.out);
                return true;
            };
            sink.out.push(5);
            write_varint(members.len() as u64, &mut sink.out);
            for position in 0..members.len() {
                let at = scratch[base + position] as usize;
                if !write(&members[at], ren, sink, scratch) || !sink.keep() {
                    return false;
                }
            }
            scratch.truncate(base);
            true
        }
        Value::Map(map) => {
            let keys = map.keys().as_slice();
            let values = map.values().as_slice();
            sink.out.push(6);
            write_varint(keys.len() as u64, &mut sink.out);
            let base = order(keys, ren, scratch);
            for position in 0..keys.len() {
                let at = base.map_or(position, |base| scratch[base + position] as usize);
                if !write(&keys[at], ren, sink, scratch)
                    || !write(&values[at], ren, sink, scratch)
                    || !sink.keep()
                {
                    return false;
                }
            }
            if let Some(base) = base {
                scratch.truncate(base);
            }
            true
        }
        Value::Record(owner, fields) => {
            sink.out.push(7);
            write_varint(owner.0 as u64, &mut sink.out);
            write_items(fields, ren, sink, scratch)
        }
        Value::Message(owner, constructor, fields) => {
            sink.out.push(9);
            write_varint(owner.0 as u64, &mut sink.out);
            write_varint(constructor.len() as u64, &mut sink.out);
            sink.out.extend_from_slice(constructor.as_bytes());
            write_items(fields, ren, sink, scratch)
        }
        Value::List(values) => {
            sink.out.push(8);
            write_items(values, ren, sink, scratch)
        }
        Value::Tuple(values) => {
            sink.out.push(10);
            write_items(values, ren, sink, scratch)
        }
        Value::Int(_) | Value::Bool(_) | Value::String(_) | Value::Function(_) => {
            encode_value(value, &mut sink.out);
            true
        }
    }
}

fn write_items(items: &[Value<'_>], ren: Ren<'_>, sink: &mut Sink, scratch: &mut Vec<u32>) -> bool {
    write_varint(items.len() as u64, &mut sink.out);
    items
        .iter()
        .all(|item| write(item, ren, sink, scratch) && sink.keep())
}
