use super::dense::{Goal, Tables, Work, candidate};
use super::*;
use crate::explore::encoding::encode_value;

#[derive(Default)]
pub(super) struct Buffers {
    row: Vec<u16>,
    bytes: Vec<u8>,
    ranges: Vec<(usize, usize)>,
    order: Vec<u16>,
    blocks: Vec<Block>,
    classes: Vec<(usize, usize)>,
    members: Vec<u16>,
    used: Vec<usize>,
}

impl Buffers {
    pub(super) fn owned_buffer_bytes(&self) -> usize {
        vec_bytes(&self.row)
            .saturating_add(self.bytes.capacity())
            .saturating_add(vec_bytes(&self.ranges))
            .saturating_add(vec_bytes(&self.order))
            .saturating_add(vec_bytes(&self.blocks))
            .saturating_add(vec_bytes(&self.classes))
            .saturating_add(vec_bytes(&self.members))
            .saturating_add(vec_bytes(&self.used))
    }
}

struct Block {
    set: usize,
    targets: (usize, usize),
    classes: (usize, usize),
}

pub(super) fn canonical(
    tables: &Tables,
    identity: usize,
    state: &State<'_>,
    concrete: &[u8],
    work: &mut Work,
) -> (Vec<u8>, u64) {
    let Work {
        scratch,
        least,
        equal,
        prune,
    } = work;
    let Buffers {
        row,
        bytes,
        ranges,
        order,
        blocks,
        classes,
        members,
        used,
    } = prune;
    row.clear();
    row.extend_from_slice(tables.row(identity));
    equal.reset(concrete, Goal::Equal);
    blocks.clear();
    classes.clear();
    members.clear();
    for (index, set) in tables.sets.iter().enumerate() {
        let size = set.members.len();
        debug_assert!(size <= 8, "symmetric set of {size} members");
        let complete = signatures(tables, index, state, bytes, ranges);
        let arrays = ranges.len() / size;
        let signature = |position: u16, array: usize| {
            let (start, end) = ranges[array * size + usize::from(position)];
            &bytes[start..end]
        };
        let compare = |left: u16, right: u16| {
            (0..arrays)
                .map(|array| signature(left, array).cmp(signature(right, array)))
                .find(|order| order.is_ne())
                .unwrap_or(CmpOrdering::Equal)
        };
        order.clear();
        order.extend(0..size as u16);
        order.sort_by(|left, right| compare(*left, *right));
        let mut start = 0;
        while start < size {
            let end = start
                + order[start..]
                    .iter()
                    .take_while(|position| compare(order[start], **position).is_eq())
                    .count();
            let mut tie = [[0u16; 8]; 8];
            let mut counts = [0usize; 8];
            let mut found = 0;
            for position in &order[start..end] {
                let member = set.members[usize::from(*position)];
                let class = if complete {
                    (found > 0).then_some(0)
                } else {
                    (0..found).find(|class| {
                        let (a, b) = (usize::from(tie[*class][0]), usize::from(member));
                        row.swap(set.offset + a, set.offset + b);
                        let same = candidate(state, tables.ren(row), equal, scratch);
                        row.swap(set.offset + a, set.offset + b);
                        same
                    })
                };
                let class = class.unwrap_or_else(|| {
                    found += 1;
                    found - 1
                });
                tie[class][counts[class]] = member;
                counts[class] += 1;
            }
            let first = classes.len();
            for class in 0..found {
                classes.push((members.len(), members.len() + counts[class]));
                members.extend_from_slice(&tie[class][..counts[class]]);
            }
            blocks.push(Block {
                set: index,
                targets: (start, end),
                classes: (first, classes.len()),
            });
            start = end;
        }
    }
    used.clear();
    used.resize(classes.len(), 0);
    least.reset(concrete, Goal::Least);
    let mut count = 0u64;
    let shape = Shape {
        tables,
        blocks,
        classes,
        members,
    };
    let identity_row = tables.row(identity);
    shape.enumerate(0, used, row, &mut |row| {
        if row == identity_row {
            return;
        }
        count += 1;
        candidate(state, tables.ren(row), least, scratch);
    });
    (std::mem::take(&mut least.best), count)
}

fn signatures(
    tables: &Tables,
    index: usize,
    state: &State<'_>,
    bytes: &mut Vec<u8>,
    ranges: &mut Vec<(usize, usize)>,
) -> bool {
    let set = &tables.sets[index];
    bytes.clear();
    ranges.clear();
    for value in &state.0 {
        if !tables.mentions(value, Some(index)) {
            continue;
        }
        let Value::Map(map) = value else {
            return false;
        };
        let local = map.len() == set.members.len()
            && map.keys().zip(&set.members).all(|(key, member)| {
                matches!(key, Value::Enum(owner, variant)
                    if *owner == set.owner && *variant == usize::from(*member))
            })
            && !map.values().any(|item| tables.mentions(item, None));
        if !local {
            return false;
        }
        for item in map.values() {
            let start = bytes.len();
            encode_value(item, bytes);
            ranges.push((start, bytes.len()));
        }
    }
    true
}

struct Shape<'s> {
    tables: &'s Tables,
    blocks: &'s [Block],
    classes: &'s [(usize, usize)],
    members: &'s [u16],
}

impl Shape<'_> {
    fn enumerate(
        &self,
        block: usize,
        used: &mut [usize],
        row: &mut [u16],
        visit: &mut dyn FnMut(&[u16]),
    ) {
        if block == self.blocks.len() {
            visit(row);
        } else {
            self.arrange(block, 0, used, row, visit);
        }
    }

    fn arrange(
        &self,
        block: usize,
        position: usize,
        used: &mut [usize],
        row: &mut [u16],
        visit: &mut dyn FnMut(&[u16]),
    ) {
        let Block {
            set,
            targets,
            classes,
        } = &self.blocks[block];
        if targets.0 + position == targets.1 {
            return self.enumerate(block + 1, used, row, visit);
        }
        let set = &self.tables.sets[*set];
        for class in classes.0..classes.1 {
            let (first, last) = self.classes[class];
            if first + used[class] < last {
                let member = usize::from(self.members[first + used[class]]);
                row[set.offset + member] = set.members[targets.0 + position];
                used[class] += 1;
                self.arrange(block, position + 1, used, row, visit);
                used[class] -= 1;
            }
        }
    }
}
