use super::dense::Ren;
use super::*;

pub(super) fn order(keys: &[Value<'_>], ren: Ren<'_>, scratch: &mut Vec<u32>) -> Option<usize> {
    match keys.first()? {
        Value::Enum(owner, _) => {
            let (offset, count) = ren.slot(*owner)?;
            if keys
                .iter()
                .all(|key| matches!(key, Value::Enum(o, v) if o == owner && *v < count))
            {
                let image = |index: usize| match keys[index] {
                    Value::Enum(_, variant) => u64::from(ren.row[offset + variant]),
                    _ => unreachable!("checked enum key"),
                };
                return Some(place(keys.len(), count as u64, image, scratch));
            }
            generic(keys, ren, scratch)
        }
        Value::Tuple(first) => match tuple_ranges(keys, first, ren) {
            Some((ranges, true)) => {
                let image = |index: usize| {
                    let Value::Tuple(items) = keys[index] else {
                        unreachable!("checked tuple key")
                    };
                    items.iter().zip(&ranges).fold(0u64, |code, (item, range)| {
                        let Value::Enum(owner, variant) = item else {
                            unreachable!("checked enum component")
                        };
                        code * range + ren.image(*owner, *variant) as u64
                    })
                };
                let range = ranges.iter().product();
                Some(place(keys.len(), range, image, scratch))
            }
            Some((_, false)) => None,
            None => generic(keys, ren, scratch),
        },
        _ => generic(keys, ren, scratch),
    }
}

fn tuple_ranges(keys: &[Value<'_>], first: &[Value<'_>], ren: Ren<'_>) -> Option<(Vec<u64>, bool)> {
    let mut ranges = Vec::with_capacity(first.len());
    let mut moves = false;
    for (component, item) in first.iter().enumerate() {
        let Value::Enum(owner, _) = item else {
            return None;
        };
        let range = match ren.slot(*owner) {
            Some((_, count)) => {
                moves = true;
                count
            }
            None => 0,
        };
        let mut largest = range;
        for key in keys {
            let Value::Tuple(items) = key else {
                return None;
            };
            match items.get(component) {
                Some(Value::Enum(o, variant)) if o == owner && items.len() == first.len() => {
                    largest = largest.max(variant + 1);
                }
                _ => return None,
            }
        }
        ranges.push(largest as u64);
    }
    let total = ranges
        .iter()
        .try_fold(1u64, |total, range| total.checked_mul(*range))?;
    (total < 1 << 40).then_some((ranges, moves))
}

fn place(len: usize, range: u64, image: impl Fn(usize) -> u64, scratch: &mut Vec<u32>) -> usize {
    let base = scratch.len();
    if range <= 4 * len as u64 + 64 {
        scratch.resize(base + range as usize, u32::MAX);
        for index in 0..len {
            scratch[base + image(index) as usize] = index as u32;
        }
        let mut next = base;
        for slot in base..base + range as usize {
            if scratch[slot] != u32::MAX {
                scratch[next] = scratch[slot];
                next += 1;
            }
        }
        scratch.truncate(base + len);
    } else {
        let mut coded = (0..len)
            .map(|index| (image(index), index as u32))
            .collect::<Vec<_>>();
        coded.sort_unstable();
        scratch.extend(coded.into_iter().map(|(_, index)| index));
    }
    base
}

fn generic(keys: &[Value<'_>], ren: Ren<'_>, scratch: &mut Vec<u32>) -> Option<usize> {
    if !keys.iter().any(|key| moves(key, ren)) {
        return None;
    }
    let mut positions = (0..keys.len() as u32).collect::<Vec<_>>();
    positions.sort_by(|left, right| cmp(&keys[*left as usize], &keys[*right as usize], ren));
    let base = scratch.len();
    scratch.extend(positions);
    Some(base)
}

fn moves(value: &Value<'_>, ren: Ren<'_>) -> bool {
    match value {
        Value::Enum(owner, variant) => ren.image(*owner, *variant) != *variant,
        Value::Record(_, items)
        | Value::Message(_, _, items)
        | Value::Tuple(items)
        | Value::List(items) => items.iter().any(|item| moves(item, ren)),
        Value::Set(members) => members.iter().any(|member| moves(member, ren)),
        Value::Map(pairs) => pairs
            .iter()
            .any(|(key, item)| moves(key, ren) || moves(item, ren)),
        Value::Int(_) | Value::Bool(_) | Value::String(_) | Value::Function(_) => false,
    }
}

fn cmp(left: &Value<'_>, right: &Value<'_>, ren: Ren<'_>) -> CmpOrdering {
    match (left, right) {
        (Value::Enum(lo, lv), Value::Enum(ro, rv)) => lo
            .cmp(ro)
            .then_with(|| ren.image(*lo, *lv).cmp(&ren.image(*ro, *rv))),
        (Value::Record(lo, l), Value::Record(ro, r)) => {
            lo.cmp(ro).then_with(|| cmp_items(l, r, ren))
        }
        (Value::Message(lo, ln, l), Value::Message(ro, rn, r)) => lo
            .cmp(ro)
            .then_with(|| ln.cmp(rn))
            .then_with(|| cmp_items(l, r, ren)),
        (Value::Tuple(l), Value::Tuple(r)) | (Value::List(l), Value::List(r)) => {
            cmp_items(l, r, ren)
        }
        (Value::Set(l), Value::Set(r)) => {
            let (l, r) = (
                sorted(l.iter().collect(), ren),
                sorted(r.iter().collect(), ren),
            );
            lexicographic(l.len(), r.len(), |i| cmp(l[i], r[i], ren))
        }
        (Value::Map(l), Value::Map(r)) => {
            let (l, r) = (pairs(l, ren), pairs(r, ren));
            lexicographic(l.len(), r.len(), |i| {
                cmp(l[i].0, r[i].0, ren).then_with(|| cmp(l[i].1, r[i].1, ren))
            })
        }
        _ => left.cmp(right),
    }
}

fn lexicographic(
    left: usize,
    right: usize,
    mut item: impl FnMut(usize) -> CmpOrdering,
) -> CmpOrdering {
    (0..left.min(right))
        .map(&mut item)
        .find(|order| order.is_ne())
        .unwrap_or_else(|| left.cmp(&right))
}

fn cmp_items(left: &[Value<'_>], right: &[Value<'_>], ren: Ren<'_>) -> CmpOrdering {
    lexicographic(left.len(), right.len(), |i| cmp(&left[i], &right[i], ren))
}

fn sorted<'s, 'a>(mut members: Vec<&'s Value<'a>>, ren: Ren<'_>) -> Vec<&'s Value<'a>> {
    if members.iter().any(|member| moves(member, ren)) {
        members.sort_by(|l, r| cmp(l, r, ren));
    }
    members
}

fn pairs<'s, 'a>(map: &'s ValueMap<'a>, ren: Ren<'_>) -> Vec<(&'s Value<'a>, &'s Value<'a>)> {
    let mut pairs: Vec<_> = map.iter().collect();
    if pairs.iter().any(|(key, _)| moves(key, ren)) {
        pairs.sort_by(|l, r| cmp(l.0, r.0, ren));
    }
    pairs
}
