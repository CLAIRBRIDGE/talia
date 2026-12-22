use super::*;
use crate::explore::encoding::encode_value;

type Permutation = BTreeMap<(SymbolId, usize), usize>;

fn image(permutation: &Permutation, owner: SymbolId, variant: usize) -> usize {
    permutation
        .get(&(owner, variant))
        .copied()
        .unwrap_or(variant)
}

fn rank(value: &Value<'_>) -> u8 {
    match value {
        Value::Int(_) => 0,
        Value::Bool(_) => 1,
        Value::String(_) => 2,
        Value::Enum(..) => 3,
        Value::Record(..) => 4,
        Value::Message(..) => 5,
        Value::Tuple(_) => 6,
        Value::Set(_) => 7,
        Value::List(_) => 8,
        Value::Map(_) => 9,
        Value::Function(_) => 10,
    }
}

fn moves(value: &Value<'_>, permutation: &Permutation) -> bool {
    match value {
        Value::Enum(owner, variant) => image(permutation, *owner, *variant) != *variant,
        Value::Record(_, items)
        | Value::Message(_, _, items)
        | Value::Tuple(items)
        | Value::List(items) => items.iter().any(|item| moves(item, permutation)),
        Value::Set(members) => members.iter().any(|member| moves(member, permutation)),
        Value::Map(pairs) => pairs
            .iter()
            .any(|(key, item)| moves(key, permutation) || moves(item, permutation)),
        Value::Int(_) | Value::Bool(_) | Value::String(_) | Value::Function(_) => false,
    }
}

pub(in crate::explore) fn cmp_permuted<'a>(
    left: &Value<'a>,
    right: &Value<'a>,
    permutation: &Permutation,
) -> CmpOrdering {
    match (left, right) {
        (Value::Enum(lo, lv), Value::Enum(ro, rv)) => lo
            .cmp(ro)
            .then_with(|| image(permutation, *lo, *lv).cmp(&image(permutation, *ro, *rv))),
        (Value::Record(lo, l), Value::Record(ro, r)) => {
            lo.cmp(ro).then_with(|| cmp_items(l, r, permutation))
        }
        (Value::Message(lo, ln, l), Value::Message(ro, rn, r)) => lo
            .cmp(ro)
            .then_with(|| ln.cmp(rn))
            .then_with(|| cmp_items(l, r, permutation)),
        (Value::Tuple(l), Value::Tuple(r)) | (Value::List(l), Value::List(r)) => {
            cmp_items(l, r, permutation)
        }
        (Value::Set(l), Value::Set(r)) => {
            let (l, r) = (members(l, permutation), members(r, permutation));
            lexicographic(l.len(), r.len(), |i| cmp_permuted(l[i], r[i], permutation))
        }
        (Value::Map(l), Value::Map(r)) => {
            let (l, r) = (pairs(l, permutation), pairs(r, permutation));
            lexicographic(l.len(), r.len(), |i| {
                cmp_permuted(l[i].0, r[i].0, permutation)
                    .then_with(|| cmp_permuted(l[i].1, r[i].1, permutation))
            })
        }
        _ => rank(left).cmp(&rank(right)).then_with(|| left.cmp(right)),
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

fn cmp_items<'a>(
    left: &[Value<'a>],
    right: &[Value<'a>],
    permutation: &Permutation,
) -> CmpOrdering {
    lexicographic(left.len(), right.len(), |i| {
        cmp_permuted(&left[i], &right[i], permutation)
    })
}

fn members<'s, 'a>(set: &'s ValueSet<'a>, permutation: &Permutation) -> Vec<&'s Value<'a>> {
    let mut members: Vec<_> = set.iter().collect();
    if members.iter().any(|member| moves(member, permutation)) {
        members.sort_by(|l, r| cmp_permuted(l, r, permutation));
    }
    members
}

fn pairs<'s, 'a>(
    map: &'s ValueMap<'a>,
    permutation: &Permutation,
) -> Vec<(&'s Value<'a>, &'s Value<'a>)> {
    let mut pairs: Vec<_> = map.iter().collect();
    if pairs.iter().any(|(key, _)| moves(key, permutation)) {
        pairs.sort_by(|l, r| cmp_permuted(l.0, r.0, permutation));
    }
    pairs
}

pub(in crate::explore) fn encode_permuted(
    value: &Value<'_>,
    permutation: &Permutation,
    output: &mut Vec<u8>,
) {
    match value {
        Value::Enum(owner, variant) => encode_value(
            &Value::Enum(*owner, image(permutation, *owner, *variant)),
            output,
        ),
        Value::Set(_) | Value::Map(_) if !moves(value, permutation) => encode_value(value, output),
        Value::Set(set) => {
            output.push(5);
            write_varint(set.len() as u64, output);
            for member in members(set, permutation) {
                encode_permuted(member, permutation, output);
            }
        }
        Value::Map(map) => {
            output.push(6);
            write_varint(map.len() as u64, output);
            for (key, item) in pairs(map, permutation) {
                encode_permuted(key, permutation, output);
                encode_permuted(item, permutation, output);
            }
        }
        Value::Record(owner, fields) => {
            output.push(7);
            write_varint(owner.0 as u64, output);
            encode_items(fields, permutation, output);
        }
        Value::Message(owner, constructor, fields) => {
            output.push(9);
            write_varint(owner.0 as u64, output);
            write_varint(constructor.len() as u64, output);
            output.extend_from_slice(constructor.as_bytes());
            encode_items(fields, permutation, output);
        }
        Value::List(items) => {
            output.push(8);
            encode_items(items, permutation, output);
        }
        Value::Tuple(items) => {
            output.push(10);
            encode_items(items, permutation, output);
        }
        Value::Int(_) | Value::Bool(_) | Value::String(_) | Value::Function(_) => {
            encode_value(value, output)
        }
    }
}

fn encode_items(items: &[Value<'_>], permutation: &Permutation, output: &mut Vec<u8>) {
    write_varint(items.len() as u64, output);
    for item in items {
        encode_permuted(item, permutation, output);
    }
}
