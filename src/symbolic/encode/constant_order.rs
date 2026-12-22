use super::*;
use crate::explore::{OrderName as Name, PickRanks};

enum Key {
    Int(String),
    Bool(bool),
    Enum(SymbolId, Name),
    Sequence(u8, Vec<Key>),
    Map(Vec<(Key, Key)>),
    Fields(Vec<(Name, Key)>),
}

pub(super) const INT_RANK: u8 = 0;
pub(super) const BOOL_RANK: u8 = 1;
pub(super) const ENUM_RANK: u8 = 3;
pub(super) const RECORD_RANK: u8 = 4;
pub(super) const TUPLE_RANK: u8 = 6;
pub(super) const SET_RANK: u8 = 7;
pub(super) const LIST_RANK: u8 = 8;
pub(super) const MAP_RANK: u8 = 9;

fn rank(key: &Key) -> u8 {
    match key {
        Key::Int(_) => INT_RANK,
        Key::Bool(_) => BOOL_RANK,
        Key::Enum(..) => ENUM_RANK,
        Key::Fields(_) => RECORD_RANK,
        Key::Sequence(rank, _) => *rank,
        Key::Map(_) => MAP_RANK,
    }
}

fn compare(left: &Key, right: &Key) -> Ordering {
    fn sequence<T>(left: &[T], right: &[T], item: impl Fn(&T, &T) -> Ordering) -> Ordering {
        left.len().cmp(&right.len()).then_with(|| {
            left.iter()
                .zip(right)
                .map(|(left, right)| item(left, right))
                .find(|order| order.is_ne())
                .unwrap_or(Ordering::Equal)
        })
    }
    match (left, right) {
        (Key::Int(left), Key::Int(right)) => constants::decimal_order(left, right),
        (Key::Bool(left), Key::Bool(right)) => left.cmp(right),
        (Key::Enum(owner, left), Key::Enum(other, right)) => {
            owner.cmp(other).then_with(|| left.cmp(right))
        }
        (Key::Sequence(kind, left), Key::Sequence(other, right)) if kind == other => {
            sequence(left, right, compare)
        }
        (Key::Map(left), Key::Map(right)) => sequence(left, right, |left, right| {
            compare(&left.0, &right.0).then_with(|| compare(&left.1, &right.1))
        }),
        (Key::Fields(left), Key::Fields(right)) => sequence(left, right, |left, right| {
            left.0
                .cmp(&right.0)
                .then_with(|| compare(&left.1, &right.1))
        }),
        _ => rank(left).cmp(&rank(right)),
    }
}

pub(super) fn field_names(
    model: &core::Model,
    owner: SymbolId,
    constructor: &str,
    ranks: &PickRanks,
) -> Vec<String> {
    let record = &model.records[&owner];
    let mut names = record
        .constructor_fields(constructor)
        .into_iter()
        .flatten()
        .map(|(name, _)| name.clone())
        .collect::<Vec<_>>();
    if record.is_message() {
        names.push("tag".into());
    }
    names.sort_by_key(|name| Name::new(name, &ranks.fields));
    names
}

pub(super) fn enum_name(
    model: &core::Model,
    owner: SymbolId,
    variant: &str,
    ranks: &PickRanks,
) -> Name {
    Name::new(
        &format!("{}.{variant}", model.symbol(owner).source_name),
        &ranks.enums,
    )
}

fn key(value: &Constant, model: &core::Model, ranks: &PickRanks) -> Key {
    let sequence = |values: &[Constant]| {
        values
            .iter()
            .map(|value| key(value, model, ranks))
            .collect::<Vec<_>>()
    };
    match value {
        Constant::Int(value) => Key::Int(value.clone()),
        Constant::Bool(value) => Key::Bool(*value),
        Constant::Enum(owner, value) => Key::Enum(*owner, enum_name(model, *owner, value, ranks)),
        Constant::Tuple(values) => Key::Sequence(TUPLE_RANK, sequence(values)),
        Constant::List(_, values) => Key::Sequence(LIST_RANK, sequence(values)),
        Constant::Record(owner, constructor, fields) => {
            let message = model.records[owner].is_message();
            Key::Fields(
                field_names(model, *owner, constructor, ranks)
                    .into_iter()
                    .map(|name| {
                        let value = if message && name == "tag" {
                            Key::Enum(*owner, Name::new(constructor, &ranks.strings))
                        } else {
                            let value = fields
                                .iter()
                                .find_map(|(field, value)| (*field == name).then_some(value))
                                .expect("constant record field");
                            key(value, model, ranks)
                        };
                        (Name::new(&name, &ranks.fields), value)
                    })
                    .collect(),
            )
        }
        Constant::Set(_, values) => {
            let mut values = sequence(values);
            values.sort_by(compare);
            Key::Sequence(SET_RANK, values)
        }
        Constant::Map(_, _, entries) => {
            let mut entries = entries
                .iter()
                .map(|(k, v)| (key(k, model, ranks), key(v, model, ranks)))
                .collect::<Vec<_>>();
            entries.sort_by(|left, right| compare(&left.0, &right.0));
            Key::Map(entries)
        }
    }
}

pub(super) fn sort<T>(
    values: &mut [T],
    get: impl Fn(&T) -> &Constant,
    model: &core::Model,
    ranks: &PickRanks,
) {
    let keys = values
        .iter()
        .map(|value| key(get(value), model, ranks))
        .collect::<Vec<_>>();
    let mut order = (0..values.len()).collect::<Vec<_>>();
    order.sort_by(|left, right| compare(&keys[*left], &keys[*right]));
    let mut positions = (0..values.len()).collect::<Vec<_>>();
    let mut originals = positions.clone();
    for (target, original) in order.into_iter().enumerate() {
        let source = positions[original];
        values.swap(target, source);
        originals.swap(target, source);
        positions[originals[target]] = target;
        positions[originals[source]] = source;
    }
}
