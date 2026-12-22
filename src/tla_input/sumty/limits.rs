use super::decl::{AtomValue, Mapping, Payload, Tables, typed_model_value};
use super::ty::STy;

pub fn stop_pair(tables: &Tables, a: &STy, b: &STy, depth: usize) -> bool {
    if a == b {
        return false;
    }
    if depth > 16 {
        return true;
    }
    let model = |ty: &STy| match ty {
        STy::Enum(index) => !tables.enums[*index].1.iter().any(|m| typed_model_value(m)),
        STy::Lone(lone) => !typed_model_value(&tables.lones[*lone].1),
        _ => atom_is_model(tables, ty),
    };
    if model(a) || model(b) || matches!(a, STy::Unknown) || matches!(b, STy::Unknown) {
        return false;
    }
    let next = |x: &STy, y: &STy| stop_pair(tables, x, y, depth + 1);
    match (a, b) {
        (STy::Int, STy::Int) | (STy::Bool, STy::Bool) | (STy::Str, STy::Str) => false,
        (STy::Set(x), STy::Set(y)) | (STy::Seq(x), STy::Seq(y)) => next(x, y),
        (STy::Map(k1, v1), STy::Map(k2, v2)) => next(k1, k2) || next(v1, v2),
        (STy::Tuple(x), STy::Tuple(y)) => {
            x.len() == y.len() && x.iter().zip(y).any(|(x, y)| next(x, y))
        }
        (STy::Seq(x), STy::Tuple(items)) | (STy::Tuple(items), STy::Seq(x)) => {
            items.iter().any(|item| next(x, item))
        }
        (STy::Record(x), STy::Record(y)) => x
            .iter()
            .any(|(field, tx)| y.get(field).is_some_and(|ty| next(tx, ty))),
        (STy::Opt(x, _), other) | (other, STy::Opt(x, _)) => next(x, other),
        (STy::Sum(s), other) | (other, STy::Sum(s)) => (0..tables.sums[*s].ctors.len())
            .any(|ctor| next(&tables.sums[*s].value_ty(ctor), other)),
        _ => true,
    }
}

fn function_like(tables: &Tables, ty: &STy, depth: usize) -> bool {
    match ty {
        STy::Seq(_) | STy::Tuple(_) | STy::Record(_) | STy::Map(..) => true,
        STy::Opt(payload, _) => function_like(tables, payload, depth + 1),
        STy::Sum(s) if depth < 16 => (0..tables.sums[*s].ctors.len())
            .any(|ctor| function_like(tables, &tables.sums[*s].value_ty(ctor), depth + 1)),
        _ => false,
    }
}

fn atom_is_model(tables: &Tables, ty: &STy) -> bool {
    matches!(ty, STy::Atom(atom) if matches!(tables.atoms[*atom].value, AtomValue::Model(_)))
}

pub fn none_condition(tables: &Tables, atom: usize, payload: &STy) -> Result<(), String> {
    let decl = &tables.atoms[atom];
    let ok = match (&decl.value, payload) {
        (AtomValue::Model(value), STy::Enum(index)) => !tables.enums[*index].1.contains(value),
        (AtomValue::Model(_), _) => true,
        (AtomValue::EmptyTuple, STy::Tuple(items)) => !items.is_empty(),
        _ => false,
    };
    if ok {
        return Ok(());
    }
    Err(format!(
        "none {}: TLC does not compare its value FALSE with every value of the payload {} (an equal value, or a stop), so None and Some(v) would not keep TLC's equality",
        decl.name,
        payload_text(tables, payload)
    ))
}

fn nil_value(tables: &Tables, sum: usize, ctor: &str, atom: usize) -> Result<(), String> {
    let decl = &tables.atoms[atom];
    if let AtomValue::Model(value) = &decl.value
        && let Some((set, _)) = tables
            .enums
            .iter()
            .find(|(_, members)| members.contains(value))
    {
        return Err(format!(
            "the fieldless constructor {ctor} names {}, a member of {set}: its value would belong to two constructors",
            decl.name
        ));
    }
    if tables.none == Some(atom) {
        return Err(format!(
            "the fieldless constructor {ctor} names {}, which is the none of the Option types",
            decl.name
        ));
    }
    let uses = tables.sums[..=sum]
        .iter()
        .flat_map(|known| &known.ctors)
        .filter(|known| matches!(known.payload, Payload::Nil(other) if other == atom))
        .count();
    if uses > 1 {
        return Err(format!(
            "{} is named by two fieldless constructors: its value would belong to both",
            decl.name
        ));
    }
    Ok(())
}

fn payload_text(tables: &Tables, ty: &STy) -> String {
    super::ty::show(ty, tables as &dyn super::ty::Names)
}

pub fn check_sum(tables: &Tables, sum: usize) -> Result<(), String> {
    let decl = &tables.sums[sum];
    let ctors = &decl.ctors;
    for ctor in ctors {
        if let Payload::Nil(atom) = ctor.payload {
            nil_value(tables, sum, &ctor.name, atom)?;
        }
    }
    for (i, a) in ctors.iter().enumerate() {
        for (j, b) in ctors.iter().enumerate().skip(i + 1) {
            let (ta, tb) = (decl.value_ty(i), decl.value_ty(j));
            match (&a.payload, &b.payload) {
                (Payload::Nil(atom), _) | (_, Payload::Nil(atom)) => {
                    let other = if matches!(a.payload, Payload::Nil(_)) {
                        &tb
                    } else {
                        &ta
                    };
                    if let STy::Atom(_) = other {
                        return Err(format!(
                            "the constructors {} and {} are both fieldless",
                            a.name, b.name
                        ));
                    }
                    none_condition(tables, *atom, other)?;
                }
                _ => match &decl.mapping {
                    Mapping::Kind => {
                        if ta.head() == tb.head()
                            || matches!((&ta, &tb), (STy::Enum(_), STy::Enum(_)))
                        {
                            return Err(format!(
                                "the constructors {} and {} have payloads of one kind, so both could claim one value (A08)",
                                a.name, b.name
                            ));
                        }
                        if function_like(tables, &ta, 0) && function_like(tables, &tb, 0) {
                            return Err(format!(
                                "the constructors {} and {} both hold functions of TLA+ (a sequence, a tuple, a record or a function; <<1, 1>> is also a sequence), so both could claim one value (A08)",
                                a.name, b.name
                            ));
                        }
                        if stop_pair(tables, &ta, &tb, 0) {
                            return Err(format!(
                                "TLC stops when it compares a value of {} with a value of {}",
                                a.name, b.name
                            ));
                        }
                    }
                    Mapping::Tag(tag) => {
                        if let (Some(_), Some(x), Some(y)) = (tag, &a.tag, &b.tag) {
                            if x == y {
                                return Err(format!(
                                    "the constructors {} and {} have one tag \"{x}\"",
                                    a.name, b.name
                                ));
                            }
                        } else if ta.head() == tb.head() {
                            return Err(format!(
                                "the constructors {} and {} have one field set, so both could claim one value (A08)",
                                a.name, b.name
                            ));
                        }
                        if ta.head() == tb.head() {
                            return Err(format!(
                                "the constructors {} and {} have one field set, and the solver of declared sums tells them apart by their field sets only (not supported yet for a model that declares a sum)",
                                a.name, b.name
                            ));
                        }
                        if let (STy::Record(fa), STy::Record(fb)) = (&ta, &tb) {
                            for (field, x) in fa {
                                if let Some(y) = fb.get(field)
                                    && stop_pair(tables, x, y, 0)
                                {
                                    return Err(format!(
                                        "the constructors {} and {} share the field {field}, and TLC stops when it compares its two types",
                                        a.name, b.name
                                    ));
                                }
                            }
                        }
                    }
                    Mapping::Position => {
                        if ta.head() == tb.head() {
                            return Err(format!(
                                "the constructors {} and {} have one number of items, so both could claim one value (A08)",
                                a.name, b.name
                            ));
                        }
                    }
                },
            }
        }
    }
    Ok(())
}
