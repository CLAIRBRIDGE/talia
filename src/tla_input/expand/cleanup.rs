use super::super::Place;
use super::super::ast::{Def, DefBody, Expr};
use super::super::cast::cast_places;
use super::{expandable, free_names};

pub(super) fn let_defs(defs: &mut Vec<Def>, body: &Expr) {
    let mut read = free_names(body);
    for def in defs.iter() {
        if let DefBody::Expr(value) | DefBody::Function(_, value) = &def.body {
            read.extend(free_names(value));
        }
        if let DefBody::Function(binders, _) = &def.body {
            for domain in binders.iter().filter_map(|b| b.domain.as_ref()) {
                read.extend(free_names(domain));
            }
        }
    }
    let retained = cast_places(body);
    let mut checks: Vec<Vec<Place>> = defs
        .iter()
        .map(|def| match &def.body {
            DefBody::Expr(value) => cast_places(value),
            DefBody::Function(binders, value) => {
                let mut places = cast_places(value);
                for domain in binders.iter().filter_map(|b| b.domain.as_ref()) {
                    places.extend(cast_places(domain));
                }
                places
            }
            DefBody::Instance(_) => Vec::new(),
        })
        .collect();
    let mut index = 0;
    while index < defs.len() {
        let covered = checks[index].iter().all(|at| {
            retained.contains(at)
                || checks
                    .iter()
                    .enumerate()
                    .any(|(other, places)| other != index && places.contains(at))
        });
        if expandable(&defs[index]) && !read.contains(&defs[index].name) && covered {
            defs.remove(index);
            checks.remove(index);
        } else {
            index += 1;
        }
    }
}
