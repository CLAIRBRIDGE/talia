use super::super::sharing::{ValueKeys, bound, children};
use super::*;
use crate::backend::rewrites::Before;
use std::collections::{BTreeMap, BTreeSet};

struct Reads {
    free: Vec<BTreeSet<SymbolId>>,
    impure: Vec<bool>,
}

fn reads(module: &tla::Module) -> Reads {
    let count = module.expressions.len();
    let mut free: Vec<BTreeSet<SymbolId>> = Vec::with_capacity(count);
    let mut impure = Vec::with_capacity(count);
    for index in 0..count {
        let mut kind = module.expressions[index].kind.clone();
        let mut ids = vec![];
        children(&mut kind, |id| ids.push(id.0));
        let mut names = BTreeSet::new();
        if let tla::Kind::Name(symbol) = kind {
            names.insert(symbol);
        }
        let mut dirty = matches!(
            kind,
            tla::Kind::Prime(_)
                | tla::Kind::After(_)
                | tla::Kind::Enabled(_)
                | tla::Kind::Stutter { .. }
                | tla::Kind::TemporalStep { .. }
                | tla::Kind::Fairness { .. }
        );
        for child in ids {
            names.extend(free[child].iter().copied());
            dirty |= impure[child];
        }
        for binder in bound(&kind) {
            names.remove(&binder);
        }
        free.push(names);
        impure.push(dirty);
    }
    Reads { free, impure }
}

fn closed_definitions(module: &tla::Module, reads: &Reads) -> BTreeSet<SymbolId> {
    let mut closed = module
        .definitions
        .iter()
        .map(|definition| definition.name)
        .collect::<BTreeSet<_>>();
    loop {
        let open = module
            .definitions
            .iter()
            .filter(|definition| closed.contains(&definition.name))
            .filter(|definition| {
                reads.impure[definition.value.0]
                    || reads.free[definition.value.0].iter().any(|name| {
                        !definition.parameters.contains(name)
                            && !closed.contains(name)
                            && !module.constants.contains(name)
                    })
            })
            .map(|definition| definition.name)
            .collect::<Vec<_>>();
        if open.is_empty() {
            return closed;
        }
        for name in open {
            closed.remove(&name);
        }
    }
}

fn worth_a_definition(module: &tla::Module, id: TlaId) -> bool {
    !matches!(
        module.expressions[id.0].kind,
        tla::Kind::Name(_) | tla::Kind::Builtin(_) | tla::Kind::Lambda { .. }
    ) && !only_literals(module, id)
}

fn only_literals(module: &tla::Module, id: TlaId) -> bool {
    match &module.expressions[id.0].kind {
        tla::Kind::Literal(_) => true,
        tla::Kind::Set(values) | tla::Kind::Tuple(values) => {
            values.iter().all(|value| only_literals(module, *value))
        }
        tla::Kind::Record(fields) => fields
            .iter()
            .all(|(_, value)| only_literals(module, *value)),
        tla::Kind::Unary(_, value) => only_literals(module, *value),
        tla::Kind::Binary(_, left, right) => {
            only_literals(module, *left) && only_literals(module, *right)
        }
        _ => false,
    }
}

pub(super) fn run(lowering: &mut Lowering<'_>) {
    let reads = reads(&lowering.module);
    let closed_names = closed_definitions(&lowering.module, &reads);
    let closed = |module: &tla::Module, id: TlaId| {
        id.0 < reads.free.len()
            && !reads.impure[id.0]
            && reads.free[id.0]
                .iter()
                .all(|name| closed_names.contains(name) || module.constants.contains(name))
    };

    let mut keys = ValueKeys::default();
    let mut names = BTreeMap::<usize, SymbolId>::new();
    let mut hoisted = vec![];
    let mut visited = BTreeSet::new();
    let mut pending = vec![];
    for index in 0..lowering.module.definitions.len() {
        let definition = &lowering.module.definitions[index];
        let root = definition.value;
        let once = definition.parameters.is_empty() && closed(&lowering.module, root);
        pending.push((root, !once));
        while let Some((id, here)) = pending.pop() {
            if !visited.insert((id.0, here)) {
                continue;
            }
            if here && closed(&lowering.module, id) && worth_a_definition(&lowering.module, id) {
                let key = keys.key(&lowering.module, id);
                let symbol = match names.get(&key) {
                    Some(symbol) => *symbol,
                    None => {
                        let name = format!("TaliaConstant_{}", names.len());
                        let symbol = lowering.special(&name, None);
                        let node = lowering.module.expressions[id.0].clone();
                        let value = lowering.module.push(node.kind, &node.origin);
                        names.insert(key, symbol);
                        hoisted.push((symbol, value));
                        pending.push((value, false));
                        lowering.note_rewrite(
                            "constant-hoist",
                            Before::Input(id.0),
                            value,
                            Vec::new,
                        );
                        symbol
                    }
                };
                lowering.module.expressions[id.0].kind = tla::Kind::Name(symbol);
                lowering.note_rewrite("constant-hoist", Before::Input(id.0), id, Vec::new);
                continue;
            }
            let mut kind = lowering.module.expressions[id.0].kind.clone();
            let inner =
                here || (!bound(&kind).is_empty() && !matches!(kind, tla::Kind::Let { .. }));
            children(&mut kind, |child| pending.push((*child, inner)));
        }
    }
    lowering.module.text_moved |= !hoisted.is_empty();
    place(lowering, hoisted);
}

fn place(lowering: &mut Lowering<'_>, hoisted: Vec<(SymbolId, TlaId)>) {
    let position = lowering
        .module
        .definitions
        .iter()
        .enumerate()
        .map(|(index, definition)| (definition.name, index))
        .collect::<BTreeMap<_, _>>();
    let values = hoisted.iter().copied().collect::<BTreeMap<_, _>>();
    let mut anchors = BTreeMap::<SymbolId, usize>::new();
    let mut after = BTreeMap::<usize, Vec<tla::Definition>>::new();
    for (name, _) in &hoisted {
        anchor(
            &lowering.module,
            &position,
            &values,
            *name,
            &mut anchors,
            &mut after,
        );
    }
    let old = std::mem::take(&mut lowering.module.definitions);
    let count = old.len();
    let mut definitions = Vec::with_capacity(count + hoisted.len());
    for (index, definition) in old.into_iter().enumerate() {
        definitions.extend(after.remove(&index).unwrap_or_default());
        definitions.push(definition);
    }
    definitions.extend(after.remove(&count).unwrap_or_default());
    lowering.module.definitions = definitions;
}

fn anchor(
    module: &tla::Module,
    position: &BTreeMap<SymbolId, usize>,
    values: &BTreeMap<SymbolId, TlaId>,
    name: SymbolId,
    anchors: &mut BTreeMap<SymbolId, usize>,
    after: &mut BTreeMap<usize, Vec<tla::Definition>>,
) -> usize {
    if let Some(place) = anchors.get(&name) {
        return *place;
    }
    let value = values[&name];
    let mut place = 0;
    let mut seen = BTreeSet::new();
    let mut pending = vec![value];
    while let Some(id) = pending.pop() {
        if !seen.insert(id.0) {
            continue;
        }
        let mut kind = module.expressions[id.0].kind.clone();
        if let tla::Kind::Name(symbol) = kind {
            if let Some(index) = position.get(&symbol) {
                place = place.max(index + 1);
            } else if values.contains_key(&symbol) {
                place = place.max(anchor(module, position, values, symbol, anchors, after));
            }
        }
        children(&mut kind, |child| pending.push(*child));
    }
    anchors.insert(name, place);
    after.entry(place).or_default().push(tla::Definition {
        name,
        parameters: vec![],
        value,
        authored: false,
        assume: false,
    });
    place
}
