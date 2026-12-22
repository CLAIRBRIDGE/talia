use super::*;

pub(super) fn pass_through(module: &tla::Module) -> BTreeMap<SymbolId, SymbolId> {
    let known = |name: SymbolId| {
        module.constants.contains(&name)
            || module
                .definitions
                .iter()
                .any(|definition| definition.name == name)
    };
    let mut direct = BTreeMap::new();
    for definition in &module.definitions {
        let target = match &module.expressions[definition.value.0].kind {
            tla::Kind::Name(name) if definition.parameters.is_empty() => Some(*name),
            tla::Kind::Call(function, arguments)
                if arguments.len() == definition.parameters.len()
                    && arguments.iter().zip(&definition.parameters).all(
                        |(argument, parameter)| {
                            matches!(module.expressions[argument.0].kind,
                                tla::Kind::Name(name) if name == *parameter)
                        },
                    ) =>
            {
                match module.expressions[function.0].kind {
                    tla::Kind::Name(name) => Some(name),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(target) = target
            && known(target)
            && !module.recursive.contains(&definition.name)
        {
            direct.insert(definition.name, target);
        }
    }
    let mut through = BTreeMap::new();
    for name in direct.keys() {
        let mut target = direct[name];
        let mut steps = 0;
        while let Some(next) = direct.get(&target) {
            target = *next;
            steps += 1;
            if steps > direct.len() {
                break;
            }
        }
        through.insert(*name, target);
    }
    through
}

pub(super) fn prime_free(module: &tla::Module) -> BTreeSet<SymbolId> {
    let mut free = BTreeSet::new();
    let mut reads = BTreeMap::<SymbolId, BTreeSet<SymbolId>>::new();
    for definition in &module.definitions {
        let mut names = BTreeSet::new();
        let mut clean = true;
        let mut seen = BTreeSet::new();
        let mut pending = vec![definition.value];
        while let Some(id) = pending.pop() {
            if !seen.insert(id.0) {
                continue;
            }
            let mut kind = module.expressions[id.0].kind.clone();
            clean &= !prime_form(&kind);
            if let tla::Kind::Name(name) = kind {
                names.insert(name);
            }
            children(&mut kind, |child| pending.push(*child));
        }
        if clean {
            free.insert(definition.name);
            reads.insert(definition.name, names);
        }
    }
    let defined = module
        .definitions
        .iter()
        .map(|definition| definition.name)
        .collect::<BTreeSet<_>>();
    loop {
        let out = free
            .iter()
            .copied()
            .filter(|name| {
                reads[name]
                    .iter()
                    .any(|read| defined.contains(read) && !free.contains(read))
            })
            .collect::<Vec<_>>();
        if out.is_empty() {
            return free;
        }
        for name in out {
            free.remove(&name);
        }
    }
}

pub(super) fn primed_names(
    module: &tla::Module,
    prime_free: &BTreeSet<SymbolId>,
) -> BTreeSet<SymbolId> {
    let mut values = BTreeMap::<SymbolId, Vec<TlaId>>::new();
    for node in &module.expressions {
        if let tla::Kind::Let { bindings, .. } = &node.kind {
            for (name, value) in bindings {
                values.entry(*name).or_default().push(*value);
            }
        }
    }
    let mut primed = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut pending = module
        .definitions
        .iter()
        .map(|definition| (definition.value, false))
        .collect::<Vec<_>>();
    while let Some((id, under)) = pending.pop() {
        if !seen.insert((id.0, under)) {
            continue;
        }
        let kind = module.expressions[id.0].kind.clone();
        if let tla::Kind::Name(name) = kind {
            if under {
                primed.insert(name);
                for value in values.get(&name).into_iter().flatten() {
                    pending.push((*value, true));
                }
            }
            continue;
        }
        let inner = match &kind {
            tla::Kind::Call(function, _) => {
                under
                    || !matches!(module.expressions[function.0].kind, tla::Kind::Builtin(_))
                        && !matches!(module.expressions[function.0].kind,
                        tla::Kind::Name(name) if prime_free.contains(&name))
            }
            tla::Kind::Lambda { .. }
            | tla::Kind::LetOperator { .. }
            | tla::Kind::LetFunction { .. } => true,
            other => under || prime_form(other),
        };
        let mut kind = kind;
        children(&mut kind, |child| pending.push((*child, inner)));
    }
    primed
}
