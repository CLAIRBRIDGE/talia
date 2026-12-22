use super::Refusal;
use super::ast::{Binder, Def, DefBody, Expr, Instance, Kind, Module, PathStep, Pattern, Unit};
use std::collections::HashMap;

pub struct Added {
    pub defs: Vec<Def>,
    pub assumes: Vec<(Option<String>, Expr)>,
    pub renames: HashMap<String, String>,
    pub skipped: Vec<super::Place>,
}

pub fn instantiate(
    mut module: Module,
    instance: &Instance,
    prefix: Option<&str>,
    site: super::instance_enabled::Site,
) -> Result<Added, Refusal> {
    super::instance_enabled::mark_module(&mut module)?;
    let step = super::instance_enabled::Step {
        site,
        module: module.name.clone(),
        name: prefix.map(str::to_string),
        at: instance.at.clone(),
    };
    super::instance_enabled::push_site(&mut module, &step)?;
    let mut parameters = Vec::new();
    let mut operators = Vec::new();
    let mut defs = Vec::new();
    let mut assumes = Vec::new();
    for unit in module.units {
        match unit {
            Unit::Constants(names) => {
                for (name, arity, at) in names {
                    if super::table_keys::standard_symbol(&name) {
                        return Err(Refusal::unsupported(
                            at,
                            &format!(
                                "a CONSTANT named by the standard operator symbol {name}: Talia reads {name} as the operator of the standard modules wherever it is written"
                            ),
                        ));
                    }
                    if arity > 0 {
                        operators.push((name.clone(), arity));
                    }
                    parameters.push(name);
                }
            }
            Unit::Variables(names) => parameters.extend(names.into_iter().map(|(name, _)| name)),
            Unit::Def(def) => defs.push(def),
            Unit::Assume(name, expr) => assumes.push((name, expr)),
            Unit::Instance(..) => {
                return Err(Refusal::unsupported(
                    instance.at.clone(),
                    &format!("{}: an INSTANCE inside an instanced module", module.name),
                ));
            }
            Unit::Skipped => {}
            Unit::Unsupported(what, at) => return Err(Refusal::unsupported(at, &what)),
        }
    }
    let qualified = |name: &str| match prefix {
        Some(prefix) => format!("{prefix}!{name}"),
        None => name.to_string(),
    };
    let mut map: HashMap<String, String> = HashMap::new();
    let mut added = Vec::new();
    for (name, value) in &instance.with {
        if !parameters.contains(name) {
            return Err(Refusal::syntax(
                value.at.clone(),
                &format!("{name} is not a constant or variable of {}", module.name),
            ));
        }
        let target = format!("{}!{name}", prefix.unwrap_or(&module.name));
        let mut params = Vec::new();
        let mut body = value.clone();
        if let Some((_, arity)) = operators.iter().find(|(operator, _)| operator == name) {
            match &value.kind {
                Kind::Name(operator, args) if args.is_empty() => {
                    if let Some(def) = defs
                        .iter()
                        .find(|def| super::table_keys::captures(def, name, operator))
                    {
                        return Err(Refusal::unsupported(
                            value.at.clone(),
                            &format!(
                                "WITH {name} <- {operator}: the definition {} of {} calls {name} inside the scope of a bound name {operator}; the import renames {name} by name, so that call would mean the bound {operator}",
                                def.name, module.name
                            ),
                        ));
                    }
                    #[cfg(test)]
                    super::semantic::observe::renamed(name, operator);
                    map.insert(name.clone(), operator.clone());
                    continue;
                }
                Kind::Lambda(names, lambda) if names.len() == *arity => {
                    params = names.iter().map(|name| (name.clone(), 0)).collect();
                    body = (**lambda).clone();
                }
                _ => {
                    return Err(Refusal::unsupported(
                        value.at.clone(),
                        "a substitution for an operator parameter that is neither an operator name nor a LAMBDA of its arity (census INST3)",
                    ));
                }
            }
        }
        map.insert(name.clone(), target.clone());
        #[cfg(test)]
        super::semantic::observe::substitution(&value.at);
        added.push(Def {
            name: target,
            params,
            body: DefBody::Expr(body),
            at: value.at.clone(),
            symbol: false,
            recursive: false,
            local: false,
        });
    }
    for def in &defs {
        map.insert(def.name.clone(), qualified(&def.name));
    }
    for name in assumes.iter().filter_map(|(name, _)| name.as_ref()) {
        map.insert(name.clone(), qualified(name));
    }
    for mut def in defs {
        if matches!(def.body, DefBody::Instance(_)) {
            return Err(Refusal::unsupported(
                def.at.clone(),
                &format!("{}: an INSTANCE inside an instanced module", module.name),
            ));
        }
        let mut bound: Vec<String> = def.params.iter().map(|(name, _)| name.clone()).collect();
        match &mut def.body {
            DefBody::Expr(body) => rename(body, &map, &mut bound),
            DefBody::Function(binders, body) => {
                let pushed = binders_in(binders, &map, &mut bound);
                rename(body, &map, &mut bound);
                bound.truncate(bound.len() - pushed);
            }
            DefBody::Instance(_) => unreachable!("refused above"),
        }
        def.name = qualified(&def.name);
        added.push(def);
    }
    let mut skipped = Vec::new();
    for (name, mut expr) in assumes {
        skipped.push(expr.at.clone());
        let Some(name) = name else {
            continue;
        };
        rename(&mut expr, &map, &mut Vec::new());
        added.push(Def {
            name: qualified(&name),
            params: Vec::new(),
            at: expr.at.clone(),
            body: DefBody::Expr(expr),
            symbol: false,
            recursive: false,
            local: false,
        });
    }
    Ok(Added {
        defs: added,
        assumes: Vec::new(),
        renames: map,
        skipped,
    })
}

pub fn rename(e: &mut Expr, map: &HashMap<String, String>, bound: &mut Vec<String>) {
    crate::stack::maybe_grow(|| rename_inner(e, map, bound))
}

fn rename_inner(e: &mut Expr, map: &HashMap<String, String>, bound: &mut Vec<String>) {
    if let Some(origin) = &mut e.enabled_instance {
        origin.rename(map);
    }
    for cast in &mut e.casts {
        super::cast::rename_type(cast, map, bound);
    }
    match &mut e.kind {
        Kind::Name(name, args) => {
            if !bound.contains(name)
                && let Some(target) = map.get(name.as_str())
            {
                *name = target.clone();
            }
            for arg in args {
                rename(arg, map, bound);
            }
        }
        Kind::Through(path, args) => {
            if let Some(first) = path.first_mut()
                && !bound.contains(first)
                && let Some(target) = map.get(first.as_str())
            {
                *first = target.clone();
            }
            for arg in args {
                rename(arg, map, bound);
            }
        }
        Kind::SetFilter(binder, body) => {
            let pushed = binders_in(std::slice::from_mut(&mut **binder), map, bound);
            rename(body, map, bound);
            bound.truncate(bound.len() - pushed);
        }
        Kind::SetMap(body, binders)
        | Kind::FnCons(binders, body)
        | Kind::Quant(_, binders, body) => {
            let pushed = binders_in(binders, map, bound);
            rename(body, map, bound);
            bound.truncate(bound.len() - pushed);
        }
        Kind::Choose(binder, body) => {
            let pushed = binders_in(std::slice::from_mut(&mut **binder), map, bound);
            rename(body, map, bound);
            bound.truncate(bound.len() - pushed);
        }
        Kind::Let(defs, body) => {
            let before = bound.len();
            for def in defs.iter_mut() {
                let params: Vec<String> = def.params.iter().map(|(name, _)| name.clone()).collect();
                let outer = bound.len();
                bound.push(def.name.clone());
                bound.extend(params);
                match &mut def.body {
                    DefBody::Expr(value) => rename(value, map, bound),
                    DefBody::Function(binders, value) => {
                        let pushed = binders_in(binders, map, bound);
                        rename(value, map, bound);
                        bound.truncate(bound.len() - pushed);
                    }
                    DefBody::Instance(_) => {}
                }
                bound.truncate(outer);
                bound.push(def.name.clone());
            }
            rename(body, map, bound);
            bound.truncate(before);
        }
        Kind::Lambda(names, body) => {
            let before = bound.len();
            bound.extend(names.iter().cloned());
            rename(body, map, bound);
            bound.truncate(before);
        }
        Kind::Except(base, updates) => {
            rename(base, map, bound);
            for (path, value) in updates {
                for step in path {
                    if let PathStep::Index(keys) = step {
                        for key in keys {
                            rename(key, map, bound);
                        }
                    }
                }
                rename(value, map, bound);
            }
        }
        Kind::Unary(_, a)
        | Kind::Prime(a)
        | Kind::Field(a, _)
        | Kind::Unchanged(a)
        | Kind::Enabled(a)
        | Kind::Always(a)
        | Kind::Eventually(a) => rename(a, map, bound),
        Kind::Binary(_, a, b) | Kind::FnSet(a, b) | Kind::Action(_, a, b) | Kind::Fair(_, a, b) => {
            rename(a, map, bound);
            rename(b, map, bound);
        }
        Kind::Apply(f, args) => {
            rename(f, map, bound);
            for arg in args {
                rename(arg, map, bound);
            }
        }
        Kind::Junction(_, items) | Kind::SetEnum(items) | Kind::Tuple(items) => {
            for item in items {
                rename(item, map, bound);
            }
        }
        Kind::Record(fields) | Kind::RecordSet(fields) => {
            for (_, value) in fields {
                rename(value, map, bound);
            }
        }
        Kind::If(c, a, b) => {
            rename(c, map, bound);
            rename(a, map, bound);
            rename(b, map, bound);
        }
        Kind::Case(arms, other) => {
            for (guard, value) in arms {
                rename(guard, map, bound);
                rename(value, map, bound);
            }
            if let Some(other) = other {
                rename(other, map, bound);
            }
        }
        Kind::Num(_)
        | Kind::Str(_)
        | Kind::Bool(_)
        | Kind::At
        | Kind::Unsupported(_)
        | Kind::OpArg(_) => {}
    }
}

fn binders_in(
    binders: &mut [Binder],
    map: &HashMap<String, String>,
    bound: &mut Vec<String>,
) -> usize {
    for binder in binders.iter_mut() {
        if let Some(domain) = &mut binder.domain {
            rename(domain, map, bound);
        }
    }
    let mut pushed = 0;
    for binder in binders.iter() {
        match &binder.pattern {
            Pattern::Name(name) => {
                bound.push(name.clone());
                pushed += 1;
            }
            Pattern::Tuple(names) => {
                bound.extend(names.iter().cloned());
                pushed += names.len();
            }
        }
    }
    pushed
}
