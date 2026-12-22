use super::*;

pub fn incoming(module: &tla::Module, roots: &[(ExprId, tla::Id)]) -> ast::Result<()> {
    use tla::Kind;
    let mut checked = BTreeSet::new();
    let mut pending = roots.iter().map(|(_, id)| *id).collect::<Vec<_>>();
    while let Some(id) = pending.pop() {
        if !checked.insert(id.0) {
            continue;
        }
        let node = &module.expressions[id.0];
        match &node.kind {
            Kind::Prime(_) => {
                return Err(node
                    .origin
                    .error("translation invariant: a source value expression reads primed state"));
            }
            Kind::Unary(_, v) | Kind::Field(v, _) => pending.push(*v),
            Kind::Binary(_, a, b) | Kind::Index(a, b) => pending.extend([*a, *b]),
            Kind::And(values) | Kind::Or(values) | Kind::Tuple(values) | Kind::Set(values) => {
                pending.extend(values)
            }
            Kind::FunctionLiteral(entries) => {
                for (key, value) in entries {
                    pending.extend([*key, *value]);
                }
            }
            Kind::Call(f, args) => {
                pending.push(*f);
                pending.extend(args);
            }
            Kind::If { condition, yes, no } => pending.extend([*condition, *yes, *no]),
            Kind::Map { binders, value } | Kind::SetMapCartesian { binders, value } => {
                pending.extend(binders.iter().map(|(_, domain)| *domain));
                pending.push(*value);
            }
            Kind::Quant { domain, value, .. }
            | Kind::Choose {
                domain,
                predicate: value,
                ..
            }
            | Kind::SetFilter {
                domain,
                predicate: value,
                ..
            } => pending.extend([*domain, *value]),
            Kind::SetMap {
                binders,
                value,
                predicate,
            } => {
                pending.extend(binders.iter().map(|(_, domain)| *domain));
                pending.extend(predicate);
                pending.push(*value);
            }
            Kind::Case(arms) => {
                for (condition, value) in arms {
                    pending.extend(condition);
                    pending.push(*value);
                }
            }
            Kind::Stutter { .. } => {
                return Err(node.origin.error(
                    "translation invariant: execution wrapper in a source value expression",
                ));
            }
            _ => {}
        }
    }
    Ok(())
}
