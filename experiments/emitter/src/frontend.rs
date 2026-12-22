//! Shared experiment boundary: reuse production parsing/checking, then normalize
//! scalar expressions, local bindings and named zero-argument branches/actions.
use crate::{Action, Model, binary, current};
use std::collections::BTreeMap;
use talia::{ast as source, check, parser};
use tla_syntax::{Expr, token::Op};

type Env = BTreeMap<String, Expr>;

pub fn read(file: &str, text: &str) -> Result<Model, String> {
    let parsed = parser::parse(file, text).map_err(|error| error.to_string())?;
    let checked = check::check(parsed).map_err(|error| error.to_string())?;
    let declarations = checked.declarations;
    let mut states = Vec::new();
    for decl in &declarations {
        if let source::DeclKind::State { domain, .. } = &decl.kind {
            if domain.is_some() {
                return Err("experiment supports scalar state only".into());
            }
            states.push(format!("v_{}", decl.name));
        }
    }
    let env: Env = declarations
        .iter()
        .filter(|decl| matches!(decl.kind, source::DeclKind::State { .. }))
        .zip(&states)
        .map(|(decl, name)| (decl.name.clone(), current(name)))
        .collect();
    let initial = declarations
        .iter()
        .find_map(|decl| {
            if let source::DeclKind::Init(values) = &decl.kind {
                let updates = values
                    .iter()
                    .map(|statement| match &statement.kind {
                        source::StmtKind::Init(update) => Ok(update.clone()),
                        _ => Err("experiment excludes nondeterministic initialization".into()),
                    })
                    .collect::<Result<Vec<_>, String>>();
                Some(updates.and_then(|updates| slots(&updates, &states, &env)))
            } else {
                None
            }
        })
        .ok_or("missing init")??;
    let initial = initial
        .into_iter()
        .map(|value| value.ok_or_else(|| "missing initial value".into()))
        .collect::<Result<Vec<_>, String>>()?;
    let body = declarations
        .iter()
        .find_map(|decl| {
            if let source::DeclKind::Step(body) = &decl.kind {
                Some(body)
            } else {
                None
            }
        })
        .ok_or("missing step")?;
    let action = body_action(body, &states, &env, &declarations)?;
    Ok(Model {
        states,
        initial,
        action,
    })
}

fn value(expr: &source::Expr, env: &Env) -> Result<Expr, String> {
    use source::ExprKind as S;
    Ok(match &expr.kind {
        S::Bool(v) => Expr::Bool(*v),
        S::Int(v) => Expr::Num(
            v.parse()
                .map_err(|_| "target crate limits integers to i64")?,
        ),
        S::String(v) => Expr::Str(v.clone()),
        S::Name(name) => env
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unsupported experiment name: {name}"))?,
        S::Unary(op, inner) => Expr::Unary(
            match op.as_str() {
                "!" => Op::Not,
                "-" => Op::Minus,
                _ => return Err(format!("unsupported unary {op}")),
            },
            Box::new(value(inner, env)?),
        ),
        S::Binary(op, left, right) => binary(
            match op.as_str() {
                "==" => Op::Eq,
                "!=" => Op::Neq,
                "+" => Op::Plus,
                "-" => Op::Minus,
                "*" => Op::Times,
                "<" => Op::Lt,
                ">" => Op::Gt,
                "<=" => Op::Le,
                ">=" => Op::Ge,
                "&&" => Op::And,
                "||" => Op::Or,
                "=>" => Op::Implies,
                _ => return Err(format!("unsupported binary {op}")),
            },
            value(left, env)?,
            value(right, env)?,
        ),
        _ => return Err("experiment expression is outside scalar subset".into()),
    })
}

fn slots(
    updates: &[source::Update],
    states: &[String],
    env: &Env,
) -> Result<Vec<Option<Expr>>, String> {
    let mut result = vec![None; states.len()];
    for update in updates {
        let source::ExprKind::Name(name) = &update.target.kind else {
            return Err("experiment excludes indexed writes".into());
        };
        let index = states
            .iter()
            .position(|state| state == &format!("v_{name}"))
            .ok_or("unknown state")?;
        if update.uniform {
            return Err("experiment excludes uniform maps".into());
        }
        result[index] = Some(value(&update.value, env)?);
    }
    Ok(result)
}

fn body_action(
    body: &[source::Stmt],
    states: &[String],
    env: &Env,
    declarations: &[source::Decl],
) -> Result<Action, String> {
    let (first, rest) = body.split_first().ok_or("empty action")?;
    use source::StmtKind as S;
    match &first.kind {
        S::Require(guard) => Ok(Action::Guard(
            value(guard, env)?,
            Box::new(body_action(rest, states, env, declarations)?),
        )),
        S::Let(name, expr) => {
            let mut inner = env.clone();
            inner.insert(name.clone(), value(expr, env)?);
            body_action(rest, states, &inner, declarations)
        }
        S::Next(next) => {
            if !next.fragments.is_empty() {
                return Err("experiment excludes update fragments".into());
            }
            Ok(Action::Next(slots(&next.updates, states, env)?))
        }
        S::Inline(body) => body_action(body, states, env, declarations),
        S::Choose { binder: None, body } => Ok(Action::Choice(
            body.iter()
                .map(|statement| {
                    body_action(std::slice::from_ref(statement), states, env, declarations)
                })
                .collect::<Result<_, _>>()?,
        )),
        S::Invoke(expr) => {
            let source::ExprKind::Name(name) = &expr.kind else {
                return Err("experiment only expands zero-argument names".into());
            };
            let decl = declarations
                .iter()
                .find(|decl| &decl.name == name)
                .ok_or("unknown action")?;
            match &decl.kind {
                source::DeclKind::Action(params, body) | source::DeclKind::Branch(params, body)
                    if params.is_empty() =>
                {
                    body_action(body, states, env, declarations)
                }
                _ => Err("experiment invocation is outside subset".into()),
            }
        }
        _ => Err("experiment action is outside scalar subset".into()),
    }
}
