//! Delta minimization: remove declarations and statements, and replace
//! sub-expressions by smaller ones, while the failure keeps its signature.

use std::time::{Duration, Instant};

use crate::generated::model::*;

#[derive(Clone, Debug)]
enum Edit {
    Spec(usize),
    Scenario(usize),
    Prop(usize),
    Action(usize),
    Stutter,
    Stmt(usize, usize),
    Param(usize),
    Derived(usize),
    Const(usize),
    Fn(usize),
    State(usize),
    Record(usize),
    Enum(usize),
    Expr(usize, usize, usize),
}

fn edits(m: &Model) -> Vec<Edit> {
    let mut out = Vec::new();
    let live_specs = m.specs.iter().filter(|s| !s.removed).count();
    if live_specs > 1 {
        out.extend(
            (0..m.specs.len())
                .filter(|i| !m.specs[*i].removed)
                .map(Edit::Spec),
        );
    }
    let live_scenarios = m.scenarios.iter().filter(|s| !s.removed).count();
    if live_scenarios > 1 {
        out.extend(
            (0..m.scenarios.len())
                .filter(|i| !m.scenarios[*i].removed)
                .map(Edit::Scenario),
        );
    }
    out.extend(
        (0..m.props.len())
            .filter(|i| !m.props[*i].removed)
            .map(Edit::Prop),
    );
    let live_actions = m.actions.iter().filter(|a| !a.removed).count();
    if live_actions > 1 {
        out.extend(
            (0..m.actions.len())
                .filter(|i| !m.actions[*i].removed)
                .map(Edit::Action),
        );
    }
    if m.step.contains(&StepAlt::Stutter) && live_actions > 0 {
        out.push(Edit::Stutter);
    }
    let statements = count_statements(m);
    for k in 0..statements {
        for option in 0..6 {
            out.push(Edit::Stmt(k, option));
        }
    }
    let u = uses(m);
    out.extend(
        (0..m.params.len())
            .filter(|i| !m.params[*i].removed && !u.params[*i])
            .map(Edit::Param),
    );
    out.extend(
        (0..m.deriveds.len())
            .filter(|i| !m.deriveds[*i].removed && !u.deriveds[*i])
            .map(Edit::Derived),
    );
    out.extend(
        (0..m.consts.len())
            .filter(|i| !m.consts[*i].removed && !u.consts[*i])
            .map(Edit::Const),
    );
    out.extend(
        (0..m.fns.len())
            .filter(|i| !m.fns[*i].removed && !u.fns[*i])
            .map(Edit::Fn),
    );
    let live_states = m.states.iter().filter(|s| !s.removed).count();
    if live_states > 1 {
        out.extend(
            (0..m.states.len())
                .filter(|i| !m.states[*i].removed && !u.states[*i])
                .map(Edit::State),
        );
    }
    out.extend(
        (0..m.records.len())
            .filter(|i| !m.records[*i].removed && !u.records[*i])
            .map(Edit::Record),
    );
    out.extend(
        (0..m.enums.len())
            .filter(|i| !m.enums[*i].removed && !u.enums[*i])
            .map(Edit::Enum),
    );
    for (root, e) in exprs(m).iter().enumerate() {
        for node in 0..e.size() {
            for option in 0..4 {
                out.push(Edit::Expr(root, node, option));
            }
        }
    }
    out
}

fn apply(m: &Model, edit: &Edit) -> Option<Model> {
    let mut c = m.clone();
    match *edit {
        Edit::Spec(i) => c.specs[i].removed = true,
        Edit::Scenario(i) => c.scenarios[i].removed = true,
        Edit::Prop(i) => c.props[i].removed = true,
        Edit::Action(i) => {
            c.actions[i].removed = true;
            c.step.retain(|alt| *alt != StepAlt::Call(i));
            for spec in &mut c.specs {
                spec.fair.retain(|(a, _)| *a != i);
            }
        }
        Edit::Stutter => c.step.retain(|alt| *alt != StepAlt::Stutter),
        Edit::Stmt(k, option) => {
            if !stmt_edit(&mut c, k, option) {
                return None;
            }
        }
        Edit::Param(i) => {
            c.params[i].removed = true;
            if c.params.iter().all(|p| p.removed) {
                for s in &mut c.scenarios {
                    s.removed = true;
                }
                for spec in &mut c.specs {
                    spec.runs.clear();
                }
            }
        }
        Edit::Derived(i) => c.deriveds[i].removed = true,
        Edit::Const(i) => c.consts[i].removed = true,
        Edit::Fn(i) => c.fns[i].removed = true,
        Edit::State(i) => c.states[i].removed = true,
        Edit::Record(i) => c.records[i].removed = true,
        Edit::Enum(i) => c.enums[i].removed = true,
        Edit::Expr(root, node, option) => {
            let mut roots = exprs_mut(&mut c);
            let target = roots.get_mut(root)?;
            let mut counter = 0;
            if !replace_node(target, node, option, &mut counter) {
                return None;
            }
        }
    }
    Some(c)
}

fn count_statements(m: &Model) -> usize {
    fn count(list: &[Stmt]) -> usize {
        list.iter()
            .map(|s| {
                1 + match s {
                    Stmt::Choose(_, _, _, inner) => count(inner),
                    Stmt::When(_, a, e) => count(a) + count(e),
                    _ => 0,
                }
            })
            .sum()
    }
    m.actions
        .iter()
        .filter(|a| !a.removed)
        .map(|a| count(&a.body))
        .sum()
}

fn stmt_edit(m: &mut Model, target: usize, option: usize) -> bool {
    let mut counter = 0;
    for a in m.actions.iter_mut().filter(|a| !a.removed) {
        if let Some(applied) = edit_list(&mut a.body, target, option, &mut counter) {
            return applied;
        }
    }
    false
}

/// `Some(applied)` once the target statement is reached.
fn edit_list(
    list: &mut Vec<Stmt>,
    target: usize,
    option: usize,
    counter: &mut usize,
) -> Option<bool> {
    let mut i = 0;
    while i < list.len() {
        if *counter == target {
            return Some(apply_stmt(list, i, option));
        }
        *counter += 1;
        match &mut list[i] {
            Stmt::Choose(_, _, _, inner) => {
                if let Some(applied) = edit_list(inner, target, option, counter) {
                    return Some(applied);
                }
            }
            Stmt::When(_, a, e) => {
                if let Some(applied) = edit_list(a, target, option, counter) {
                    return Some(applied);
                }
                if let Some(applied) = edit_list(e, target, option, counter) {
                    return Some(applied);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn apply_stmt(list: &mut Vec<Stmt>, i: usize, option: usize) -> bool {
    let replacement: Option<Vec<Stmt>> = match (&list[i], option) {
        (Stmt::Require(_) | Stmt::Let(..), 0) => Some(vec![]),
        (Stmt::When(_, a, _), 0) => Some(a.clone()),
        (Stmt::When(_, _, e), 1) => Some(e.clone()),
        (Stmt::Choose(_, _, _, inner), 0) => Some(inner.clone()),
        (Stmt::Next(writes), n) if n < writes.len() && n < 4 => {
            let mut writes = writes.clone();
            writes.remove(n);
            Some(vec![Stmt::Next(writes)])
        }
        (Stmt::Next(writes), 5) => {
            writes
                .iter()
                .position(|w| matches!(w, Write::If(..)))
                .map(|position| {
                    let mut writes = writes.clone();
                    let Write::If(_, then, _) = writes.remove(position) else {
                        unreachable!()
                    };
                    for (offset, w) in then.into_iter().enumerate() {
                        writes.insert(position + offset, w);
                    }
                    vec![Stmt::Next(writes)]
                })
        }
        _ => None,
    };
    match replacement {
        Some(stmts) => {
            list.remove(i);
            for (offset, s) in stmts.into_iter().enumerate() {
                list.insert(i + offset, s);
            }
            true
        }
        None => false,
    }
}

fn replace_node(e: &mut Expr, target: usize, option: usize, counter: &mut usize) -> bool {
    if *counter == target {
        let replacement = match (&*e, option) {
            (Expr::If(_, t, _), 0) => Some((**t).clone()),
            (Expr::If(_, _, f), 1) => Some((**f).clone()),
            (
                Expr::Bin(
                    BinOp::And
                    | BinOp::Or
                    | BinOp::Implies
                    | BinOp::Union
                    | BinOp::Intersect
                    | BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul,
                    a,
                    c,
                ),
                n @ (0 | 1),
            ) => Some(if n == 0 { (**a).clone() } else { (**c).clone() }),
            (Expr::Not(a) | Expr::Neg(a), 0) => Some((**a).clone()),
            (Expr::Case(_, _, arms), 0) => Some(arms[0].clone()),
            (Expr::Lib(Lib::Min | Lib::Max, _, args), n @ (0 | 1)) => Some(args[n].clone()),
            (
                Expr::Bin(
                    BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::In
                    | BinOp::NotIn
                    | BinOp::Subseteq,
                    ..,
                )
                | Expr::Quant(..)
                | Expr::Lib(Lib::SetIsEmpty | Lib::ListContains, ..),
                n @ (2 | 3),
            ) => Some(Expr::Bool(n == 2)),
            _ => None,
        };
        return match replacement {
            Some(r) => {
                *e = r;
                true
            }
            None => false,
        };
    }
    *counter += 1;
    for child in e.children_mut() {
        if *counter > target {
            break;
        }
        if replace_node(child, target, option, counter) {
            return true;
        }
    }
    false
}

pub struct Minimized {
    pub model: Model,
    pub steps: usize,
    pub tries: usize,
    pub secs: f64,
}

/// Greedy one-edit-at-a-time reduction; restarts from the largest edits after
/// every success, stops when no edit keeps the failure or the budget is spent.
pub fn minimize(model: &Model, fails: &dyn Fn(&Model) -> bool, budget: Duration) -> Minimized {
    let start = Instant::now();
    let mut current = model.clone();
    let mut steps = 0;
    let mut tries = 0;
    'outer: loop {
        for edit in edits(&current) {
            if start.elapsed() > budget {
                break 'outer;
            }
            let Some(candidate) = apply(&current, &edit) else {
                continue;
            };
            tries += 1;
            // A harness panic on a malformed candidate rejects the candidate.
            if crate::generated::harness::catch(|| fails(&candidate)).unwrap_or(false) {
                current = candidate;
                steps += 1;
                continue 'outer;
            }
        }
        break;
    }
    Minimized {
        model: current,
        steps,
        tries,
        secs: start.elapsed().as_secs_f64(),
    }
}
