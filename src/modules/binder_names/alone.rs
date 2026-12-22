use super::*;
use crate::check::scoped;

const ACTION_AS_VALUE: &str =
    "actions cannot be used as values; use the action in step, or test it in a step invariant";
const BOUND_CALLEE: &str = "expected a function value";

pub(super) fn refuse_action_call(declarations: &[Decl]) -> Result<()> {
    let actions = declarations
        .iter()
        .filter(|declaration| {
            matches!(
                declaration.kind,
                DeclKind::Action(..) | DeclKind::Branch(..)
            )
        })
        .map(|declaration| declaration.name.as_str())
        .collect::<BTreeSet<_>>();
    if actions.is_empty() {
        return Ok(());
    }
    for declaration in declarations {
        let DeclKind::Property(kind, body) = &declaration.kind else {
            continue;
        };
        if kind != "invariant" && kind != "temporal" {
            continue;
        }
        let Some(call) = action_call_under_binder(body, &actions) else {
            continue;
        };
        let steps = crate::check::step_names(declarations, &NameTable::default());
        let reads_step = if kind == "invariant" {
            let steps = steps.iter().map(String::as_str).collect();
            crate::check::block_reads_after(body)
                || crate::check::block_reads_action_outside_enabled(body, &steps)
        } else {
            crate::check::temporal_step_spans(&steps, body)
                .iter()
                .any(|form| form.start <= call.start && call.end <= form.end)
        };
        return Err(call.error(if reads_step {
            BOUND_CALLEE
        } else if kind == "temporal" {
            crate::check::TEMPORAL_STEP_PLACEMENT
        } else {
            ACTION_AS_VALUE
        }));
    }
    Ok(())
}

fn action_call_under_binder(body: &Block, actions: &BTreeSet<&str>) -> Option<Span> {
    let mut found = None;
    scoped::walk_block(body, &mut scoped::Bound::default(), &mut |part, bound| {
        if found.is_some() {
            return false;
        }
        let ExprKind::Call(callee, _) = &part.kind else {
            return true;
        };
        match &callee.kind {
            ExprKind::Name(name) if name == "$enabled" => false,
            ExprKind::Name(name) if actions.contains(name.as_str()) && bound.contains(name) => {
                found = Some(part.span.clone());
                false
            }
            _ => true,
        }
    });
    found
}

pub(super) fn primed_let(declarations: &[Decl], primed: PrimedLet) -> Diagnostic {
    let PrimedLet { name, value, span } = primed;
    let prime = Expr {
        kind: ExprKind::Prime(name.clone()),
        span: span.clone(),
    };
    let mut scope = declarations
        .iter()
        .filter(|declaration| !matches!(declaration.kind, DeclKind::Property(..)))
        .cloned()
        .collect::<Vec<_>>();
    scope.push(Decl {
        name: "$primed_let".into(),
        name_span: span.clone(),
        type_parameters: Vec::new(),
        kind: DeclKind::Property(
            "invariant".into(),
            Block {
                bindings: vec![(name.clone(), value)],
                value: prime,
                span: span.clone(),
            },
        ),
        span: span.clone(),
        public: false,
        expectations: Vec::new(),
        allowances: Vec::new(),
        env: false,
        synthetic_eval: false,
        process: None,
    });
    let message = match crate::check::canonicalize_property_primes(&mut scope) {
        Err(error) => error.message,
        Ok(_) => format!("{name} is a let value, fixed when it is computed"),
    };
    span.error(generated_names::authored_text(&message).into_owned())
}
