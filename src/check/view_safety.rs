use super::*;

mod reads;
use reads::{expression_reads, is_constant, model_steps, reads_of_name, type_cannot_fail};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ViewSafety {
    ProvedSafe { shown: Vec<String> },
    Unknown { reasons: Vec<ViewReason> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewReason {
    pub text: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecView {
    pub spec: String,
    pub view: String,
    pub span: Span,
    pub safety: ViewSafety,
}

impl SpecView {
    pub fn proved_safe(&self) -> bool {
        matches!(self.safety, ViewSafety::ProvedSafe { .. })
    }

    pub fn first_reason(&self) -> Option<&ViewReason> {
        match &self.safety {
            ViewSafety::ProvedSafe { .. } => None,
            ViewSafety::Unknown { reasons } => reasons.first(),
        }
    }
}

pub fn drop_views(model: &mut Checked) -> Vec<(String, String)> {
    let mut dropped = Vec::new();
    for declaration in &mut model.declarations {
        if let DeclKind::Spec { view, .. } = &mut declaration.kind
            && let Some(clause) = view.take()
        {
            dropped.push((
                model.names.display(&declaration.name).to_string(),
                model.names.display(&clause.target.name).to_string(),
            ));
        }
    }
    for declaration in &mut model.authored_declarations {
        if let DeclKind::Spec { view, .. } = &mut declaration.kind {
            *view = None;
        }
    }
    dropped
}

pub fn view_safety(model: &Checked) -> Vec<SpecView> {
    model
        .declarations
        .iter()
        .filter_map(|declaration| spec_view_safety(model, &declaration.name))
        .collect()
}

pub fn spec_view_safety(model: &Checked, spec: &str) -> Option<SpecView> {
    let declaration = model
        .declarations
        .iter()
        .find(|declaration| declaration.name == spec)?;
    let DeclKind::Spec {
        view: Some(view),
        checks,
        fairness,
        refinements,
        constraints,
        action_constraints,
        ..
    } = &declaration.kind
    else {
        return None;
    };
    let declarations = model
        .declarations
        .iter()
        .chain(model.authored_declarations.iter())
        .map(|declaration| (declaration.name.as_str(), declaration))
        .rev()
        .collect::<BTreeMap<_, _>>();
    let display = |name: &str| model.names.display(name).to_string();
    let view_name = display(&view.target.name);
    let mut reasons = Vec::new();
    let mut shown = BTreeSet::new();
    if let Some(span) = one_to_one(&view.target.name, &declarations, &mut shown, 0, &view.span) {
        reasons.push(ViewReason {
            text: format!(
                "view {view_name} computes a value from the state, so two states with different values can have one view value; the rule accepts only a tuple or a record of state variables"
            ),
            span,
        });
    }
    let both: [&[Decl]; 2] = [&model.declarations, &model.authored_declarations];
    let steps = both
        .iter()
        .flat_map(|list| model_steps(list, &declarations))
        .collect::<Vec<_>>();
    let states = declarations
        .values()
        .filter(|declaration| matches!(declaration.kind, DeclKind::State { .. }))
        .map(|declaration| declaration.name.as_str())
        .collect::<BTreeSet<_>>();
    for state in &states {
        let has_init = |list: &[Decl]| {
            list.iter()
                .any(|declaration| matches!(declaration.kind, DeclKind::Init(_)))
        };
        if !shown.contains(state)
            && is_constant(state, &steps, both[0], &declarations)
            && (!has_init(both[1]) || is_constant(state, &steps, both[1], &declarations))
        {
            shown.insert(*state);
        }
    }
    let hidden = states.difference(&shown).copied().collect::<BTreeSet<_>>();
    let hidden_names = |read: &BTreeSet<&str>| {
        read.iter()
            .filter(|state| hidden.contains(*state))
            .map(|state| display(state))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let mut refuse = |read: &BTreeSet<&str>, what: String, span: &Span| {
        if read.iter().any(|state| hidden.contains(state)) {
            reasons.push(ViewReason {
                text: format!(
                    "{what} reads {}, which view {view_name} hides",
                    hidden_names(read)
                ),
                span: span.clone(),
            });
        }
    };
    let selected = checks
        .iter()
        .flat_map(|check| {
            check
                .properties
                .iter()
                .map(|property| property.name.as_str())
        })
        .collect::<BTreeSet<_>>();
    let mut reads_change = (!fairness.is_empty()).then(|| "a fairness clause".to_string());
    for declaration in &model.declarations {
        let DeclKind::Property(kind, body) = &declaration.kind else {
            continue;
        };
        let job = model.names.job_property(&declaration.name);
        if (!selected.is_empty() && !selected.contains(job))
            || declaration.name.contains("__talia_refinement_")
            || declaration.name.contains(crate::modules::WATCH_MARK)
        {
            continue;
        }
        if reads_change.is_none() {
            let name = display(job);
            if kind == "temporal" {
                reads_change = Some(format!("the temporal property {name}"));
            } else if kind == "invariant" && block_is_step_invariant(model, body) {
                reads_change = Some(format!("the step invariant {name}"));
            }
        }
        let read = reads_of_name(&declaration.name, &declarations);
        refuse(
            &read,
            format!("property {}", display(job)),
            &declaration.span,
        );
    }
    for step in &steps {
        refuse(
            &step.reads,
            format!("{} {}", step.what, display(step.name)),
            &step.span,
        );
    }
    for clause in constraints {
        let read = reads_of_name(&clause.target.name, &declarations);
        refuse(
            &read,
            format!("constraint {}", display(&clause.target.name)),
            &clause.span,
        );
    }
    for clause in action_constraints {
        let read = expression_reads(&clause.value, &declarations);
        refuse(&read, "an action constraint".into(), &clause.span);
        if reads_change.is_none() && expr_tests_action(model, &clause.value) {
            reads_change = Some("an action constraint that names an action".into());
        }
    }
    for refinement in refinements {
        let target = display(&refinement.target.name);
        for (what, name) in refinement_reads(refinement) {
            let read = reads_of_name(name, &declarations);
            refuse(
                &read,
                format!("the {what} of refinement {target}"),
                &refinement.span,
            );
        }
        if reads_change.is_none() && !refinement.fairness.is_empty() {
            reads_change = Some(format!("the fairness of refinement {target}"));
        }
    }
    for clause in fairness {
        let read = expression_reads(&clause.target, &declarations);
        refuse(&read, "a fairness clause".into(), &clause.span);
    }
    for state in &hidden {
        let declaration = declarations[state];
        if !type_cannot_fail(declaration) {
            reasons.push(ViewReason {
                text: format!(
                    "hidden variable {} has a range or a domain, so the type check of a state reads it",
                    display(state)
                ),
                span: declaration.span.clone(),
            });
        }
        if let Some(reader) = &reads_change
            && let Some(step) = steps.iter().find(|step| step.writes.contains(state))
        {
            reasons.push(ViewReason {
                text: format!(
                    "{} {} writes hidden variable {}, and spec {} has {reader}, which reads whether a step changes the state",
                    step.what,
                    display(step.name),
                    display(state),
                    display(spec)
                ),
                span: step.span.clone(),
            });
        }
    }
    let safety = if reasons.is_empty() {
        ViewSafety::ProvedSafe {
            shown: shown.iter().map(|state| state.to_string()).collect(),
        }
    } else {
        ViewSafety::Unknown { reasons }
    };
    Some(SpecView {
        spec: spec.to_string(),
        view: view.target.name.clone(),
        span: view.span.clone(),
        safety,
    })
}

fn refinement_reads(refinement: &RefinementClause) -> Vec<(&'static str, &str)> {
    let mut names = vec![
        ("mapped initial state", refinement.init.as_deref()),
        ("abstract step", refinement.step.as_deref()),
        ("index set", refinement.index_domain.as_deref()),
    ];
    for clause in &refinement.fairness {
        names.push(("fair abstract step", Some(clause.action.as_str())));
        names.push(("fair abstract guard", Some(clause.guard.as_str())));
        names.push(("fair argument values", clause.values.as_deref()));
        names.push(("fair index set", clause.index_domain.as_deref()));
        for argument in &clause.arguments {
            names.push(("fair argument", Some(argument.as_str())));
        }
    }
    names
        .into_iter()
        .filter_map(|(what, name)| Some((what, name?)))
        .collect()
}

pub(super) type Declarations<'a> = BTreeMap<&'a str, &'a Decl>;

fn one_to_one<'a>(
    name: &str,
    declarations: &Declarations<'a>,
    shown: &mut BTreeSet<&'a str>,
    depth: usize,
    place: &Span,
) -> Option<Span> {
    let Some(declaration) = declarations.get(name) else {
        return Some(place.clone());
    };
    match &declaration.kind {
        DeclKind::State { .. } => {
            shown.insert(declaration.name.as_str());
            None
        }
        DeclKind::Derived(value) if depth < 64 => {
            one_to_one_expression(value, declarations, shown, depth + 1)
        }
        DeclKind::Const(..) | DeclKind::Param(_) => None,
        _ => Some(declaration.span.clone()),
    }
}

fn one_to_one_expression<'a>(
    value: &Expr,
    declarations: &Declarations<'a>,
    shown: &mut BTreeSet<&'a str>,
    depth: usize,
) -> Option<Span> {
    match &value.unparenthesized().kind {
        ExprKind::Name(name) if declarations.contains_key(name.as_str()) => {
            one_to_one(name, declarations, shown, depth, &value.span)
        }
        ExprKind::Tuple(parts) => parts
            .iter()
            .find_map(|part| one_to_one_expression(part, declarations, shown, depth)),
        ExprKind::Record {
            copy: None, fields, ..
        } => fields
            .iter()
            .find_map(|(_, part, _)| one_to_one_expression(part, declarations, shown, depth)),
        _ => Some(value.span.clone()),
    }
}
