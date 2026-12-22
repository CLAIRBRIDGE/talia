use super::*;

mod mapping;
pub(super) use mapping::Owner;
use mapping::mapping_form;

#[derive(Clone, Debug)]
pub(super) struct Refusal {
    reason: String,
    fix: String,
}

impl Refusal {
    fn new(reason: String, fix: &str) -> Self {
        Self {
            reason,
            fix: fix.into(),
        }
    }

    pub(super) fn enabled_error(&self, action: &str) -> String {
        let fix = if self.fix.is_empty() {
            String::new()
        } else {
            format!("{} or ", self.fix)
        };
        format!(
            "cannot decide enabled {action}: {}; {fix}remove the read",
            self.reason
        )
    }

    pub(super) fn fairness_note(&self) -> String {
        let fix = if self.fix.is_empty() {
            String::new()
        } else {
            format!("; {}", self.fix)
        };
        format!(
            "not decided: the trace is a Counterexample by the guard of the fair action, and it can be false: {}{fix}",
            self.reason
        )
    }
}

#[derive(Clone, Debug)]
pub(super) struct EnabledGuard {
    pub(super) guard: String,
    pub(super) display: String,
    pub(super) parameters: Vec<String>,
    pub(super) indexed: bool,
    pub(super) plain: Option<Refusal>,
    pub(super) fair: Option<Refusal>,
}

pub(super) type EnabledGuards = std::sync::Arc<BTreeMap<String, EnabledGuard>>;

fn guard_is_enabled(
    form: Option<&Refusal>,
    template: &[Decl],
    action: &str,
    fair: bool,
) -> Option<Refusal> {
    form.cloned().or_else(|| {
        if fair {
            fair_shape(template)
        } else {
            plain_shape(action, template, &mut BTreeSet::new())
        }
    })
}

pub(super) fn enabled_guards(
    plan: &InstancePlan,
    owner: &Owner,
    template: &[Decl],
) -> BTreeMap<String, EnabledGuard> {
    let form = mapping_form(plan, owner, template);
    let display = |name: &str| {
        plan.template_names
            .as_ref()
            .map_or(name, |names| names.display(name))
            .to_string()
    };
    template
        .iter()
        .filter_map(|declaration| {
            let (DeclKind::Action(parameters, _) | DeclKind::Branch(parameters, _)) =
                &declaration.kind
            else {
                return None;
            };
            let symbol = plan.symbols.get(&declaration.name)?;
            let guard = EnabledGuard {
                guard: format!(
                    "{}__talia_refinement_guard_{}",
                    plan.parsed.name, declaration.name
                ),
                display: format!("{}.{}", plan.parsed.name, display(&declaration.name)),
                parameters: parameters
                    .iter()
                    .map(|parameter| parameter.name.clone())
                    .collect(),
                indexed: plan.parsed.index.is_some(),
                plain: guard_is_enabled(form.as_ref(), template, &declaration.name, false),
                fair: guard_is_enabled(form.as_ref(), template, &declaration.name, true),
            };
            Some((symbol.generated.clone(), guard))
        })
        .collect()
}

fn action_body<'a>(template: &'a [Decl], name: &str) -> Option<&'a [Stmt]> {
    template
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Action(_, body) | DeclKind::Branch(_, body) if declaration.name == name => {
                Some(body.as_slice())
            }
            _ => None,
        })
}

fn invoked_name(invocation: &Expr) -> Option<&str> {
    match &invocation.unparenthesized().kind {
        ExprKind::Name(name) => Some(name),
        ExprKind::Call(callee, _) => match &callee.kind {
            ExprKind::Name(name) => Some(name),
            _ => None,
        },
        _ => None,
    }
}

fn update_always(fragment: &Expr, template: &[Decl], depth: usize) -> bool {
    fn statements(body: &[Stmt], template: &[Decl], depth: usize) -> bool {
        for statement in body {
            match &statement.kind {
                StmtKind::Let(..) | StmtKind::Assert { .. } => {}
                StmtKind::Write(_) => return true,
                StmtKind::Next(next) => {
                    return next
                        .fragments
                        .iter()
                        .all(|fragment| update_always(fragment, template, depth));
                }
                StmtKind::Inline(body) => return statements(body, template, depth),
                StmtKind::Invoke(invocation) => return update_always(invocation, template, depth),
                StmtKind::Require(_) | StmtKind::Choose { .. } | StmtKind::Init(_) => return false,
            }
        }
        false
    }
    let Some(name) = invoked_name(fragment) else {
        return false;
    };
    depth < 64
        && template.iter().any(|declaration| {
            matches!(&declaration.kind, DeclKind::Update(_, body)
                if declaration.name == name && statements(body, template, depth + 1))
        })
}

fn plain_shape(action: &str, template: &[Decl], open: &mut BTreeSet<String>) -> Option<Refusal> {
    fn statements(
        owner: &str,
        body: &[Stmt],
        template: &[Decl],
        open: &mut BTreeSet<String>,
    ) -> Option<Refusal> {
        for statement in body {
            let refusal = match &statement.kind {
                StmtKind::Next(next) => next
                    .fragments
                    .iter()
                    .find(|fragment| !update_always(fragment, template, 0))
                    .map(|fragment| {
                        Refusal::new(
                            format!(
                                "the next of {owner} calls the update {}, which has a require or a choose, so the guard of {owner} can hold where {owner} has no step (Talia cannot prove that it has one)",
                                invoked_name(fragment).unwrap_or("?")
                            ),
                            "",
                        )
                    }),
                StmtKind::Invoke(invocation) => match invoked_name(invocation) {
                    Some(name) => plain_shape(name, template, open),
                    None => Some(unread_call(owner, invocation)),
                },
                StmtKind::Inline(body) | StmtKind::Choose { body, .. } => {
                    statements(owner, body, template, open)
                }
                _ => None,
            };
            if refusal.is_some() {
                return refusal;
            }
        }
        None
    }
    let unknown = || Refusal::new(format!("Talia cannot read the steps of {action}"), "");
    let Some(body) = action_body(template, action) else {
        return Some(unknown());
    };
    if !open.insert(action.to_string()) {
        return Some(unknown());
    }
    let refusal = statements(action, body, template, open);
    open.remove(action);
    refusal
}

fn unread_call(owner: &str, invocation: &Expr) -> Refusal {
    Refusal::new(
        format!(
            "{owner} calls {} in a form that Talia cannot read, so its guard can hold where it has no step",
            crate::structure::expression_text(invocation)
        ),
        "",
    )
}

fn fair_shape(template: &[Decl]) -> Option<Refusal> {
    fn statements(owner: &str, body: &[Stmt], template: &[Decl]) -> Option<Refusal> {
        body.iter().find_map(|statement| match &statement.kind {
            StmtKind::Invoke(invocation) => match invoked_name(invocation) {
                Some(name) if action_body(template, name).is_some() => None,
                _ => Some(unread_call(owner, invocation)),
            },
            StmtKind::Inline(body) | StmtKind::Choose { body, .. } => {
                statements(owner, body, template)
            }
            _ => None,
        })
    }
    template
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Step(body) => statements("the step", body, template),
            DeclKind::Action(_, body) | DeclKind::Branch(_, body) => {
                statements(&declaration.name, body, template)
            }
            _ => None,
        })
}
