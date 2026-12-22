use super::*;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DiagnosisAction {
    pub name: String,
    pub arguments: Vec<Argument>,
    pub env: bool,
    pub enabled_pattern: String,
    pub suggested_fairness: String,
    pub from_step: Option<usize>,
    #[serde(skip)]
    pub call: String,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub clause: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub step_calls: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub own_guard: Option<bool>,
}

impl DiagnosisAction {
    pub(super) fn invocation(&self) -> String {
        if !self.call.is_empty() {
            return self.call.clone();
        }
        Action {
            name: self.name.clone(),
            arguments: self.arguments.clone(),
            source: None,
        }
        .human()
    }
}

pub const NO_CHANGE_PATTERN: &str = "no_change";

pub const STEP_CANNOT_TAKE_PATTERN: &str = "step_cannot_take";

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Diagnosis {
    pub kind: String,
    pub actions: Vec<DiagnosisAction>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub loop_actions: Vec<String>,
}

impl Diagnosis {
    pub(super) fn human(&self) -> Vec<String> {
        if let Some(spec) = self.kind.strip_prefix("no_fairness_stuttering:") {
            return vec![format!(
                "spec {spec} has no fairness; add `spec {spec} {{ fair X }}`"
            )];
        }
        if let Some(view) = self.kind.strip_prefix("view_step:") {
            return vec![format!(
                "under view {view}, a step `kept by view {view}` goes from the state that the model reaches to the state that the search kept for the same view value: the run leaves the model there, or the loop closes on the view value and not on a state"
            )];
        }
        if let Some(view) = self.kind.strip_prefix("view_loop:") {
            return vec![format!(
                "under view {view}, TLC closes the loop on the view value, not on a state: the printed states do not show which actions the loop takes or which are enabled in it"
            )];
        }
        if self.kind == "deadlock_like_end" {
            return vec![
                "the run stops because no action is enabled; this is a deadlock-like end, not a fairness gap"
                    .into(),
            ];
        }
        let taken = (!self.loop_actions.is_empty())
            .then(|| format!("the repeating loop takes {}", self.loop_actions.join(", ")));
        if self.actions.is_empty() {
            return taken
                .into_iter()
                .chain(["no ignored enabled action was identified in the repeating run".into()])
                .collect();
        }
        let mut lines = taken
            .into_iter()
            .chain(self.actions
            .iter()
            .map(|action| {
                let environment = if action.env {
                    " (environment action)"
                } else {
                    ""
                };
                if action.enabled_pattern == NO_CHANGE_PATTERN {
                    format!(
                        "{} is enabled from step {}, but its step changes no state there; fairness does not count such a step, so no fairness on {} rules this run out",
                        action.invocation(),
                        action.from_step.unwrap_or(0),
                        action.name
                    )
                } else if action.enabled_pattern == STEP_CANNOT_TAKE_PATTERN {
                    let call = action.invocation();
                    let enabled = if action.own_guard == Some(false) {
                        "is enabled"
                    } else {
                        "is enabled by its own guard"
                    };
                    let reason = if action.step_calls == Some(false) {
                        format!("the step never calls {call}")
                    } else {
                        format!("a guard on the way to {call} is false")
                    };
                    format!(
                        "{call} {enabled} {} step {}, but the step cannot take {call} there ({reason}); {} counts only steps that the step can take, so it does not rule this run out",
                        if self.loop_actions.is_empty() { "from" } else { "at" },
                        action.from_step.unwrap_or(0),
                        action.clause
                    )
                } else if action.enabled_pattern == "continuous" {
                    format!(
                        "{}{} stays enabled from step {} and never happens; {} would rule this run out",
                        action.invocation(),
                        environment,
                        action.from_step.unwrap_or(0),
                        action.suggested_fairness
                    )
                } else {
                    format!(
                        "{}{} is enabled infinitely often but not continuously and never happens; only {} would rule this run out",
                        action.invocation(),
                        environment,
                        action.suggested_fairness
                    )
                }
            }))
            .collect::<Vec<_>>();
        let mut seen = BTreeSet::new();
        lines.retain(|line| seen.insert(line.clone()));
        if self.actions.iter().any(|action| action.env) {
            lines.push(
                "making an environment action fair is an assumption about the environment".into(),
            );
        }
        lines
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FairnessDependency {
    pub text: String,
    pub source: Span,
    #[serde(skip)]
    pub meaning: String,
}

impl FairnessDependency {
    pub fn human(&self) -> String {
        if self.meaning.is_empty() {
            format!("holds only because of {}", self.text)
        } else {
            format!("holds only because of {} ({})", self.text, self.meaning)
        }
    }

    pub(super) fn human_painted(&self, paint: super::Paint) -> String {
        let line = format!(
            "{} {}",
            paint.pass("holds only because of"),
            paint.bold(&self.text)
        );
        if self.meaning.is_empty() {
            line
        } else {
            format!("{line} {}", paint.dim(&format!("({})", self.meaning)))
        }
    }
}

pub const TAUTOLOGY_REASON: &str = "tautology";
pub const STOPPED_NOT_CHECKED_REASON: &str = "stopped states not checked";
pub const STOPPED_NOT_CHECKED_LINE: &str = "stopped states were not checked: this formula is not a top-level `always` of a state predicate, so it stays inside the constraint";
pub const SEARCH_STOPPED_REASON: &str = "search stopped";
pub const DEADLOCK_NO_FAILURE: &str = "no failure found";
pub const DEADLOCK_NO_WITNESS: &str = "no witness found";
pub const DEADLOCK_NOT_CHECKED: &str = "not checked";
pub const DEADLOCK_NOT_CHECKED_HOLDS: &str = "not checked; holds with allow Deadlock";
pub const DEADLOCK_NOT_CHECKED_FAILS: &str =
    "not checked; has a counterexample with allow Deadlock";
pub const DEADLOCK_REACHABLE: &str = "deadlock reachable";

pub const TAUTOLOGY_LINE: &str = "always true: holds whatever the model does, so it checks nothing";

pub(crate) fn fairness_meaning(model: &Checked, target: &Expr) -> String {
    if matches!(target.kind, ExprKind::Call(..)) {
        return "fair to this one instance only".into();
    }
    let Some(name) = crate::check::call_name(target) else {
        return String::new();
    };
    let parameters = model
        .authored_declarations
        .iter()
        .chain(&model.declarations)
        .find(|declaration| declaration.name == name)
        .map(|declaration| match &declaration.kind {
            DeclKind::Action(parameters, _) => (
                "action",
                parameters
                    .iter()
                    .map(|parameter| parameter.name.clone())
                    .collect::<Vec<_>>(),
            ),
            DeclKind::Branch(parameters, _) => (
                "branch",
                parameters
                    .iter()
                    .map(|parameter| parameter.name.clone())
                    .collect::<Vec<_>>(),
            ),
            _ => ("action", Vec::new()),
        });
    let (kind, parameters) = parameters.unwrap_or(("action", Vec::new()));
    match parameters.as_slice() {
        [] => format!("fair to the {kind} as a whole"),
        [one] => format!("fair to each {one} separately"),
        many => format!("fair to each ({}) separately", many.join(", ")),
    }
}

pub const DEPENDENCY_CHECK_STATE_LIMIT: u64 = 200_000;

pub(crate) fn dependency_skipped_note(states: u64) -> String {
    format!(
        "fairness dependency check skipped: {states} states exceed the limit of {DEPENDENCY_CHECK_STATE_LIMIT}"
    )
}
