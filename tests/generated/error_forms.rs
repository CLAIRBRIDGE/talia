//! Error forms: the third generator (tests/README.md, "Run-time error tests").
//! The model generator (generator.rs) never writes a value that fails at run
//! time, so no engine ever met an error site there. This one writes the failing
//! value of each run-time error of the native engine (the rows below; the
//! table `errors/table.txt` has one hand model per error) in a small model:
//!
//! - mode: the failing value REACHED, the same value in a branch that no state
//!   reaches (UNREACHED), or the LEGAL twin (the value that does not fail);
//! - value: a literal or a `const` (a constant expression), or an expression
//!   that reads a state;
//! - host: the value as it is, as a range bound, an exponent, a quantifier,
//!   filter, image or map comprehension domain, a function argument, an `if`
//!   condition, or a `choose` domain (also inside a union or a difference);
//! - guard: none, `if`, `&&`, `||` or `=>`, with a constant or a state condition;
//! - place: an invariant, a function body, a `require`, an update, a `choose`.
//!
//! By construction a reached form fails with the text of its row, and an
//! unreached form and a legal form hold. The oracle of each job is still the
//! native run of that job alone (error_run.rs).

use crate::generated::{
    error_rows::{ROWS, Row},
    rng::Rng,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Reached,
    Unreached,
    Legal,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    Literal,
    Const,
    State,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Host {
    Plain,
    RangeHigh,
    RangeLow,
    Exponent,
    All,
    Any,
    Filter,
    Image,
    MapComp,
    FnArg,
    IfCond,
    Choose,
    ChooseUnion,
    ChooseDiff,
}

impl Host {
    pub fn choose(self) -> bool {
        matches!(self, Host::Choose | Host::ChooseUnion | Host::ChooseDiff)
    }
}

const EXPRESSION_HOSTS: [Host; 11] = [
    Host::Plain,
    Host::RangeHigh,
    Host::RangeLow,
    Host::Exponent,
    Host::All,
    Host::Any,
    Host::Filter,
    Host::Image,
    Host::MapComp,
    Host::FnArg,
    Host::IfCond,
];
const CHOOSE_HOSTS: [Host; 3] = [Host::Choose, Host::ChooseUnion, Host::ChooseDiff];
/// The hosts where a constant bound must be a whole number (F4 of the Z3 engine).
pub const BOUND_HOSTS: [Host; 6] = [
    Host::RangeHigh,
    Host::RangeLow,
    Host::Exponent,
    Host::Filter,
    Host::Image,
    Host::MapComp,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Guard {
    None,
    IfThen,
    IfElse,
    And,
    Or,
    Implies,
    /// `require C` of the action that holds a `choose`.
    Require,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    Invariant,
    FnBody,
    Require,
    Update,
    Choose,
}

#[derive(Clone, Debug)]
pub struct Form {
    pub seed: u64,
    pub row: &'static Row,
    pub mode: Mode,
    pub value: Value,
    pub host: Host,
    pub guard: Guard,
    pub const_guard: bool,
    pub place: Place,
}

impl Form {
    pub fn label(&self) -> String {
        format!(
            "row={} mode={:?} value={:?} host={:?} guard={:?}/{} place={:?}",
            self.row.id,
            self.mode,
            self.value,
            self.host,
            self.guard,
            if self.const_guard { "const" } else { "state" },
            self.place
        )
    }
}

/// The planned rounds: seed `s` takes row `s % ROWS.len()` and, for the first
/// rounds, the fixed mode, value and guard of round `s / ROWS.len()`, so that
/// seeds `0..PLAN.len() * ROWS.len()` give each row each of these. Later seeds
/// draw every choice.
const PLAN: [(Mode, Value, Guard, bool); 8] = [
    (Mode::Reached, Value::State, Guard::None, false),
    (Mode::Reached, Value::Literal, Guard::IfThen, true),
    (Mode::Unreached, Value::Literal, Guard::Or, true),
    (Mode::Unreached, Value::Const, Guard::IfElse, false),
    (Mode::Legal, Value::Literal, Guard::None, false),
    (Mode::Unreached, Value::State, Guard::Implies, false),
    (Mode::Reached, Value::Const, Guard::And, true),
    (Mode::Unreached, Value::Literal, Guard::Implies, true),
];

pub fn planned_seeds() -> u64 {
    (PLAN.len() * ROWS.len()) as u64
}

pub fn form(seed: u64) -> Form {
    let mut rng = Rng::new(seed ^ 0x5EED_E770);
    let row = &ROWS[(seed % ROWS.len() as u64) as usize];
    let round = (seed / ROWS.len() as u64) as usize;
    let (mode, mut value, mut guard, const_guard) = match PLAN.get(round) {
        Some(planned) => *planned,
        None => (
            *rng.pick(&[Mode::Reached, Mode::Unreached, Mode::Unreached, Mode::Legal]),
            *rng.pick(&[Value::Literal, Value::Const, Value::State]),
            *rng.pick(&[
                Guard::None,
                Guard::IfThen,
                Guard::IfElse,
                Guard::And,
                Guard::Or,
                Guard::Implies,
            ]),
            rng.chance(0.5),
        ),
    };
    // Round 4 (legal) and every third later seed put the value in a choose.
    let choose =
        row.domain || (round == 4 && rng.chance(0.6)) || (round >= PLAN.len() && rng.chance(0.25));
    let host = if row.domain {
        Host::Choose
    } else if choose {
        *rng.pick(&CHOOSE_HOSTS)
    } else if round == 3 {
        *rng.pick(&BOUND_HOSTS)
    } else if rng.chance(0.3) {
        Host::Plain
    } else {
        *rng.pick(&EXPRESSION_HOSTS)
    };
    let place = if host.choose() {
        Place::Choose
    } else {
        *rng.pick(&[
            Place::Invariant,
            Place::Invariant,
            Place::FnBody,
            Place::Require,
            Place::Update,
        ])
    };
    if host.choose() {
        guard = if mode == Mode::Unreached || rng.chance(0.5) {
            Guard::Require
        } else {
            Guard::None
        };
    }
    if mode == Mode::Unreached && guard == Guard::None {
        guard = Guard::Or;
    }
    if !row.state && value == Value::State {
        value = Value::Literal;
    }
    Form {
        seed,
        row,
        mode,
        value,
        host,
        guard,
        const_guard,
        place,
    }
}

/// The value as written: `(x - x + 5)` reads the state and is always 5.
fn value_text(form: &Form, state: &str) -> String {
    let n = if form.mode == Mode::Legal {
        form.row.good
    } else {
        form.row.bad
    };
    match form.value {
        Value::Literal if n < 0 => format!("(0 - {})", -(n as i128)),
        Value::Literal => n.to_string(),
        Value::Const => "cv".into(),
        Value::State if n < 0 => format!("({state} - {state} - {})", -(n as i128)),
        Value::State => format!("({state} - {state} + {n})"),
    }
}

/// The condition of the guard: true where the host must be evaluated.
fn condition(form: &Form, state: &str, value: bool) -> String {
    match (form.const_guard, value) {
        (true, true) => "True".into(),
        (true, false) => "False".into(),
        (false, true) => format!("{state} >= 0"),
        (false, false) => format!("{state} < 0"),
    }
}

/// The value of the condition that evaluates the host (`reach`), for a guard.
fn reaches(guard: Guard) -> bool {
    !matches!(guard, Guard::IfElse | Guard::Or)
}

fn host_text(host: Host, e: &str) -> String {
    match host {
        Host::Plain => format!("{e} >= 1"),
        Host::RangeHigh => format!("1 in 0..{e}"),
        Host::RangeLow => format!("1 in {e}..2"),
        Host::Exponent => format!("2 ^ ({e}) >= 2"),
        Host::All => format!("all i in 0..{e} {{ i >= 0 }}"),
        Host::Any => format!("any i in {{{e}, 2}} {{ i >= 1 }}"),
        Host::Filter => format!("1 in {{i in 0..{e} | i > 0}}"),
        Host::Image => format!("2 in {{i + 1 for i in 0..{e}}}"),
        Host::MapComp => format!("{{i in 0..{e} |-> i}}[1] == 1"),
        Host::FnArg => format!("id({e}) >= 1"),
        Host::IfCond => format!("if {e} >= 1 {{ True }} else {{ False }}"),
        Host::Choose | Host::ChooseUnion | Host::ChooseDiff => {
            unreachable!("a choose is a statement")
        }
    }
}

/// The Boolean that the place holds: the host under its guard.
fn guarded(form: &Form, state: &str) -> String {
    let e = form.row.template.replace('V', &value_text(form, state));
    let h = host_text(form.host, &e);
    let evaluate = form.mode != Mode::Unreached;
    let reach = reaches(form.guard);
    let c = condition(form, state, if evaluate { reach } else { !reach });
    match form.guard {
        Guard::None | Guard::Require => h,
        Guard::IfThen => format!("if {c} {{ {h} }} else {{ True }}"),
        Guard::IfElse => format!("if {c} {{ True }} else {{ {h} }}"),
        Guard::And => format!("!({c} && !({h}))"),
        Guard::Or => format!("{c} || ({h})"),
        Guard::Implies => format!("{c} => ({h})"),
    }
}

fn choose_text(form: &Form) -> String {
    let e = form.row.template.replace('V', &value_text(form, "x"));
    let domain = match form.host {
        Host::Choose if form.row.domain => e,
        Host::Choose => format!("0..{e}"),
        Host::ChooseUnion => format!("(0..{e}) union (4..5)"),
        Host::ChooseDiff => format!("(0..{e} + 1) - {{0}}"),
        _ => unreachable!("not a choose host"),
    };
    let require = match form.guard {
        Guard::Require => format!(
            "  require {}\n",
            condition(form, "x", form.mode != Mode::Unreached)
        ),
        _ => String::new(),
    };
    format!("action go {{\n{require}  choose i in {domain} {{ next {{ y' = i }} }}\n}}\n")
}

/// The model text of a form.
pub fn render(form: &Form) -> String {
    let mut text = format!("# error form, seed {}: {}\n", form.seed, form.label());
    text.push_str(form.row.prelude);
    if form.host == Host::FnArg {
        text.push_str("fn id(a: Int) -> Int { a }\n");
    }
    if form.value == Value::Const {
        let n = if form.mode == Mode::Legal {
            form.row.good
        } else {
            form.row.bad
        };
        let n = if n < 0 {
            format!("0 - {}", -(n as i128))
        } else {
            n.to_string()
        };
        text.push_str(&format!("const cv = {n}\n"));
    }
    text.push_str("state x: Int\nstate y: Int\n");
    let update = form.place == Place::Update;
    if update {
        text.push_str("state b: Bool\n");
    }
    text.push_str(&format!(
        "init {{\n  x = 0\n  y = 0\n{}}}\n",
        if update { "  b = True\n" } else { "" }
    ));
    let property = match form.place {
        Place::Invariant => guarded(form, "x"),
        Place::FnBody => {
            text.push_str(&format!(
                "fn holds(w: Int) -> Bool {{ {} }}\n",
                guarded(form, "w")
            ));
            "holds(x)".into()
        }
        Place::Require => {
            text.push_str(&format!(
                "action go {{\n  require {}\n  next {{ y' = y }}\n}}\n",
                guarded(form, "x")
            ));
            "y >= 0".into()
        }
        Place::Update => {
            text.push_str(&format!(
                "action go {{\n  next {{ b' = {} }}\n}}\n",
                guarded(form, "x")
            ));
            "b".into()
        }
        Place::Choose => {
            text.push_str(&choose_text(form));
            "y >= 0".into()
        }
    };
    if form.place == Place::Invariant || form.place == Place::FnBody {
        text.push_str("step { next { x' = 1 - x } }\n");
    } else {
        text.push_str("step {\n  choose {\n    go\n    next { x' = 1 - x }\n  }\n}\n");
    }
    text.push_str(&format!("invariant p {{ {property} }}\nspec main {{}}\n"));
    text
}
