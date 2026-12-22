//! A small CELL module for the instance tests: a counter `n`
//! (and an optional state `m`) with 1 to 4 actions and properties of each kind. No verdict is
//! written here: an oracle reads the verdict of the cell alone, or compares two forms.

use crate::generated::rng::Rng;

#[derive(Clone, Debug, PartialEq)]
pub enum ActKind {
    /// `n' = n + 1` under `n < top`.
    Inc,
    /// `n' = 0` under `n >= top`.
    Reset,
    /// `n' = n + j` for a parameter `j in 1..k`.
    Add,
    /// `m' = m + 1` once, after `n >= 1`.
    Flip,
}

#[derive(Clone, Debug)]
pub struct Action {
    pub kind: ActKind,
    /// `assert NAME { n <= bound }` before the `next`.
    pub assert: Option<(String, i64)>,
    pub removed: bool,
}

impl Action {
    pub fn name(&self) -> &'static str {
        match self.kind {
            ActKind::Inc => "inc",
            ActKind::Reset => "reset",
            ActKind::Add => "add",
            ActKind::Flip => "flip",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum PropKind {
    /// `n <= t`, written with the literal, the const, the fn or the derived value.
    Inv(i64, u8),
    /// A step invariant; the number picks the body (`step_body`).
    Step(u8),
    Reach(i64),
    Always(i64),
    Eventually(i64),
    LeadsTo(i64, i64),
    EventuallyAlways(i64),
    /// Always true: `all id in set.empty() { ... }`, `eventually { True }`, `P || !P`.
    AlwaysTrue(u8),
    /// A class (what `class` gives: `invariant`, `step`, `reach`, `temporal`) and the declaration.
    Text(&'static str, String),
}

#[derive(Clone, Debug)]
pub struct Prop {
    pub name: String,
    pub kind: PropKind,
    pub removed: bool,
}

impl Prop {
    pub fn class(&self) -> &'static str {
        match self.kind {
            PropKind::Inv(..) => "invariant",
            PropKind::Step(_) => "step",
            PropKind::Reach(_) => "reach",
            PropKind::Text(class, _) => class,
            _ => "temporal",
        }
    }
    pub fn always_true(&self) -> bool {
        matches!(self.kind, PropKind::AlwaysTrue(_))
    }
}

#[derive(Clone, Debug)]
pub struct Cell {
    /// The file is `<file>.tal`; with a name clash it equals a declared name.
    pub file: String,
    pub top: i64,
    pub has_m: bool,
    /// `param k: Int`, the same value at each instance (`add` reads it).
    pub k: Option<i64>,
    /// `param id: Int`, bound to the index: `bad` adds 2, `stuck` never steps.
    pub id: bool,
    pub bad: i64,
    pub stuck: i64,
    pub use_const: bool,
    pub use_fn: bool,
    pub use_derived: bool,
    /// A bare built-in call in the guard of `inc`: 0 none, 1 `max`, 2 `size`, 3 `set.size`.
    pub builtin: u8,
    /// `jump`: an action that the `step` of the cell never takes.
    pub jump: bool,
    /// `const d = 7`: the name of the index set of the entry (`param d`).
    pub const_d: bool,
    pub fair: Vec<ActKind>,
    pub actions: Vec<Action>,
    pub props: Vec<Prop>,
}

impl Cell {
    pub fn live_actions(&self) -> impl Iterator<Item = &Action> {
        self.actions.iter().filter(|a| !a.removed)
    }
    pub fn live_props(&self) -> impl Iterator<Item = (usize, &Prop)> {
        self.props.iter().enumerate().filter(|(_, p)| !p.removed)
    }
    pub fn asserts(&self) -> Vec<String> {
        self.live_actions()
            .filter_map(|a| a.assert.as_ref().map(|(name, _)| name.clone()))
            .collect()
    }
    pub fn top_text(&self) -> String {
        if self.use_const {
            "top".into()
        } else {
            self.top.to_string()
        }
    }
    pub fn lim_text(&self) -> String {
        if self.use_fn {
            "lim()".into()
        } else {
            self.top_text()
        }
    }

    fn step_body(&self, which: u8) -> String {
        match which {
            0 => "n' > n".into(),
            1 => "n' >= n".into(),
            2 => "n' == n + 1".into(),
            3 => "n' <= n + 1".into(),
            4 => "let q = n' - n\n  q > 0".into(),
            // No value on a step that leaves `n`: the frame must hide the `let`.
            5 => "let q = 6 // (n' - n)\n  q > 0".into(),
            6 => "n' != n".into(),
            _ => "n' > n || n' == 0".into(),
        }
    }

    fn prop_text(&self, p: &Prop) -> String {
        let name = &p.name;
        match &p.kind {
            PropKind::Inv(t, form) => {
                let body = match *form {
                    1 if self.use_derived => format!("dbl <= {}", t * 2),
                    2 if self.use_fn => format!("n <= lim() - {}", self.top - t),
                    3 if self.use_const => format!("n <= top - {}", self.top - t),
                    4 if self.has_m => format!("n <= {t} && m <= n"),
                    _ => format!("n <= {t}"),
                };
                format!("pub invariant {name} {{ {body} }}")
            }
            PropKind::Step(which) => {
                let body = self.step_body(*which);
                if body.contains('\n') {
                    format!("pub invariant {name} {{\n  {body}\n}}")
                } else {
                    format!("pub invariant {name} {{ {body} }}")
                }
            }
            PropKind::Reach(t) => format!("reach {name} {{ n == {t} }}"),
            PropKind::Always(t) => format!("temporal {name} {{ always {{ n <= {t} }} }}"),
            PropKind::Eventually(t) => {
                format!("temporal {name} {{ eventually {{ n >= {t} }} }}")
            }
            PropKind::LeadsTo(a, b) => {
                format!("temporal {name} {{ always {{ n == {a} => eventually {{ n == {b} }} }} }}")
            }
            PropKind::EventuallyAlways(t) => {
                format!("temporal {name} {{ eventually {{ always {{ n >= {t} }} }} }}")
            }
            PropKind::AlwaysTrue(0) => {
                format!("temporal {name} {{ all v in set.empty() {{ eventually {{ n > 9 }} }} }}")
            }
            PropKind::AlwaysTrue(1) => format!("temporal {name} {{ eventually {{ True }} }}"),
            PropKind::AlwaysTrue(_) => {
                format!("temporal {name} {{ always {{ n <= 1 || !(n <= 1) }} }}")
            }
            PropKind::Text(_, text) => text.clone(),
        }
    }

    /// One action, written over the names of `names`: the cell's own, or the
    /// states of an entry that copies the action for a `maps` instance.
    pub fn action_text(&self, a: &Action, names: &Names) -> String {
        let (n, m) = (&names.n, &names.m);
        let (head, guard, next) = match a.kind {
            ActKind::Inc => {
                let mut guard = match names.builtin {
                    1 => format!("max({n}, 1) <= {} - 1", names.lim),
                    2 => format!("{n} < {} && size({{1, 2}}) == 2", names.lim),
                    3 => format!("{n} < {} && set.size({{1, 2}}) == 2", names.lim),
                    _ => format!("{n} < {}", names.lim),
                };
                if let Some(id) = &names.id {
                    guard.push_str(&format!(" && {id} != {}", self.stuck));
                }
                let one = if names.bump {
                    format!("bump({n})")
                } else {
                    format!("{n} + 1")
                };
                let value = match &names.id {
                    Some(id) => format!("if {id} == {} {{ {n} + 2 }} else {{ {one} }}", self.bad),
                    None => one,
                };
                ("inc", guard, format!("{} = {value}", names.n_next))
            }
            ActKind::Reset => (
                "reset",
                format!("{n} >= {}", names.top),
                format!("{} = 0", names.n_next),
            ),
            ActKind::Add => (
                "add",
                format!("j in 1..{} && {n} + j <= {}", names.k, names.top),
                format!("{} = {n} + j", names.n_next),
            ),
            ActKind::Flip => (
                "flip",
                format!("{m} < 1 && {n} >= 1"),
                format!("{} = {m} + 1", names.m_next),
            ),
        };
        let mut params = Vec::new();
        let mut guard = guard;
        if let Some((param, set)) = &names.index {
            params.push(format!("{param}: Int"));
            guard = format!("{param} in {set} && {guard}");
        }
        if a.kind == ActKind::Add {
            params.push("j: Int".to_string());
        }
        let params = if params.is_empty() {
            String::new()
        } else {
            format!("({})", params.join(", "))
        };
        let public = if names.own { "pub " } else { "" };
        let mut out = format!("{public}action {head}{params} {{\n  require {guard}\n");
        if let (true, Some((name, bound))) = (names.own, &a.assert) {
            out.push_str(&format!("  assert {name} {{ {n} <= {bound} }}\n"));
        }
        out.push_str(&format!("  next {{ {next} }}\n}}\n\n"));
        out
    }

    /// The text of `<file>.tal`: no spec and no scenario.
    pub fn text(&self) -> String {
        let mut out = String::new();
        if self.id {
            out.push_str("param id: Int\n\n");
        }
        if self.k.is_some() {
            out.push_str("param k: Int\n\n");
        }
        if self.use_const {
            out.push_str(&format!("const top = {}\n\n", self.top));
        }
        if self.const_d {
            out.push_str("const d = 7\n\n");
        }
        if self.use_fn {
            out.push_str(&format!(
                "fn lim() -> Int {{\n  {}\n}}\n\n",
                self.top_text()
            ));
            out.push_str("fn bump(x: Int) -> Int {\n  x + 1\n}\n\n");
        }
        out.push_str("pub state n: Int\n\n");
        if self.has_m {
            out.push_str("pub state m: Int\n\n");
        }
        if self.use_derived {
            out.push_str("derived dbl = n * 2\n\n");
        }
        if self.has_m {
            out.push_str("init {\n  n = 0\n  m = 0\n}\n\n");
        } else {
            out.push_str("init { n = 0 }\n\n");
        }
        let names = Names::own(self);
        for a in self.live_actions() {
            out.push_str(&self.action_text(a, &names));
        }
        if self.jump {
            out.push_str(&format!(
                "pub action jump {{\n  require n == 0\n  next {{ n' = {} + 2 }}\n}}\n\n",
                self.top_text()
            ));
        }
        out.push_str("step {\n  choose {\n");
        for (binder, call) in self.call_parts() {
            match binder {
                Some(binder) => out.push_str(&format!("    choose {binder} {{ {call} }}\n")),
                None => out.push_str(&format!("    {call}\n")),
            }
        }
        out.push_str("    next {}\n  }\n}\n");
        for (_, p) in self.live_props() {
            out.push('\n');
            out.push_str(&self.prop_text(p));
            out.push('\n');
        }
        out
    }

    /// The calls of the `step` of the cell: a binder (`j in 1..2`) or none, and
    /// the call (`add(j)`, `inc`).
    pub fn call_parts(&self) -> Vec<(Option<String>, String)> {
        self.live_actions()
            .map(|a| match a.kind {
                ActKind::Add => (
                    Some(format!("j in 1..{}", self.k.unwrap_or(1))),
                    "add(j)".to_string(),
                ),
                _ => (None, a.name().to_string()),
            })
            .collect()
    }

    /// The arguments of `inst x = cell(...)` for the index text `index`.
    pub fn args(&self, index: &str) -> String {
        let mut args = Vec::new();
        if self.id {
            args.push(format!("id = {index}"));
        }
        if let Some(k) = self.k {
            args.push(format!("k = {k}"));
        }
        args.join(", ")
    }

    /// `fair` lines for the actions of one instance.
    pub fn fair_lines(&self, prefix: &str) -> Vec<String> {
        self.live_actions()
            .filter(|a| self.fair.contains(&a.kind))
            .map(|a| format!("  fair {prefix}{}\n", a.name()))
            .collect()
    }

    /// The cell as an entry file: its text, a spec and the scenarios that bind
    /// its params (`id` to 0: only a uniform cell is read alone).
    pub fn alone(&self) -> String {
        let mut out = self.text();
        out.push_str("\nspec main {\n");
        for line in self.fair_lines("") {
            out.push_str(&line);
        }
        out.push_str("}\n");
        if self.id || self.k.is_some() {
            out.push_str("\nscenario one {\n");
            if self.id {
                out.push_str("  id = 0\n");
            }
            if let Some(k) = self.k {
                out.push_str(&format!("  k = {k}\n"));
            }
            out.push_str("}\n");
        }
        out
    }
}

/// The names that an action is written over.
pub struct Names {
    pub n: String,
    pub n_next: String,
    pub m: String,
    pub m_next: String,
    pub top: String,
    pub lim: String,
    pub k: String,
    pub bump: bool,
    pub builtin: u8,
    /// The text of `id`, when the cell has the param.
    pub id: Option<String>,
    /// An index parameter and its set, for an entry action over `xs[i]`.
    pub index: Option<(String, String)>,
    /// The cell's own text: `pub`, and the asserts.
    pub own: bool,
}

impl Names {
    pub fn own(cell: &Cell) -> Names {
        Names {
            n: "n".into(),
            n_next: "n'".into(),
            m: "m".into(),
            m_next: "m'".into(),
            top: cell.top_text(),
            lim: cell.lim_text(),
            k: "k".into(),
            bump: cell.use_fn,
            builtin: cell.builtin,
            id: cell.id.then(|| "id".to_string()),
            index: None,
            own: true,
        }
    }
}

/// The cell of a seed.
pub fn generate(seed: u64) -> Cell {
    let mut rng = Rng::new(seed ^ 0xCE11_0000);
    let top = rng.range(2, 3);
    let has_m = rng.chance(0.3);
    let mut kinds = vec![ActKind::Inc];
    if rng.chance(0.4) {
        kinds.push(ActKind::Reset);
    }
    let k = if rng.chance(0.35) {
        kinds.push(ActKind::Add);
        Some(rng.range(1, 2))
    } else {
        None
    };
    if has_m {
        kinds.push(ActKind::Flip);
    }
    let mut actions: Vec<Action> = kinds
        .into_iter()
        .map(|kind| Action {
            kind,
            assert: None,
            removed: false,
        })
        .collect();
    if rng.chance(0.12) {
        let at = rng.below(actions.len());
        let bound = rng.range(0, top);
        actions[at].assert = Some((format!("a{at}_ok"), bound));
    }
    let id = rng.chance(0.3);
    let mut fair = Vec::new();
    for a in &actions {
        if rng.chance(0.6) {
            fair.push(a.kind.clone());
        }
    }
    let mut cell = Cell {
        file: "cell".into(),
        top,
        has_m,
        k,
        id,
        bad: if rng.chance(0.5) { 1 } else { 9 },
        stuck: if rng.chance(0.25) { 1 } else { 9 },
        use_const: rng.chance(0.5),
        use_fn: rng.chance(0.4),
        use_derived: rng.chance(0.4),
        builtin: if rng.chance(0.45) {
            rng.range(1, 3) as u8
        } else {
            0
        },
        jump: rng.chance(0.3),
        const_d: rng.chance(0.2),
        fair,
        actions,
        props: Vec::new(),
    };
    let count = rng.range(3, 7);
    for at in 0..count {
        let kind = match rng.weighted(&[3, 4, 2, 2, 2, 1, 1, 2]) {
            0 => PropKind::Inv(rng.range(0, top + 1), rng.range(0, 4) as u8),
            1 => PropKind::Step(rng.range(0, 7) as u8),
            2 => PropKind::Reach(rng.range(0, top + 2)),
            3 => PropKind::Always(rng.range(0, top + 1)),
            4 => PropKind::Eventually(rng.range(1, top + 1)),
            5 => PropKind::LeadsTo(rng.range(0, top), rng.range(0, top)),
            6 => PropKind::EventuallyAlways(rng.range(0, top)),
            _ => PropKind::AlwaysTrue(rng.range(0, 2) as u8),
        };
        cell.props.push(Prop {
            name: format!("p{at}"),
            kind,
            removed: false,
        });
    }
    // One of each safety kind at least: the frame and the index oracles need them.
    for (class, name) in [("invariant", "pi"), ("step", "ps")] {
        if !cell.props.iter().any(|p| p.class() == class) {
            let kind = match class {
                "invariant" => PropKind::Inv(rng.range(0, top), 0),
                _ => PropKind::Step(rng.range(0, 3) as u8),
            };
            cell.props.push(Prop {
                name: name.into(),
                kind,
                removed: false,
            });
        }
    }
    cell
}
