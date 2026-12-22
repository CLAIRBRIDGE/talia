//! The forms that two audits by hand needed and the first generator could not
//! write:
//!
//! - one step formula in four writings: the primed value inline, bound by a
//!   `let`, in the domain of `any` / `all` over a one-element set, and in the
//!   condition of an `if`;
//! - a cell that gets its declarations through `use`: `mid.tal` is the cell,
//!   or `mid.tal` is `use base *`, `use base { names }` or `use base` and
//!   `base.tal` is the cell;
//! - an `assert` in an action with the invariant that says the same;
//! - a cell whose properties are `reach` only.

use crate::generated::{
    cell_forms::{Dom, Kind, Project, Shape, build},
    cell_forms2::{Inner, MapKind, mapped, nested},
    cells::{ActKind, Action, Cell, Prop, PropKind},
    rng::Rng,
};

/// A number from the parts of a cell that the minimizer keeps (it marks a
/// property or an action as removed; it does not take one out of the list).
pub fn key(cell: &Cell) -> u64 {
    let kinds: Vec<&PropKind> = cell.props.iter().map(|p| &p.kind).collect();
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for byte in format!("{kinds:?}{}", cell.actions.len()).bytes() {
        hash = (hash ^ byte as u64).wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

/// The four writings of one step formula, in the order of the job letters
/// `a`, `b`, `c`, `d`.
pub const WRITINGS: [&str; 4] = ["inline", "let", "quantifier", "if"];

const VALUES: [&str; 2] = ["n' - n", "n'"];

/// The comparisons of a scope; `X` is the bound name, or the value inline.
const LEAVES: [[&str; 6]; 2] = [
    ["X > 0", "X == 0", "X >= 1", "X < 0", "X != 0", "X == 1"],
    [
        "X > n",
        "X == 0",
        "X != n",
        "X == n + 1",
        "X <= n",
        "X >= 1",
    ],
];

/// One step formula: a comparison that reads the primed value, with or without
/// a read of the step invariant `up` by name beside it.
struct Formula {
    value: usize,
    leaf: usize,
    /// `&&` (true) or `||`, and the read is `!up` (true) or `up`.
    read: Option<(bool, bool)>,
    /// `!` around the step formula.
    negate: bool,
    /// `always { eventually { } }` (true) or `eventually { always { } }`.
    ae: bool,
    /// `all` (true) or `any` over the one-element set.
    all: bool,
}

impl Formula {
    fn new(rng: &mut Rng) -> Formula {
        Formula {
            value: rng.below(2),
            leaf: rng.below(6),
            read: rng.chance(0.5).then(|| (rng.chance(0.5), rng.chance(0.4))),
            negate: rng.chance(0.35),
            ae: rng.chance(0.5),
            all: rng.chance(0.5),
        }
    }

    /// The comparison over `x`. The limit of the binder rule (Lean
    /// `D22_scope_is_not_inline`) is a part of the scope that is a state
    /// predicate: a part with no bound name and no step read. Each part that
    /// this generator writes is this comparison, which reads the bound name
    /// (the `assert` below), or the read of `up`: so the limit does not apply.
    fn leaf(&self, x: &str) -> String {
        let leaf = LEAVES[self.value][self.leaf];
        assert!(
            leaf.contains('X'),
            "a part of the scope must read the bound name"
        );
        leaf.replace('X', x)
    }

    fn read(&self) -> Option<(bool, &'static str)> {
        self.read
            .map(|(and, not)| (and, if not { "!up" } else { "up" }))
    }

    fn scope(&self, x: &str) -> String {
        match self.read() {
            Some((true, read)) => format!("{} && {read}", self.leaf(x)),
            Some((false, read)) => format!("{} || {read}", self.leaf(x)),
            None => self.leaf(x),
        }
    }

    fn wrap(&self, text: String) -> String {
        if self.negate {
            format!("!({text})")
        } else {
            text
        }
    }

    /// The step formula in the writing `which` (an index of `WRITINGS`).
    fn step(&self, which: usize) -> String {
        let value = VALUES[self.value];
        match which {
            0 => self.wrap(self.scope(value)),
            // A `let` is the first line of its block: the `!` stands in the scope.
            1 => format!("let d = {value}\n      {}", self.wrap(self.scope("d"))),
            2 => {
                let quantifier = if self.all { "all" } else { "any" };
                self.wrap(format!(
                    "{quantifier} k in {{{value}}} {{ {} }}",
                    self.scope("k")
                ))
            }
            _ => {
                let (then, other) = match self.read() {
                    Some((true, read)) => (read, "False"),
                    Some((false, read)) => ("True", read),
                    None => ("True", "False"),
                };
                self.wrap(format!(
                    "if {} {{ {then} }} else {{ {other} }}",
                    self.leaf(value)
                ))
            }
        }
    }

    fn declaration(&self, name: &str, which: usize) -> String {
        let (outer, inner) = if self.ae {
            ("always", "eventually")
        } else {
            ("eventually", "always")
        };
        format!(
            "temporal {name} {{\n  {outer} {{\n    {inner} {{\n      {}\n    }}\n  }}\n}}",
            self.step(which)
        )
    }
}

fn action(kind: ActKind) -> Action {
    Action {
        kind,
        assert: None,
        removed: false,
    }
}

/// The cell of the binder test: `inc` and `reset`, the step invariant `up`,
/// and three step formulas, each in the four writings. A property has the name
/// `ae1c`: the operators, the number of the formula, the letter of the writing.
pub fn binder_cell(cell: &Cell) -> Cell {
    let mut rng = Rng::new(key(cell));
    let mut out = cell.clone();
    out.actions = vec![action(ActKind::Inc), action(ActKind::Reset)];
    out.id = false;
    out.k = None;
    out.has_m = false;
    out.jump = false;
    out.fair = if rng.chance(0.7) {
        vec![ActKind::Inc, ActKind::Reset]
    } else {
        Vec::new()
    };
    let bodies = [0u8, 1, 2, 3, 6, 7];
    let mut props = vec![Prop {
        name: "up".into(),
        kind: PropKind::Step(bodies[rng.below(bodies.len())]),
        removed: false,
    }];
    for group in 0..3 {
        let formula = Formula::new(&mut rng);
        for (which, letter) in ["a", "b", "c", "d"].iter().enumerate() {
            let name = format!("{}{group}{letter}", if formula.ae { "ae" } else { "ea" });
            let removed = cell.props.get(props.len()).is_some_and(|p| p.removed);
            props.push(Prop {
                kind: PropKind::Text("temporal", formula.declaration(&name, which)),
                name,
                removed,
            });
        }
    }
    out.props = props;
    out
}

/// One form of the binder cell, and the instances that never move in it.
pub struct BinderForm {
    pub project: Project,
    /// Instance paths (`b`, `c1`, `s.b`) that no step of the entry changes.
    pub stuck: Vec<String>,
    /// Indexes of the one indexed instance that no step of the entry changes.
    pub stuck_indexes: Vec<String>,
}

fn fair_lines(cell: &Cell, target: &str) -> Vec<String> {
    if cell.fair.is_empty() {
        return Vec::new();
    }
    vec![format!("fair {target}.inc"), format!("fair {target}.reset")]
}

/// The forms of the binder cell: alone, two plain instances, the indexed
/// instance, its twin by hand, `maps`, and nested. With a guard in the link
/// only one instance moves, and the forms name the ones that never move.
pub fn binder_forms(cell: &Cell, shape: &Shape) -> Vec<BinderForm> {
    let mut shape = shape.clone();
    shape.link.outside = false;
    let guard = shape.link.guard;
    let form = |project: Project| BinderForm {
        project,
        stuck: Vec::new(),
        stuck_indexes: Vec::new(),
    };
    let mut out = vec![form(build(cell, &shape.with(Kind::Alone)))];
    // Two plain instances: with a guard `a` moves and `b` never does.
    let mut plain = shape.with(Kind::Plain(2));
    if guard.is_some() {
        plain.link.guard = Some(0);
        plain.spec_lines = fair_lines(cell, "a");
    }
    let mut plain = form(build(cell, &plain));
    if guard.is_some() {
        plain.stuck = vec!["b".into()];
    }
    out.push(plain);
    // The indexed instance and its twin by hand: the index of the guard moves.
    let elems = shape.dom.elems();
    let mut indexed = shape.with(Kind::Indexed);
    let mut hand = shape.with(Kind::Hand);
    if let Some(g) = guard {
        indexed.spec_lines = fair_lines(cell, "cs[i]");
        hand.spec_lines = fair_lines(cell, &format!("c{}", elems[g].to_lowercase()));
    }
    let mut indexed = form(build(cell, &indexed));
    let mut hand = form(build(cell, &hand));
    if let Some(g) = guard {
        for (at, elem) in elems.iter().enumerate().filter(|(at, _)| *at != g) {
            indexed.stuck_indexes.push(elem.clone());
            hand.stuck.push(hand.project.paths[at].clone());
        }
    }
    out.push(indexed);
    out.push(hand);
    // `maps`: one instance over a copy of the cell; with a guard, two
    // instances by hand over `xs[0]` and `xs[1]`, and the entry steps index 0.
    out.push(form(mapped(cell, &shape, MapKind::One, true)));
    if guard.is_some() {
        let mut two = shape.clone();
        two.dom = Dom::Range(2);
        let mut project = mapped(cell, &two, MapKind::Hand, true);
        project.label = "maphand-stuck".into();
        let entry = &mut project.files[0].1;
        assert!(entry.contains("choose i in 0..1 {"), "{entry}");
        *entry = entry.replace("choose i in 0..1 {", "choose i in 0..0 {");
        let mut stuck = form(project);
        stuck.stuck = vec!["c1".into()];
        out.push(stuck);
    } else {
        out.push(form(mapped(cell, &shape, MapKind::Indexed, true)));
    }
    // Nested; with a guard and a plain top instance, a second top instance
    // `s` that the entry never steps.
    let k = key(cell);
    let inner = [Inner::Plain, Inner::Indexed, Inner::Mapped][(k % 3) as usize];
    let top_indexed = (k / 3) % 2 == 1;
    let (project, _) = nested(cell, &shape, inner, top_indexed);
    let mut nest = form(project);
    if guard.is_some() && !top_indexed && inner != Inner::Mapped {
        let entry = &mut nest.project.files[0].1;
        assert!(entry.contains("inst a = outer()\n\n"), "{entry}");
        *entry = entry.replace(
            "inst a = outer()\n\n",
            "inst a = outer()\n\ninst s = outer()\n\n",
        );
        let path = nest.project.paths[0].replacen("a.", "s.", 1);
        nest.project.paths.push(path.clone());
        nest.project.label = "nested-stuck".into();
        nest.stuck = vec![path];
    }
    out.push(nest);
    out
}

/// The three writings of `mid.tal` that load the cell from `base.tal`.
pub const USES: [&str; 3] = ["star", "names", "bare"];

/// The cell of the `use` test: no param (a param of `base.tal` is no param of
/// `mid.tal`: `mid has no parameter id`), so no `add`.
pub fn use_cell(cell: &Cell) -> Cell {
    let mut out = cell.clone();
    out.file = "mid".into();
    out.id = false;
    out.k = None;
    for a in &mut out.actions {
        if a.kind == ActKind::Add {
            a.removed = true;
        }
    }
    out
}

/// The text of the cell with each property `pub` (`use base *` gives the `pub`
/// names), and with no `step` when `step` is false.
fn use_text(cell: &Cell, step: bool) -> String {
    let mut text = cell
        .text()
        .replace("\ntemporal ", "\npub temporal ")
        .replace("\nreach ", "\npub reach ");
    if !step {
        let from = text.find("step {\n").expect("the step of the cell");
        let end = from + text[from..].find("\n}\n").expect("the end of the step") + 3;
        // The blank line after the block goes with it.
        let to = end + usize::from(text[end..].starts_with('\n'));
        text.replace_range(from..to, "");
    }
    text
}

/// The names that `use base { ... }` lists: each state, action and property.
fn use_names(cell: &Cell) -> Vec<String> {
    let mut names = vec!["n".to_string()];
    if cell.has_m {
        names.push("m".into());
    }
    names.extend(cell.live_actions().map(|a| a.name().to_string()));
    if cell.jump {
        names.push("jump".into());
    }
    names.extend(cell.live_props().map(|(_, p)| p.name.clone()));
    names
}

/// The cell as the module `mid` in one file, and the same entry with
/// `mid.tal` as one `use` line over `base.tal`. The entry is the same text in
/// each project. `step`: the cell keeps its own `step` block.
pub fn use_forms(cell: &Cell, shape: &Shape, kind: Kind, step: bool) -> (Project, Vec<Project>) {
    let text = use_text(cell, step);
    let mut one = build(cell, &shape.with(kind));
    one.label = format!("one-{}", one.label);
    let at = one
        .files
        .iter()
        .position(|(path, _)| path == "mid.tal")
        .expect("mid.tal");
    one.files[at].1 = text.clone();
    let mut split = Vec::new();
    for writing in USES {
        let line = match writing {
            "star" => "use base *\n".to_string(),
            "names" => format!("use base {{ {} }}\n", use_names(cell).join(", ")),
            _ => "use base\n".to_string(),
        };
        let mut project = one.clone();
        project.label = format!("{writing}-{}", &one.label[4..]);
        project.files[at].1 = line;
        project.files.push(("base.tal".into(), text.clone()));
        split.push(project);
    }
    (one, split)
}

/// The name of the assert of the assert test, and of its twin invariant.
pub const ASSERT: &str = "ok";
pub const ASSERT_TWIN: &str = "ok_tw";

/// The cell of the assert test: one action has `assert ok { n <= B }` after
/// its `require`, and the cell has the invariant `ok_tw` that says the same of
/// each state: "where the action can be called, `n <= B`". An assert reads the
/// state before the step (`tests/it/modules/instance_jobs/asserts.rs`), and it
/// is read when the `require` of the action holds; so with an entry that calls
/// the action from each state (a FREE entry) the assert fails on a call from a
/// reachable state iff that state breaks `ok_tw`. With a LINKED entry a call
/// that fails still starts in a reachable state that breaks `ok_tw`.
pub fn assert_cell(cell: &Cell) -> Cell {
    let mut rng = Rng::new(key(cell) ^ 0xA55E);
    let mut out = cell.clone();
    out.builtin = 0;
    for a in &mut out.actions {
        a.assert = None;
    }
    let live: Vec<usize> = (0..out.actions.len())
        .filter(|at| !out.actions[*at].removed)
        .collect();
    let at = live[rng.below(live.len())];
    let bound = rng.range(0, out.top);
    out.actions[at].assert = Some((ASSERT.into(), bound));
    let top = out.top_text();
    let body = match out.actions[at].kind {
        ActKind::Inc if out.id => format!(
            "!(n < {} && id != {}) || n <= {bound}",
            out.lim_text(),
            out.stuck
        ),
        ActKind::Inc => format!("!(n < {}) || n <= {bound}", out.lim_text()),
        ActKind::Reset => format!("!(n >= {top}) || n <= {bound}"),
        ActKind::Add => format!("all j in 1..k {{ !(n + j <= {top}) || n <= {bound} }}"),
        ActKind::Flip => format!("!(m < 1 && n >= 1) || n <= {bound}"),
    };
    // A state invariant and a reach of the seed stay beside the twin.
    out.props
        .retain(|p| matches!(p.kind, PropKind::Inv(..) | PropKind::Reach(_)));
    out.props.truncate(2);
    out.props.push(Prop {
        name: ASSERT_TWIN.into(),
        kind: PropKind::Text(
            "invariant",
            format!("pub invariant {ASSERT_TWIN} {{ {body} }}"),
        ),
        removed: false,
    });
    out
}

/// The forms of the assert test: two plain instances, the indexed instance,
/// and the cell inside an outer module (never under `maps`: an assert under
/// `maps` has its own rule). The flag: the entry is FREE.
pub fn assert_forms(cell: &Cell, shape: &Shape) -> Vec<(Project, bool)> {
    let free = shape.link.free();
    let k = key(cell);
    let inner = [Inner::Plain, Inner::Indexed][(k % 2) as usize];
    let (nest, _) = nested(cell, shape, inner, (k / 2) % 2 == 1);
    vec![
        (build(cell, &shape.with(Kind::Plain(2))), free),
        (build(cell, &shape.with(Kind::Indexed)), free),
        // `nested` writes a free entry.
        (nest, true),
    ]
}

/// The cell of the reach test: four `reach` properties `r0` to `r3`, from a
/// value that each index reaches to one that no index reaches.
pub fn reach_cell(cell: &Cell) -> Cell {
    let mut rng = Rng::new(key(cell) ^ 0x4EAC);
    let mut out = cell.clone();
    out.props = (0..4)
        .map(|at| Prop {
            name: format!("r{at}"),
            kind: PropKind::Reach(rng.range(0, out.top + 2)),
            removed: at > 0 && cell.props.get(at).is_some_and(|p| p.removed),
        })
        .collect();
    out
}
