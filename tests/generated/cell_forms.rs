//! The forms of ENTRY for one cell: the
//! cell alone, plain instances, an indexed instance and its twin written by
//! hand with one plain instance per index. `cell_forms2.rs` adds `maps` and
//! nesting. A form is text only: `Project` says which job names stand for a
//! property of the cell.

use crate::generated::{cells::Cell, rng::Rng};

/// The index set `D` of `inst cs[i in D]`.
#[derive(Clone, Debug, PartialEq)]
pub enum Dom {
    /// `0..n-1`.
    Range(usize),
    /// `param d: Set(Int)`; the flag adds a scenario where `d` is empty.
    Param(usize, bool),
    /// `type Node { A B C }`.
    Enum(usize),
}

impl Dom {
    pub fn size(&self) -> usize {
        match self {
            Dom::Range(n) | Dom::Param(n, _) | Dom::Enum(n) => *n,
        }
    }
    pub fn elems(&self) -> Vec<String> {
        (0..self.size())
            .map(|i| match self {
                Dom::Enum(_) => ["A", "B", "C"][i].to_string(),
                _ => i.to_string(),
            })
            .collect()
    }
    /// The set as the entry writes it after `in`.
    pub fn text(&self) -> String {
        match self {
            Dom::Range(n) => format!("0..{}", n - 1),
            Dom::Param(..) => "d".into(),
            Dom::Enum(_) => "Node".into(),
        }
    }
    pub fn shrink(&self) -> Option<Dom> {
        let n = self.size();
        if n <= 1 {
            return None;
        }
        Some(match self {
            Dom::Range(_) => Dom::Range(n - 1),
            Dom::Param(_, e) => Dom::Param(n - 1, *e),
            Dom::Enum(_) => Dom::Enum(n - 1),
        })
    }
}

/// How the entry links the instances. All false: the FREE entry (it calls each
/// action of the step of the cell with no guard, one index per step).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Link {
    /// Only the index with this position steps (`require i == 0`).
    pub guard: Option<usize>,
    /// A second entry state `t`; each call needs `t == 0`, and `tick` ends that.
    pub own_state: bool,
    /// The entry calls `jump`, which the step of the cell never takes.
    pub outside: bool,
}

impl Link {
    pub fn free(&self) -> bool {
        *self == Link::default()
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Kind {
    Alone,
    /// `inst a = cell()`, and `inst b = cell()` when 2.
    Plain(usize),
    /// `inst cs[i in D] = cell()`.
    Indexed,
    /// One plain instance per index of D: the twin of `Indexed`.
    Hand,
}

/// Declarations of the entry with the names of the cell or of a built-in.
pub const CLASHES: [&str; 6] = [
    "fn max(a: Int, b: Int) -> Int {\n  a + b\n}\n",
    "const size = 5\n",
    "const set = 3\n",
    "const top = 9\n",
    "fn lim() -> Int {\n  0\n}\n",
    "state n: Int\n",
];

#[derive(Clone, Debug)]
pub struct Shape {
    pub kind: Kind,
    pub dom: Dom,
    pub link: Link,
    /// Indexes into `CLASHES`.
    pub clash: Vec<usize>,
    /// Properties of the entry: a name and the whole declaration.
    pub own: Vec<(String, String)>,
    /// `check` names, each a full job name; empty: no `check` line.
    pub check: Vec<String>,
    /// More lines of the `spec` (`constraint low`).
    pub spec_lines: Vec<String>,
}

impl Shape {
    pub fn new(kind: Kind, dom: Dom, link: Link) -> Shape {
        Shape {
            kind,
            dom,
            link,
            clash: Vec::new(),
            own: Vec::new(),
            check: Vec::new(),
            spec_lines: Vec::new(),
        }
    }
    pub fn with(&self, kind: Kind) -> Shape {
        Shape {
            kind,
            ..self.clone()
        }
    }
}

/// A set of files with `main.tal` as the entry.
#[derive(Clone, Debug)]
pub struct Project {
    pub label: String,
    pub files: Vec<(String, String)>,
    /// The instance paths that hold the cell (`""` alone, `a`, `cs`, `c0`).
    pub paths: Vec<String>,
    /// For a twin by hand: the index text of each path.
    pub indexes: Vec<String>,
    /// The scenario whose jobs are compared; `None`: the file has one or none.
    pub scenario: Option<String>,
    /// The scenario where D is empty.
    pub empty: Option<String>,
    pub own: Vec<String>,
    pub check: Vec<String>,
    /// Modules whose properties have a job only when `check` names them (`maps`).
    pub needs_check: bool,
}

impl Project {
    /// The job names of a property of the cell, one per path, no index mark.
    pub fn job_names(&self, prop: &str) -> Vec<String> {
        self.paths
            .iter()
            .map(|path| {
                if path.is_empty() {
                    prop.to_string()
                } else {
                    format!("{path}.{prop}")
                }
            })
            .collect()
    }
}

/// One line of a `step` block: binders, guards and a call.
pub struct Line {
    pub binders: Vec<String>,
    pub requires: Vec<String>,
    pub call: String,
}

impl Line {
    pub fn text(&self) -> String {
        if self.binders.is_empty() && self.requires.is_empty() {
            return format!("    {}\n", self.call);
        }
        let binders = if self.binders.is_empty() {
            "g in 0..0".to_string()
        } else {
            self.binders.join(", ")
        };
        let mut out = format!("    choose {binders} {{\n");
        for require in &self.requires {
            out.push_str(&format!("      require {require}\n"));
        }
        out.push_str(&format!("      {}\n    }}\n", self.call));
        out
    }
}

/// The step lines for one instance `target` (`a`, `cs[i]`): each call of the
/// step of the cell, and `jump` for an entry that calls outside it.
pub fn lines_for(cell: &Cell, link: &Link, target: &str, binders: &[String]) -> Vec<Line> {
    let mut parts = cell.call_parts();
    if link.outside && cell.jump {
        parts.push((None, "jump".to_string()));
    }
    parts
        .into_iter()
        .map(|(binder, call)| {
            let mut all = binders.to_vec();
            all.extend(binder);
            let mut requires = Vec::new();
            if link.own_state {
                requires.push("t == 0".to_string());
            }
            Line {
                binders: all,
                requires,
                call: format!("{target}.{call}"),
            }
        })
        .collect()
}

/// The head of an entry: `use`, the index type or param, the clash
/// declarations, the entry states and `tick`.
pub fn entry_head(module: &str, shape: &Shape, indexed: bool) -> String {
    let mut out = format!("use {module}\n\n");
    if indexed {
        match &shape.dom {
            Dom::Enum(n) => {
                out.push_str("type Node {\n");
                for name in &["A", "B", "C"][..*n] {
                    out.push_str(&format!("  {name}\n"));
                }
                out.push_str("}\n\n");
            }
            Dom::Param(..) => out.push_str("param d: Set(Int)\n\n"),
            Dom::Range(_) => {}
        }
    }
    let mut states = Vec::new();
    for at in &shape.clash {
        out.push_str(CLASHES[*at]);
        out.push('\n');
        if *at == 5 {
            states.push("n");
        }
    }
    if shape.link.own_state {
        out.push_str("state t: Int\n\n");
        states.push("t");
    }
    match states.len() {
        0 => {}
        1 => out.push_str(&format!("init {{ {} = 0 }}\n\n", states[0])),
        _ => {
            out.push_str("init {\n");
            for state in states {
                out.push_str(&format!("  {state} = 0\n"));
            }
            out.push_str("}\n\n");
        }
    }
    if shape.link.own_state {
        out.push_str("action tick {\n  require t < 1\n  next { t' = t + 1 }\n}\n\n");
    }
    out
}

/// The `step`, the entry properties, the `spec` and the scenarios.
pub fn entry_tail(shape: &Shape, lines: &[Line], fair: &[String], indexed: bool) -> String {
    let mut out = String::from("step {\n  choose {\n");
    for line in lines {
        out.push_str(&line.text());
    }
    if shape.link.own_state {
        out.push_str("    tick\n");
    }
    out.push_str("    next {}\n  }\n}\n\n");
    for (_, text) in &shape.own {
        out.push_str(text);
        out.push_str("\n\n");
    }
    out.push_str("spec main {\n");
    if shape.link.guard.is_none() {
        for line in fair {
            out.push_str(line);
        }
    }
    for line in &shape.spec_lines {
        out.push_str(&format!("  {line}\n"));
    }
    if !shape.check.is_empty() {
        out.push_str(&format!("  check {}\n", shape.check.join(", ")));
    }
    out.push_str("}\n");
    if let (true, Dom::Param(n, empty)) = (indexed, &shape.dom) {
        if *empty {
            out.push_str("\nscenario none { d = {} }\n");
        }
        let elems: Vec<String> = (0..*n).map(|i| i.to_string()).collect();
        out.push_str(&format!(
            "\nscenario full {{ d = {{{}}} }}\n",
            elems.join(", ")
        ));
    }
    out
}

/// An entry with one plain instance per `(name, index text)`.
pub fn plain_project(
    cell: &Cell,
    shape: &Shape,
    instances: &[(String, String)],
    label: &str,
) -> Project {
    let module = cell.file.clone();
    let mut project = Project {
        label: label.to_string(),
        files: Vec::new(),
        paths: Vec::new(),
        indexes: Vec::new(),
        scenario: None,
        empty: None,
        own: shape.own.iter().map(|(name, _)| name.clone()).collect(),
        check: shape.check.clone(),
        needs_check: false,
    };
    let mut out = entry_head(&module, shape, false);
    let mut lines = Vec::new();
    let mut fair = Vec::new();
    for (at, (name, index)) in instances.iter().enumerate() {
        out.push_str(&format!("inst {name} = {module}({})\n\n", cell.args(index)));
        if shape.link.guard.is_none_or(|g| g == at) {
            lines.extend(lines_for(cell, &shape.link, name, &[]));
            fair.extend(cell.fair_lines(&format!("{name}.")));
        }
        project.paths.push(name.clone());
        project.indexes.push(index.clone());
    }
    out.push_str(&entry_tail(shape, &lines, &fair, false));
    project.files = vec![
        ("main.tal".into(), out),
        (format!("{module}.tal"), cell.text()),
    ];
    project
}

/// The files of one form of the cell.
pub fn build(cell: &Cell, shape: &Shape) -> Project {
    let module = cell.file.clone();
    let module_file = (format!("{module}.tal"), cell.text());
    let own: Vec<String> = shape.own.iter().map(|(name, _)| name.clone()).collect();
    let mut project = Project {
        label: String::new(),
        files: Vec::new(),
        paths: Vec::new(),
        indexes: Vec::new(),
        scenario: None,
        empty: None,
        own,
        check: shape.check.clone(),
        needs_check: false,
    };
    match &shape.kind {
        Kind::Alone => {
            project.label = "alone".into();
            project.files = vec![("main.tal".into(), cell.alone())];
            project.paths = vec![String::new()];
            if cell.id || cell.k.is_some() {
                project.scenario = Some("one".into());
            }
        }
        Kind::Plain(_) | Kind::Hand => {
            let instances: Vec<(String, String)> = match &shape.kind {
                Kind::Plain(count) => [("a", "0"), ("b", "1")][..*count]
                    .iter()
                    .map(|(name, index)| (name.to_string(), index.to_string()))
                    .collect(),
                _ => shape
                    .dom
                    .elems()
                    .into_iter()
                    .map(|index| (format!("c{}", index.to_lowercase()), index))
                    .collect(),
            };
            let label = match &shape.kind {
                Kind::Plain(count) => format!("plain{count}"),
                _ => "hand".into(),
            };
            return plain_project(cell, shape, &instances, &label);
        }
        Kind::Indexed => {
            project.label = "indexed".into();
            let dom = shape.dom.text();
            let mut out = entry_head(&module, shape, true);
            out.push_str(&format!(
                "inst cs[i in {dom}] = {module}({})\n\n",
                cell.args("i")
            ));
            let mut lines = lines_for(cell, &shape.link, "cs[i]", &[format!("i in {dom}")]);
            if let Some(g) = shape.link.guard {
                let elem = shape.dom.elems()[g].clone();
                for line in &mut lines {
                    line.requires.insert(0, format!("i == {elem}"));
                }
            }
            let fair = cell.fair_lines("cs[i].");
            out.push_str(&entry_tail(shape, &lines, &fair, true));
            project.files = vec![("main.tal".into(), out), module_file];
            project.paths = vec!["cs".into()];
            if let Dom::Param(_, empty) = &shape.dom {
                project.scenario = Some("full".into());
                if *empty {
                    project.empty = Some("none".into());
                }
            }
        }
    }
    project
}

/// The index set, the link and the name clashes of a seed. `linked` asks for a
/// LINKED entry; a cell with `id` gets a set of numbers.
pub fn plan(seed: u64, cell: &Cell, linked: bool) -> Shape {
    let mut rng = Rng::new(seed ^ 0xF0_4D00);
    let size = rng.range(1, 3) as usize;
    let dom = match rng.below(if cell.id { 2 } else { 3 }) {
        0 => Dom::Range(size),
        1 => Dom::Param(size, rng.chance(0.5)),
        _ => Dom::Enum(size),
    };
    let mut link = Link::default();
    if linked {
        match rng.below(3) {
            0 => link.guard = Some(0),
            1 => link.own_state = true,
            _ => {
                link.guard = Some(rng.below(size));
                link.own_state = true;
            }
        }
        link.outside = cell.jump && rng.chance(0.4);
    }
    let mut shape = Shape::new(Kind::Indexed, dom, link);
    if rng.chance(0.5) {
        for at in 0..CLASHES.len() {
            if rng.chance(0.4) {
                shape.clash.push(at);
            }
        }
    }
    shape
}

/// The cell with a file name that equals one of its declared names.
pub fn clash_file(seed: u64, cell: &Cell) -> Cell {
    let mut rng = Rng::new(seed ^ 0xF11E);
    let mut names = vec!["n".to_string(), "inc".to_string()];
    if cell.use_const {
        names.push("top".into());
    }
    if cell.use_fn {
        names.push("lim".into());
    }
    names.extend(cell.live_props().map(|(_, p)| p.name.clone()));
    let mut out = cell.clone();
    out.file = rng.pick(&names).clone();
    out
}
