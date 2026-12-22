//! More forms of entry: an instance with `maps` over entry states that copy
//! the cell, the indexed `maps` form with its twin by hand, and a cell inside
//! an outer module that is itself an instance (two levels) with its flat
//! twin.

use crate::generated::{
    cell_forms::{CLASHES, Dom, Kind, Link, Project, Shape, build, lines_for, plain_project},
    cells::{Cell, Names},
};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum MapKind {
    /// `inst c = cell() maps { n = x }`.
    One,
    /// `inst cs[i in D] = cell() maps { n = xs[i] }`.
    Indexed,
    /// One instance with `maps` per index: the twin of `Indexed`.
    Hand,
}

/// The set of a `maps` form: numbers only (an entry action takes `i: Int`).
fn number_dom(dom: &Dom, hand: bool) -> Dom {
    match dom {
        Dom::Enum(n) => Dom::Range(*n),
        Dom::Param(n, _) if hand => Dom::Param(*n, false),
        other => other.clone(),
    }
}

/// The clash declarations that are no state.
fn clash_text(shape: &Shape) -> String {
    shape
        .clash
        .iter()
        .filter(|at| **at != 5)
        .map(|at| format!("{}\n", CLASHES[*at]))
        .collect()
}

/// The states, the `init` and the actions of an entry (or an outer module)
/// that copies the cell: `x`, `y`, or `xs[D]`, `ys[D]` with an index.
fn copy_text(cell: &Cell, index: Option<&str>, id: Option<String>, public: bool) -> String {
    let public = if public { "pub " } else { "" };
    let mut out = String::new();
    let (n, n_next, m, m_next) = match index {
        Some(dom) => {
            out.push_str(&format!("{public}state xs[{dom}]: Int\n\n"));
            if cell.has_m {
                out.push_str(&format!("{public}state ys[{dom}]: Int\n\n"));
                out.push_str("init {\n  xs |-> 0\n  ys |-> 0\n}\n\n");
            } else {
                out.push_str("init { xs |-> 0 }\n\n");
            }
            ("xs[i]", "xs'[i]", "ys[i]", "ys'[i]")
        }
        None => {
            out.push_str(&format!("{public}state x: Int\n\n"));
            if cell.has_m {
                out.push_str(&format!("{public}state y: Int\n\n"));
                out.push_str("init {\n  x = 0\n  y = 0\n}\n\n");
            } else {
                out.push_str("init { x = 0 }\n\n");
            }
            ("x", "x'", "y", "y'")
        }
    };
    let names = Names {
        n: n.into(),
        n_next: n_next.into(),
        m: m.into(),
        m_next: m_next.into(),
        top: cell.top.to_string(),
        lim: cell.top.to_string(),
        k: cell.k.unwrap_or(1).to_string(),
        bump: false,
        builtin: 0,
        id: if cell.id { id } else { None },
        index: index.map(|dom| ("i".to_string(), dom.to_string())),
        own: false,
    };
    for a in cell.live_actions() {
        let text = cell.action_text(a, &names);
        out.push_str(&text.replacen("action ", &format!("{public}action "), 1));
    }
    out
}

/// The `maps` block for the states of the cell.
fn maps_block(cell: &Cell, indexed: Option<&str>) -> String {
    let (x, y) = match indexed {
        Some(index) => (format!("xs[{index}]"), format!("ys[{index}]")),
        None => ("x".to_string(), "y".to_string()),
    };
    if cell.has_m {
        format!("maps {{\n  n = {x}\n  m = {y}\n}}")
    } else {
        format!("maps {{ n = {x} }}")
    }
}

/// The step lines of an entry over its own copied actions (`prefix` is `""`
/// or `a.`, `os[i].`).
fn copy_lines(cell: &Cell, prefix: &str, binders: &[String], index: bool) -> String {
    let mut out = String::new();
    for (binder, call) in cell.call_parts() {
        let mut all = binders.to_vec();
        all.extend(binder);
        let call = match (index, call.as_str()) {
            (true, "add(j)") => "add(i, j)".to_string(),
            (true, name) => format!("{name}(i)"),
            (false, name) => name.to_string(),
        };
        if all.is_empty() {
            out.push_str(&format!("    {prefix}{call}\n"));
        } else {
            out.push_str(&format!(
                "    choose {} {{ {prefix}{call} }}\n",
                all.join(", ")
            ));
        }
    }
    out
}

fn copy_fair(cell: &Cell, prefix: &str) -> String {
    cell.fair_lines(prefix).concat()
}

fn empty_project(label: &str) -> Project {
    Project {
        label: label.to_string(),
        files: Vec::new(),
        paths: Vec::new(),
        indexes: Vec::new(),
        scenario: None,
        empty: None,
        own: Vec::new(),
        check: Vec::new(),
        needs_check: true,
    }
}

/// The names of a `check` line. A reach of an indexed instance has no job
/// yet, and `check` does not know its name.
fn check_names(cell: &Cell, project: &Project, indexed: bool) -> Vec<String> {
    cell.live_props()
        .filter(|(_, p)| !(indexed && p.class() == "reach"))
        .flat_map(|(_, p)| project.job_names(&p.name))
        .collect()
}

/// An entry whose states copy the cell, and the cell under `maps`. `checked`
/// adds the `check` line that names each property of the instance.
pub fn mapped(cell: &Cell, shape: &Shape, kind: MapKind, checked: bool) -> Project {
    let module = &cell.file;
    let dom = number_dom(&shape.dom, kind == MapKind::Hand);
    let mut project = empty_project(match kind {
        MapKind::One => "mapped",
        MapKind::Indexed => "mapidx",
        MapKind::Hand => "maphand",
    });
    let mut out = format!("use {module}\n\n");
    let indexed = kind != MapKind::One;
    if let (true, Dom::Param(..)) = (indexed, &dom) {
        out.push_str("param d: Set(Int)\n\n");
    }
    out.push_str(&clash_text(shape));
    let dom_text = dom.text();
    out.push_str(&copy_text(
        cell,
        indexed.then_some(dom_text.as_str()),
        Some(if indexed { "i".into() } else { "0".into() }),
        false,
    ));
    match kind {
        MapKind::One => {
            out.push_str(&format!(
                "inst c = {module}({}) {}\n\n",
                cell.args("0"),
                maps_block(cell, None)
            ));
            project.paths = vec!["c".into()];
        }
        MapKind::Indexed => {
            out.push_str(&format!(
                "inst cs[i in {dom_text}] = {module}({}) {}\n\n",
                cell.args("i"),
                maps_block(cell, Some("i"))
            ));
            project.paths = vec!["cs".into()];
        }
        MapKind::Hand => {
            for index in dom.elems() {
                out.push_str(&format!(
                    "inst c{index} = {module}({}) {}\n\n",
                    cell.args(&index),
                    maps_block(cell, Some(&index))
                ));
                project.paths.push(format!("c{index}"));
                project.indexes.push(index);
            }
        }
    }
    out.push_str("step {\n  choose {\n");
    let binders: Vec<String> = if indexed {
        vec![format!("i in {dom_text}")]
    } else {
        Vec::new()
    };
    out.push_str(&copy_lines(cell, "", &binders, indexed));
    out.push_str("    next {}\n  }\n}\n\nspec main {\n");
    out.push_str(&copy_fair(cell, ""));
    if checked {
        project.check = check_names(cell, &project, kind == MapKind::Indexed);
        out.push_str(&format!("  check {}\n", project.check.join(", ")));
    }
    out.push_str("}\n");
    if let (true, Dom::Param(n, empty)) = (indexed, &dom) {
        if *empty {
            out.push_str("\nscenario none { d = {} }\n");
            project.empty = Some("none".into());
        }
        let elems: Vec<String> = (0..*n).map(|i| i.to_string()).collect();
        out.push_str(&format!(
            "\nscenario full {{ d = {{{}}} }}\n",
            elems.join(", ")
        ));
        project.scenario = Some("full".into());
    }
    project.files = vec![
        ("main.tal".into(), out),
        (format!("{module}.tal"), cell.text()),
    ];
    project
}

/// What the outer module holds.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Inner {
    /// `inst b = cell()`.
    Plain,
    /// `inst bs[j in 0..1] = cell()`.
    Indexed,
    /// Its own states and `inst c = cell() maps { n = x }`.
    Mapped,
}

/// A cell inside `outer.tal`, which the entry instances plainly (`inst a =
/// outer()`) or with an index (`inst os[i in D] = outer()`); and the flat
/// twin: the same cells as direct instances of the entry. The clash
/// declarations stand in the OUTER module; the twin has none.
pub fn nested(cell: &Cell, shape: &Shape, inner: Inner, top_indexed: bool) -> (Project, Project) {
    let module = &cell.file;
    let dom = match number_dom(&shape.dom, false) {
        Dom::Param(n, _) => Dom::Range(n),
        other => other,
    };
    let dom_text = dom.text();
    let mut outer = format!("use {module}\n\n");
    if cell.id {
        outer.push_str("param base: Int\n\n");
    }
    outer.push_str(&clash_text(shape));
    let mut project = empty_project("nested");
    project.needs_check = inner == Inner::Mapped;
    let top = if top_indexed { "os[i]" } else { "a" };
    let top_path = if top_indexed { "os" } else { "a" };
    let top_binders: Vec<String> = if top_indexed {
        vec![format!("i in {dom_text}")]
    } else {
        Vec::new()
    };
    let free = Link::default();
    let (lines, fair): (String, String) = match inner {
        Inner::Plain => {
            outer.push_str(&format!("inst b = {module}({})\n", cell.args("base")));
            project.paths = vec![format!("{top_path}.b")];
            let target = format!("{top}.b");
            let lines = lines_for(cell, &free, &target, &top_binders);
            (
                lines.iter().map(|l| l.text()).collect(),
                copy_fair(cell, &format!("{target}.")),
            )
        }
        Inner::Indexed => {
            outer.push_str(&format!(
                "inst bs[j in 0..1] = {module}({})\n",
                cell.args("base * 2 + j")
            ));
            project.paths = vec![format!("{top_path}.bs")];
            let target = format!("{top}.bs[j]");
            let mut binders = top_binders.clone();
            binders.push("j in 0..1".into());
            let lines: String = lines_for(cell, &free, &target, &binders)
                .iter()
                .map(|l| l.text())
                .collect();
            // `j` is the index here: the parameter of `add` gets another name.
            (
                lines
                    .replace("j in 1..", "q in 1..")
                    .replace("add(j)", "add(q)"),
                copy_fair(cell, &format!("{target}.")),
            )
        }
        Inner::Mapped => {
            outer.push_str(&copy_text(cell, None, Some("base".into()), true));
            outer.push_str(&format!(
                "inst c = {module}({}) {}\n",
                cell.args("base"),
                maps_block(cell, None)
            ));
            project.paths = vec![format!("{top_path}.c")];
            (
                copy_lines(cell, &format!("{top}."), &top_binders, false),
                copy_fair(cell, &format!("{top}.")),
            )
        }
    };
    let base = |text: &str| {
        if cell.id {
            format!("base = {text}")
        } else {
            String::new()
        }
    };
    let mut main = String::from("use outer\n\n");
    if top_indexed {
        main.push_str(&format!(
            "inst os[i in {dom_text}] = outer({})\n\n",
            base("i")
        ));
    } else {
        main.push_str(&format!("inst a = outer({})\n\n", base("0")));
    }
    main.push_str(&format!(
        "step {{\n  choose {{\n{lines}    next {{}}\n  }}\n}}\n\nspec main {{\n"
    ));
    // A fair line for each leaf has no single text under two indexes.
    let leaf_fair = !(top_indexed && inner == Inner::Indexed);
    if leaf_fair {
        main.push_str(&fair);
    }
    if inner == Inner::Mapped {
        project.check = check_names(cell, &project, top_indexed);
        main.push_str(&format!("  check {}\n", project.check.join(", ")));
    }
    main.push_str("}\n");
    project.files = vec![
        ("main.tal".into(), main),
        ("outer.tal".into(), outer),
        (format!("{module}.tal"), cell.text()),
    ];
    // The flat twin: no clash, the same cells as instances of the entry.
    let mut flat_shape = Shape::new(Kind::Hand, dom.clone(), Link::default());
    let mut flat_cell = cell.clone();
    if !leaf_fair {
        flat_cell.fair.clear();
    }
    let mut flat = match (inner, top_indexed) {
        (Inner::Plain, false) => build(&flat_cell, &flat_shape.with(Kind::Plain(1))),
        (Inner::Plain, true) => build(&flat_cell, &flat_shape.with(Kind::Indexed)),
        (Inner::Indexed, false) => {
            flat_shape.dom = Dom::Range(2);
            build(&flat_cell, &flat_shape)
        }
        (Inner::Indexed, true) => {
            let mut instances = Vec::new();
            for i in 0..dom.size() {
                for j in 0..2 {
                    instances.push((format!("c{i}{j}"), (i * 2 + j).to_string()));
                }
            }
            plain_project(&flat_cell, &flat_shape, &instances, "flat")
        }
        (Inner::Mapped, false) => mapped(&flat_cell, &flat_shape, MapKind::One, true),
        (Inner::Mapped, true) => mapped(&flat_cell, &flat_shape, MapKind::Indexed, true),
    };
    flat.label = "flat".into();
    flat.indexes.clear();
    (project, flat)
}

/// The inner and the top form of a cell: a function of parts that the
/// minimizer keeps, so a smaller model has the same forms.
pub fn nest_plan(cell: &Cell) -> (Inner, bool) {
    let key = cell.props.len() * 7 + cell.actions.len() + cell.top as usize;
    let inner = [Inner::Plain, Inner::Indexed, Inner::Mapped][key % 3];
    (inner, (key / 3) % 2 == 1)
}

/// The forms of this file for the checks that read one form at a time.
pub fn more_forms(cell: &Cell, shape: &Shape) -> Vec<Project> {
    let (inner, top) = nest_plan(cell);
    let mut unchecked = mapped(cell, shape, MapKind::One, false);
    unchecked.label = "mapped-nocheck".into();
    vec![
        mapped(cell, shape, MapKind::One, true),
        mapped(cell, shape, MapKind::Indexed, true),
        unchecked,
        nested(cell, shape, inner, top).0,
    ]
}
