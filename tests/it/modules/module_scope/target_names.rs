use super::*;
use std::path::Path;

struct Target {
    kind: &'static str,
    declaration: &'static str,
    own: Option<&'static str>,
    init: Option<&'static str>,
}

const TARGETS: [Target; 6] = [
    Target {
        kind: "fn",
        declaration: "fn size(xs: Set(Int)) -> Int { 7 }",
        own: Some("size({1, 2}) == 7"),
        init: None,
    },
    Target {
        kind: "const",
        declaration: "const size = 7",
        own: Some("size == 7"),
        init: None,
    },
    Target {
        kind: "state",
        declaration: "pub state size: Int",
        own: Some("size == 7"),
        init: Some("size = 7"),
    },
    Target {
        kind: "derived",
        declaration: "derived size = 7",
        own: Some("size == 7"),
        init: None,
    },
    Target {
        kind: "action",
        declaration: "action size {\n  require m == 0\n  next { m' = 7 }\n}",
        own: None,
        init: None,
    },
    Target {
        kind: "update",
        declaration: "update size() {\n  m' = 7\n}",
        own: None,
        init: None,
    },
];

const CALL: &str = "size({1, 2}) == 2";

const FORMS: [&str; 7] = [
    "nested",
    "nested_indexed",
    "indexed_nested",
    "deep",
    "deep_mid",
    "used",
    "used_indexed",
];

const MAPPED_FORMS: [&str; 3] = ["mapped", "mapped_read", "mapped_indexed"];

fn files(pairs: &[(&str, String)]) -> Vec<(String, String)> {
    pairs
        .iter()
        .map(|(name, text)| (name.to_string(), text.clone()))
        .collect()
}

fn target_text(target: &Target, extra: &str) -> String {
    let init = target
        .init
        .map_or(String::new(), |init| format!("  {init}\n"));
    let mut text = format!(
        "{}\n\npub state m: Int\n\ninit {{\n  m = 0\n{extra}{init}}}\n\n",
        target.declaration
    );
    match (target.own, target.kind) {
        (Some(own), _) => text.push_str(&format!("pub derived own_ok = {own}\n\n")),
        (None, "action") => text.push_str("pub action mine { size }\n\n"),
        (None, _) => text.push_str("pub action mine {\n  require m == 0\n  next { size() }\n}\n\n"),
    }
    text
}

const PLAIN_TARGET: &str = "pub state m: Int\n\ninit { m = 0 }\n\n";

fn cell() -> String {
    format!(
        "pub state n: Int\n\ninit {{ n = 0 }}\n\npub action go {{\n  require n == 0 && {CALL}\n  next {{ n' = 1 }}\n}}\n"
    )
}

fn model(form: &str, target: &Target) -> Vec<(String, String)> {
    let (module, instance, step, stays, prefix, mut project) = match form {
        "deep" | "deep_mid" => {
            let (top, mid) = if form == "deep" {
                (target_text(target, ""), PLAIN_TARGET.to_string())
            } else {
                (PLAIN_TARGET.to_string(), target_text(target, ""))
            };
            let project = files(&[
                ("cell.tal", cell()),
                (
                    "mid.tal",
                    format!("use cell\n\n{mid}inst b = cell()\n\npub action go2 {{ b.go }}\n"),
                ),
                (
                    "top.tal",
                    format!("use mid\n\n{top}inst k = mid()\n\npub action go2 {{ k.go2 }}\n"),
                ),
            ]);
            let prefix = if form == "deep" { "a." } else { "a.k." };
            (
                "top",
                "inst a = top()",
                "a.go2",
                "a.k.b.n == 0",
                prefix,
                project,
            )
        }
        "used" | "used_indexed" => {
            let own = target_text(target, "  n = 0\n");
            let cell = format!(
                "use defs *\n\n{own}pub state n: Int\n\npub action go {{\n  require n == 0 && fine(n)\n  next {{ n' = 1 }}\n}}\n"
            );
            let defs = format!("pub fn fine(k: Int) -> Bool {{ k >= 0 && {CALL} }}\n");
            let project = files(&[("cell.tal", cell), ("defs.tal", defs)]);
            if form == "used" {
                ("cell", "inst a = cell()", "a.go", "a.n == 0", "a.", project)
            } else {
                (
                    "cell",
                    "inst cs[i in 0..1] = cell()",
                    "choose i in 0..1 { cs[i].go }",
                    "cs[0].n + cs[1].n == 0",
                    "cs[0].",
                    project,
                )
            }
        }
        _ => {
            let (inner, go) = if form == "nested_indexed" {
                ("inst bs[i in 0..1] = cell()", "bs[0].go")
            } else {
                ("inst b = cell()", "b.go")
            };
            let outer = format!(
                "use cell\n\n{}{inner}\n\npub action go2 {{ {go} }}\n",
                target_text(target, "")
            );
            let project = files(&[("cell.tal", cell()), ("outer.tal", outer)]);
            match form {
                "indexed_nested" => (
                    "outer",
                    "inst os[j in 0..1] = outer()",
                    "choose j in 0..1 { os[j].go2 }",
                    "os[0].b.n + os[1].b.n == 0",
                    "os[0].",
                    project,
                ),
                "nested_indexed" => (
                    "outer",
                    "inst a = outer()",
                    "a.go2",
                    "a.bs[0].n == 0",
                    "a.",
                    project,
                ),
                _ => (
                    "outer",
                    "inst a = outer()",
                    "a.go2",
                    "a.b.n == 0",
                    "a.",
                    project,
                ),
            }
        }
    };
    let mine = if target.own.is_none() {
        format!("    {prefix}mine\n")
    } else {
        String::new()
    };
    let own = match target.own {
        Some(_) => format!("invariant own {{ {prefix}own_ok }}"),
        None => format!("invariant mine_ran {{ {prefix}m == 0 }}"),
    };
    let main = format!(
        "use {module}\n\n{instance}\n\nstep {{\n  choose {{\n    {step}\n{mine}    next {{}}\n  }}\n}}\n\ninvariant stays {{ {stays} }}\n\n{own}\n\nspec main {{}}\n"
    );
    project.push(("main.tal".into(), main));
    project
}

fn mapped_model(form: &str, target: &Target) -> Vec<(String, String)> {
    let init = target
        .init
        .map_or(String::new(), |init| format!("  {init}\n"));
    let cell = format!(
        "use defs *\n\n{}\n\npub state n: Int\n\ninit {{\n  n = 0\n{init}}}\n\npub action go {{\n  require n == 0 && fine(n)\n  next {{ n' = 1 }}\n}}\n\nstep {{\n  choose {{\n    go\n    next {{}}\n  }}\n}}\n\nspec main {{}}\n",
        target.declaration
    );
    let defs = format!("pub fn fine(k: Int) -> Bool {{ k >= 0 && {CALL} }}\n");
    let state = target.init.is_some();
    let (size_state, size_init, size_map) = if state {
        ("state sz: Int\n\n", "  sz = 7\n", "\n  size = sz")
    } else {
        ("", "", "")
    };
    let main = if form == "mapped_indexed" {
        format!(
            "use cell\n\nstate xs[0..1]: Int\n\n{size_state}init {{\n  xs |-> 0\n{size_init}}}\n\naction up(i: Int) {{\n  require xs[i] == 0\n  next {{ xs'[i] = 1 }}\n}}\n\ninst cs[i in 0..1] = cell() maps {{\n  n = xs[i]{size_map}\n}}\n\nstep {{\n  choose {{\n    choose i in 0..1 {{ up(i) }}\n    next {{}}\n  }}\n}}\n\ninvariant stays {{ xs[0] + xs[1] == 0 }}\n\ninvariant is_go {{ (xs'[0] == xs[0] + 1) == cs[0].go }}\n\nspec main {{}}\n"
        )
    } else {
        let check = if form == "mapped" {
            "spec main { refines c }\n"
        } else {
            "invariant is_go { (cn' == cn + 1) == c.go }\n\nspec main {}\n"
        };
        format!(
            "use cell\n\nstate cn: Int\n\n{size_state}init {{\n  cn = 0\n{size_init}}}\n\naction up {{\n  require cn == 0\n  next {{ cn' = 1 }}\n}}\n\ninst c = cell() maps {{\n  n = cn{size_map}\n}}\n\nstep {{\n  choose {{\n    up\n    next {{}}\n  }}\n}}\n\ninvariant stays {{ cn == 0 }}\n\n{check}"
        )
    };
    files(&[("cell.tal", cell), ("defs.tal", defs), ("main.tal", main)])
}

struct Case {
    label: String,
    files: Vec<(String, String)>,
    results: Vec<(&'static str, &'static str)>,
    states: u64,
}

fn cases() -> Vec<Case> {
    let mut cases = Vec::new();
    for form in FORMS {
        for target in &TARGETS {
            let indexed = matches!(form, "indexed_nested" | "used_indexed");
            let (own, states) = match target.own {
                Some(_) => (("own", "Holds"), if indexed { 4 } else { 2 }),
                None => (("mine_ran", "Counterexample"), if indexed { 8 } else { 4 }),
            };
            let mut results = vec![own, ("stays", "Counterexample")];
            results.sort();
            cases.push(Case {
                label: format!("{form}-{}", target.kind),
                files: model(form, target),
                results,
                states,
            });
        }
    }
    for form in MAPPED_FORMS {
        for target in TARGETS.iter().filter(|target| target.own.is_some()) {
            let check = if form == "mapped" { "c" } else { "is_go" };
            let mut results = vec![(check, "Holds"), ("stays", "Counterexample")];
            results.sort();
            cases.push(Case {
                label: format!("{form}-{}", target.kind),
                files: mapped_model(form, target),
                results,
                states: if form == "mapped_indexed" { 4 } else { 2 },
            });
        }
    }
    cases
}

fn run(folder: &Path, file: &str, arguments: &[&str]) -> (Vec<(String, String)>, Option<u64>) {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join(file))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap();
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "{}: {error}: {}",
                folder.display(),
                String::from_utf8_lossy(&output.stderr)
            )
        });
    let jobs = report["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{report}"));
    let mut results = jobs
        .iter()
        .filter(|job| job["property"] != "<structural>")
        .map(|job| {
            (
                job["property"].as_str().unwrap_or_default().to_string(),
                job["actual"].as_str().unwrap_or_default().to_string(),
            )
        })
        .collect::<Vec<_>>();
    results.sort();
    (results, jobs[0]["states"].as_u64())
}

fn expected(results: &[(&str, &str)], holds: &str) -> Vec<(String, String)> {
    results
        .iter()
        .map(|(property, result)| {
            let result = if *result == "Holds" { holds } else { result };
            (property.to_string(), result.to_string())
        })
        .collect()
}

pub(super) fn assert_target_names(arguments: &[&str], holds: &str, counts: bool) {
    let root = crate::support::test_folder("module_scope_target_names");
    let mut wrong = Vec::new();
    for case in cases() {
        let folder = root.join(&case.label);
        std::fs::create_dir_all(&folder).unwrap();
        for (file, text) in &case.files {
            std::fs::write(folder.join(file), text).unwrap();
        }
        let (results, states) = run(&folder, "main.tal", arguments);
        let want = expected(&case.results, holds);
        if results != want || (counts && states != Some(case.states)) {
            wrong.push(format!("{}: {results:?}, {states:?} states", case.label));
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}\n{}", wrong.join("\n"));
}

const AUDIT: [(&str, u64, &[(&str, &str)]); 15] = [
    ("f_min/main.tal", 3, &[("never_two", "Counterexample")]),
    ("f_min/alone.tal", 3, &[("never_two", "Counterexample")]),
    ("f_used/main.tal", 3, &[("never_two", "Counterexample")]),
    ("f_used/entry.tal", 3, &[("never_two", "Counterexample")]),
    ("f_idx/main.tal", 3, &[("never_two", "Counterexample")]),
    ("f_const/main.tal", 3, &[("never_two", "Counterexample")]),
    ("v_mapused/main.tal", 3, &[("c", "Holds")]),
    (
        "f_nested/main.tal",
        6,
        &[
            ("le", "Holds"),
            ("m_never_two", "Holds"),
            ("never_two", "Counterexample"),
        ],
    ),
    (
        "f_nested/main2.tal",
        6,
        &[
            ("le", "Holds"),
            ("m_never_two", "Holds"),
            ("never_two", "Counterexample"),
        ],
    ),
    (
        "b3_mapmax/main.tal",
        3,
        &[
            ("c", "Holds"),
            ("never_two", "Counterexample"),
            ("own_max", "Holds"),
        ],
    ),
    (
        "e_args/main.tal",
        27,
        &[
            ("cs_never_two", "Counterexample"),
            ("le2", "Holds"),
            ("never_two", "Counterexample"),
        ],
    ),
    (
        "i_multi/main.tal",
        8,
        &[("not_all", "Counterexample"), ("tw", "Holds")],
    ),
    (
        "j_entryfn/main.tal",
        3,
        &[
            ("never_two", "Counterexample"),
            ("own", "Holds"),
            ("stays", "Holds"),
        ],
    ),
    ("f_ns/main.tal", 3, &[("never_two", "Counterexample")]),
    ("f_ns/entry.tal", 3, &[("never_two", "Counterexample")]),
];

pub(super) fn assert_audit_models(arguments: &[&str], holds: &str, counts: bool) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/modules/target_names");
    let mut wrong = Vec::new();
    for (file, count, results) in AUDIT {
        let (folder, file) = file.split_once('/').unwrap();
        let (actual, states) = run(&root.join(folder), file, arguments);
        if actual != expected(results, holds) || (counts && states != Some(count)) {
            wrong.push(format!("{folder}/{file}: {actual:?}, {states:?} states"));
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}\n{}", wrong.join("\n"));
}

#[test]
fn a_bare_built_in_call_under_an_instance_target_reads_the_built_in_on_native() {
    assert_target_names(&["--engine", "native", "--workers", "2"], "Holds", true);
}

#[test]
fn the_audit_models_of_instance_target_names_give_their_hand_counts_on_native() {
    assert_audit_models(&["--engine", "native", "--workers", "2"], "Holds", true);
}
