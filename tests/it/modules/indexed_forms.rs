use std::{collections::BTreeMap, path::Path, process::Command};
use talia::{check, modules};

mod tool_tlc;
mod tool_z3;

const HEADER: &str = "param id: Int\n\nparam bad: Int\n\npub state n: Int\n\ninit { n = 0 }\n\n";

const GO: &str =
    "pub action go {\n  require n == 0\n  next { n' = if id == bad { -1 } else { 1 } }\n}\n";

const FOOTER: &str = "\nstep {\n  choose {\n    go\n    next {}\n  }\n}\n\nspec main {}\n";

struct Form {
    name: &'static str,
    body: &'static str,
    temporal: bool,
    mapped: bool,
}

const FORMS: [Form; 15] = [
    Form {
        name: "prime_invariant",
        body: "@\ninvariant probe { n' >= n }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "bare_action",
        body: "action inner {\n  require n == 0\n  next { n' = if id == bad { -1 } else { 1 } }\n}\n\npub action go { inner }\n\ninvariant probe { n >= 0 }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "invariant_by_name",
        body: "@\ninvariant ok { n >= 0 }\n\ninvariant probe { ok && n <= 1 }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "step_invariant_by_name",
        body: "@\ninvariant moved { n' >= n }\n\ninvariant probe { moved && n <= 1 }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "bare_action_read",
        body: "@\ninvariant probe { go => n' == 1 }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "bare_enabled",
        body: "@\ninvariant probe { enabled go || n == 1 }\n",
        temporal: false,
        mapped: false,
    },
    Form {
        name: "fn_value",
        body: "fn shift(x: Int) -> Int { if id == bad { x - 1 } else { x + 1 } }\n\nfn apply(f: fn(Int) -> Int, x: Int) -> Int { f(x) }\n\npub action go {\n  require n == 0\n  next { n' = apply(shift, n) }\n}\n\ninvariant probe { n >= 0 }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "fn_prime",
        body: "@\nfn plus(k: Int) -> Int { n + k }\n\ninvariant probe { plus(0)' >= plus(0) }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "derived_prime",
        body: "@\nderived d = n + 1\n\ninvariant probe { d' >= d }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "derived_reads_property",
        body: "invariant ok { n >= 0 }\n\nderived fine = ok\n\n@\ninvariant probe { fine }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "fn_reads_property",
        body: "invariant ok { n >= 0 }\n\nfn fine() -> Bool { ok }\n\n@\ninvariant probe { fine() }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "bare_action_in_choose",
        body: "action inner {\n  require n == 0\n  next { n' = if id == bad { -1 } else { 1 } }\n}\n\npub action go {\n  choose {\n    inner\n    next {}\n  }\n}\n\ninvariant probe { n >= 0 }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "action_call_read",
        body: "action inner(k: Int) {\n  require n == 0\n  next { n' = k }\n}\n\npub action go { inner(if id == bad { -1 } else { 1 }) }\n\ninvariant probe { !inner(-1) }\n",
        temporal: false,
        mapped: true,
    },
    Form {
        name: "temporal",
        body: "@\ntemporal probe { eventually { n == 1 } }\n",
        temporal: true,
        mapped: true,
    },
    Form {
        name: "temporal_reads_invariant",
        body: "@\ninvariant ok { n >= 0 }\n\ntemporal probe { always { ok } }\n",
        temporal: true,
        mapped: true,
    },
];

const PAIRS: [(&str, &str); 2] = [("indexed", "hand"), ("mapped_indexed", "mapped_hand")];

fn module(form: &Form) -> String {
    format!("{HEADER}{}{FOOTER}", form.body.replace('@', GO))
}

fn entry(variant: &str, form: &Form, bad: u8) -> String {
    let (readers, instances, step, fairness) = match variant {
        "indexed" => (
            ["cs[0]", "cs[1]"],
            format!("inst cs[i in 0..1] = cell(id = i, bad = {bad})"),
            "choose i in 0..1 { cs[i].go }",
            "fair cs[i].go",
        ),
        "hand" => (
            ["c0", "c1"],
            format!("inst c0 = cell(id = 0, bad = {bad})\n\ninst c1 = cell(id = 1, bad = {bad})"),
            "c0.go\n    c1.go",
            "fair c0.go\n  fair c1.go",
        ),
        "mapped_indexed" => (
            ["cs[0]", "cs[1]"],
            format!("inst cs[i in 0..1] = cell(id = i, bad = {bad}) maps {{ n = xs[i] }}"),
            "choose i in 0..1 { up(i) }",
            "fair up",
        ),
        _ => (
            ["c0", "c1"],
            format!(
                "inst c0 = cell(id = 0, bad = {bad}) maps {{ n = xs[0] }}\n\ninst c1 = cell(id = 1, bad = {bad}) maps {{ n = xs[1] }}"
            ),
            "choose i in 0..1 { up(i) }",
            "fair up",
        ),
    };
    let concrete = if variant.starts_with("mapped") {
        format!(
            "state xs[0..1]: Int\n\ninit {{ xs |-> 0 }}\n\naction up(i: Int) {{\n  require i in 0..1 && xs[i] == 0\n  next {{ xs'[i] = if i == {bad} {{ -1 }} else {{ 1 }} }}\n}}\n\n"
        )
    } else {
        String::new()
    };
    let kind = if form.temporal {
        "temporal"
    } else {
        "invariant"
    };
    let fairness = if form.temporal {
        format!("  {fairness}\n")
    } else {
        String::new()
    };
    format!(
        "use cell\n\n{concrete}{instances}\n\nstep {{\n  choose {{\n    {step}\n    next {{}}\n  }}\n}}\n\n{kind} at0 {{ {}.probe }}\n\n{kind} at1 {{ {}.probe }}\n\nspec main {{\n{fairness}  check at0, at1\n}}\n",
        readers[0], readers[1]
    )
}

fn files(variant: &str, form: &Form, bad: u8) -> Vec<(String, String)> {
    vec![
        ("main.tal".to_string(), entry(variant, form, bad)),
        ("cell.tal".to_string(), module(form)),
    ]
}

fn variants(form: &Form) -> Vec<&'static str> {
    let pairs = if form.mapped { &PAIRS[..] } else { &PAIRS[..1] };
    pairs.iter().flat_map(|(a, b)| [*a, *b]).collect()
}

fn compiled(files: &[(String, String)]) -> String {
    let provider =
        modules::FileMapProvider::new(files.iter().cloned().collect::<BTreeMap<_, _>>()).unwrap();
    match modules::load(&provider, "main.tal") {
        Err(error) => error.to_string(),
        Ok(project) => match check::check_with_names(project.declarations, project.names) {
            Err(error) => error.to_string(),
            Ok(_) => "compiles".into(),
        },
    }
}

#[test]
fn each_form_compiles_in_each_variant() {
    let mut wrong = Vec::new();
    for form in &FORMS {
        for variant in variants(form) {
            for bad in [9, 1] {
                let result = compiled(&files(variant, form, bad));
                if result != "compiles" {
                    wrong.push(format!("{} {variant} bad={bad}: {result}", form.name));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_step_invariant_of_an_indexed_instance_is_read_only_in_a_step() {
    let mut project = files("indexed", &FORMS[0], 9);
    project[0].1 = project[0]
        .1
        .replace("spec main", "derived seen = cs[0].probe\n\nspec main");
    let result = compiled(&project);
    assert!(
        result.contains("main.tal:16:") && result.contains("is a step invariant"),
        "{result}"
    );
}

type Job = (String, Vec<String>);

fn run(folder: &Path, arguments: &[&str]) -> BTreeMap<String, Job> {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap();
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "{}: {error}: {}{}",
                folder.display(),
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            )
        });
    let jobs = report["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{}: {report}", folder.display()));
    jobs.iter()
        .filter(|job| job["property"] != "<structural>")
        .map(|job| {
            let calls = job["trace"]["steps"]
                .as_array()
                .into_iter()
                .flatten()
                .skip(1)
                .map(|step| step["action"]["call"].as_str().unwrap_or("").to_string())
                .collect();
            let property = job["property"].as_str().unwrap().to_string();
            (
                property,
                (job["actual"].as_str().unwrap().to_string(), calls),
            )
        })
        .collect()
}

fn step_of_index_one(variant: &str) -> &'static str {
    match variant {
        "indexed" => "cs[1].",
        "hand" => "c1.",
        _ => "up(1)",
    }
}

pub(super) fn assert_forms(arguments: &[&str], holds: &str) {
    let root = crate::support::test_folder("indexed_forms");
    let mut wrong = Vec::new();
    for form in &FORMS {
        let mut verdicts = BTreeMap::new();
        for variant in variants(form) {
            for bad in [9, 1] {
                let folder = root.join(format!("{}-{variant}-{bad}", form.name));
                std::fs::create_dir_all(&folder).unwrap();
                for (name, text) in files(variant, form, bad) {
                    std::fs::write(folder.join(name), text).unwrap();
                }
                let jobs = run(&folder, arguments);
                let name = format!("{} {variant} bad={bad}", form.name);
                let expected = if bad == 1 { "Counterexample" } else { holds };
                match (jobs.get("at0"), jobs.get("at1")) {
                    (Some((first, _)), Some((second, calls))) => {
                        if first != holds || second != expected {
                            wrong.push(format!("{name}: at0 {first}, at1 {second}"));
                        }
                        let step = step_of_index_one(variant);
                        let last = calls.last().is_some_and(|call| call.starts_with(step));
                        let any = calls.iter().any(|call| call.starts_with(step));
                        let found = if form.temporal { any } else { last };
                        if bad == 1 && !found {
                            wrong.push(format!("{name}: trace {calls:?} has no {step}"));
                        }
                    }
                    _ => wrong.push(format!("{name}: jobs {jobs:?}")),
                }
                let results = jobs
                    .into_iter()
                    .map(|(property, (actual, _))| (property, actual));
                verdicts.insert((variant, bad), results.collect::<Vec<_>>());
            }
        }
        for (indexed, hand) in PAIRS.iter().take(if form.mapped { 2 } else { 1 }) {
            for bad in [9, 1] {
                if verdicts[&(*indexed, bad)] != verdicts[&(*hand, bad)] {
                    wrong.push(format!(
                        "{} {indexed} bad={bad}: {:?}, {hand}: {:?}",
                        form.name,
                        verdicts[&(*indexed, bad)],
                        verdicts[&(*hand, bad)]
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn an_indexed_instance_gives_the_verdicts_of_two_plain_instances_on_native() {
    assert_forms(&["--engine", "native", "--workers", "2"], "Holds");
}
