use super::temporal_reads::{error, run, talia};
use std::process::Command;

#[track_caller]
fn assert_authored(label: &str, output: &str) {
    for generated in [
        "$local",
        "$index",
        "$lifted_",
        "$instance_key",
        "$uniform_key",
        "$bound_",
        "__",
    ] {
        assert!(
            !output.contains(generated),
            "{label}: the output holds {generated}: {output}"
        );
    }
}

fn output_of(name: &str, command: &str, arguments: &[&str]) -> String {
    let main = crate::support::test_folder("temporal_reads")
        .join(name)
        .join("main.tal");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg(command)
        .arg(main)
        .args(arguments)
        .output()
        .unwrap();
    String::from_utf8_lossy(&output.stdout).to_string()
}

const TEXT_CELL: &str = "pub state p: Int

pub state q: Int

init {
  p = 0
  q = 0
}

type Slot {
  Used(k: Int)
  Spare
}

fn pos(x: Int) -> Bool { x >= p }

pub action tup {
  choose (p, k) in {(1, 5)} {
    require q == 0
    next { q' = p + k }
  }
}

pub action con {
  choose Used(k: p) in {Used(k: 1)} {
    require q == 0
    next { q' = p }
  }
}

pub action conw {
  choose Used(k: w) in {Used(k: 2)} {
    require q == 0
    next { q' = w }
  }
}

pub action par(p: Int) {
  require p == 3 && q == 0 && all({1}, pos)
  next { q' = p }
}

pub action letq {
  let p = p + 4
  require q == 0
  next { q' = p }
}

step {
  choose {
    tup
    con
    conw
    par(3)
    letq
  }
}

invariant low { q < 6 }
";

fn text_entry(instance: &str, path: &str) -> String {
    format!(
        "use cell\n\n{instance}\n\nstep {{\n  choose {{\n    {path}.tup\n    {path}.con\n    {path}.conw\n    {path}.par(3)\n    {path}.letq\n  }}\n}}\n\nspec main {{}}\n"
    )
}

fn json_names(json: &str) -> (Vec<String>, Vec<String>) {
    let report: serde_json::Value = serde_json::from_str(json).unwrap_or_else(|e| {
        panic!("{e}: {json}");
    });
    let mut sites = Vec::new();
    let mut arguments = Vec::new();
    for job in report["jobs"].as_array().unwrap() {
        for site in job["transitions_by_site"].as_array().into_iter().flatten() {
            let kind = site["kind"].as_str().unwrap();
            let name = site["name"].as_str().unwrap();
            let name = name.rsplit('.').next().unwrap();
            sites.push(format!("{kind} {name}"));
        }
        for step in job["trace"]["steps"].as_array().into_iter().flatten() {
            for argument in step["action"]["arguments"].as_array().into_iter().flatten() {
                arguments.push(argument["name"].as_str().unwrap().to_string());
            }
        }
    }
    sites.sort();
    sites.dedup();
    arguments.sort();
    arguments.dedup();
    (sites, arguments)
}

#[test]
fn each_output_shows_the_binder_that_the_user_wrote() {
    let alone = format!("{TEXT_CELL}\nspec main {{}}\n");
    let plain = text_entry("inst a = cell()\n\ninst b = cell()", "b");
    let indexed = text_entry("inst cs[p in 0..1] = cell()", "cs[1]");
    let mut names = Vec::new();
    for (label, entry) in [("alone", &alone), ("plain", &plain), ("indexed", &indexed)] {
        let files = [("main.tal", entry.as_str()), ("cell.tal", TEXT_CELL)];
        let name = format!("local-texts-{label}");
        let text = talia(&name, &files, &[]);
        let text = String::from_utf8_lossy(&text.stdout).to_string();
        assert!(text.contains("ounterexample"), "{label}: {text}");
        assert_authored(label, &text);
        let json = output_of(&name, "check", &["--json"]);
        assert_authored(label, &json);
        names.push((label, json_names(&json)));
        let graph = output_of(&name, "check", &["--graph", "--json"]);
        assert_authored(label, &graph);
        let view = output_of(&name, "view", &[]);
        assert_authored(label, &view);
        assert_authored(label, &output_of(&name, "view", &["--json"]));
        let (head, let_line, requires) = match label {
            "alone" => ("par(p)", "let      p = p + 4", "all({1}, pos)"),
            "plain" => ("b.par(p)", "let      p = b.p + 4", "all({1}, b.pos)"),
            _ => (
                "cs.par(p, p)",
                "let      p = cs.p[p] + 4",
                "all({1}, cs.pos)",
            ),
        };
        for line in [head, let_line, requires, "takes    (p, k) in {(1, 5)}"] {
            assert!(view.contains(line), "{label}: no `{line}` in {view}");
        }
        assert!(
            view.contains("takes    Used(k: p) from {Used(k: 1)}"),
            "{label}: {view}"
        );
    }
    let sites = [
        "choose (p, k)",
        "choose Used(k: p)",
        "choose Used(k: w)",
        "choose alternatives",
    ];
    for (label, (found_sites, arguments)) in &names {
        assert_eq!(found_sites, &sites, "{label}");
        assert!(arguments.iter().any(|name| name == "(p, k)"), "{label}");
        let binders = ["(p, k)", "Used(k: p)", "Used(k: w)", "p"];
        for name in arguments {
            assert!(binders.contains(&name.as_str()), "{label}: {name}");
        }
    }
}

fn message(text: &str) -> String {
    let line = text
        .lines()
        .find(|line| !line.starts_with("memory: no --memory-limit given"))
        .unwrap_or_default();
    let mut parts = line.splitn(2, ".tal");
    parts.next();
    let rest = parts.next().unwrap_or(line);
    let rest = match rest.find("]:") {
        Some(at) => &rest[at + 1..],
        None => rest,
    };
    rest.trim_start_matches(':').to_string()
}

const ERROR_CELL: &str = "pub state n: Int

pub state m: Int

init {
  n = 0
  m = 0
}

type P {
  Pair(n: Int, m: Int)
}

pub action set(k: Int) {
  require k == 1
  next { n' = k }
}

pub action go { next { m' = 1 - m } }

step {
  choose {
    set(1)
    go
  }
}
";

const ERROR_PLAIN: &str = "use cell

inst a = cell()

inst b = cell()

step {
  choose {
    b.set(1)
    b.go
  }
}

spec main {}
";

const ERROR_INDEXED: &str = "use cell

inst cs[i in 0..1] = cell()

step {
  choose {
    cs[1].set(1)
    cs[1].go
  }
}

spec main {}
";

const ERROR_MAPPED: &str = "use cell

state x: Int

state y: Int

init {
  x = 0
  y = 0
}

action ax { next { y' = 1 - y } }

inst b = cell() maps {
  n = x
  m = y
}

step { ax }

spec main {}
";

fn errors(name: &str, property: &str) -> Vec<(&'static str, String)> {
    let cell = format!("{ERROR_CELL}\n{property}");
    let alone = format!("{cell}\nspec main {{}}\n");
    [
        ("alone", alone.as_str()),
        ("plain", ERROR_PLAIN),
        ("indexed", ERROR_INDEXED),
        ("mapped", ERROR_MAPPED),
    ]
    .into_iter()
    .map(|(form, entry)| {
        let files = [("main.tal", entry), ("cell.tal", cell.as_str())];
        let text = error(&format!("local-texts-{name}-{form}"), &files);
        assert_authored(form, &text);
        (form, message(&text))
    })
    .collect()
}

#[test]
fn an_action_call_under_a_binder_of_its_name_has_the_error_of_the_module_alone() {
    let value =
        "actions cannot be used as values; use the action in step, or test it in a step invariant";
    let callee = "expected a function value";
    let temporal = "temporal properties read a step only in always { eventually { ... } } or eventually { always { ... } }; a property about every step is an invariant that reads x'";
    for (name, property, expected) in [
        (
            "state",
            "invariant t { all set in 1..1 { !set(set) } }\n",
            format!("28:34: {value}"),
        ),
        (
            "let",
            "invariant t {\n  let set = 1\n  !set(set)\n}\n",
            format!("30:4: {value}"),
        ),
        (
            "step",
            "invariant t { all set in 1..1 { set(set) => n' == 1 } }\n",
            format!("28:33: {callee}"),
        ),
        (
            "temporal",
            "temporal t { always { eventually { any set in 1..1 { set(set) } } } }\n",
            format!("28:54: {temporal}"),
        ),
        (
            "temporal-step",
            "temporal t { always { eventually { any set in 1..1 { set(set) && go } } } }\n",
            format!("28:54: {callee}"),
        ),
    ] {
        for (form, message) in errors(name, property) {
            assert_eq!(message, expected, "{name}, {form}");
        }
    }
}

#[test]
fn a_callee_that_the_module_alone_reads_from_the_declaration_compiles() {
    let cell = format!(
        "{ERROR_CELL}
update bump(k: Int) {{ m' = m + k }}

pub action line {{
  choose set in 1..1 {{
    set(set)
  }}
}}

pub action up {{
  require m == 5
  choose bump in 1..1 {{
    next {{ bump(bump) }}
  }}
}}

invariant en {{ all set in 1..1 {{ enabled set(set) }} }}

invariant en0 {{ all set in 0..0 {{ enabled set(set) }} }}
"
    );
    let alone = format!("{cell}\nspec main {{}}\n");
    let files = [("main.tal", alone.as_str()), ("cell.tal", cell.as_str())];
    let jobs = run("local-texts-callee-alone", &files, &[]);
    assert_eq!(jobs["en"], "Holds", "{jobs:?}");
    assert_eq!(jobs["en0"], "Counterexample", "{jobs:?}");
    for (form, entry) in [("plain", ERROR_PLAIN), ("indexed", ERROR_INDEXED)] {
        let files = [("main.tal", entry), ("cell.tal", cell.as_str())];
        let jobs = run(&format!("local-texts-callee-{form}"), &files, &[]);
        let verdicts = |property: &str| {
            jobs.iter()
                .filter(|(job, _)| job.ends_with(property))
                .map(|(_, verdict)| verdict.as_str())
                .collect::<Vec<_>>()
        };
        let (en, en0) = (verdicts(".en"), verdicts(".en0"));
        assert!(!en.is_empty() && en.iter().all(|verdict| *verdict == "Holds"));
        assert!(
            !en0.is_empty() && en0.iter().all(|verdict| *verdict == "Counterexample"),
            "{form}: {jobs:?}"
        );
    }
}

#[test]
fn a_constructor_call_with_plain_names_means_what_it_means_alone() {
    let cell = format!(
        "{ERROR_CELL}
pub action act {{
  let n = 5
  require Pair(n, m) == Pair(n: 5, m: 0)
  next {{ m' = 1 }}
}}

invariant s {{ Pair(n, m) == Pair(n: n, m: m) }}

invariant b {{ all n in 7..7 {{ Pair(n, m) == Pair(n: 7, m: m) }} }}

invariant d {{ all n in 7..7 {{ Pair(n, m) != Pair(n: 7, m: m) }} }}
"
    );
    let alone = format!("{cell}\nspec main {{}}\n");
    let outer = "use cell\n\ninst c = cell()\n\npub action cgo { c.go }\n\nstep { cgo }\n";
    let nested = "use outer\n\ninst o = outer()\n\nstep { o.cgo }\n\nspec main {}\n";
    let mapped = ERROR_MAPPED.replace("spec main {}", "spec main {\n  check b.s, b.b, b.d\n}");
    for (form, entry, path) in [
        ("alone", alone.as_str(), ""),
        ("plain", ERROR_PLAIN, "b."),
        ("indexed", ERROR_INDEXED, "cs."),
        ("mapped", mapped.as_str(), "b."),
        ("nested", nested, "o.c."),
    ] {
        let files = [
            ("main.tal", entry),
            ("cell.tal", cell.as_str()),
            ("outer.tal", outer),
        ];
        let files = if form == "nested" {
            &files[..]
        } else {
            &files[..2]
        };
        let jobs = run(&format!("local-texts-pair-{form}"), files, &[]);
        for (property, expected) in [("s", "Holds"), ("b", "Holds"), ("d", "Counterexample")] {
            let job = format!("{path}{property}");
            let found = jobs
                .get(&job)
                .or_else(|| jobs.get(&format!("cs[0].{property}")));
            assert_eq!(
                found.map(String::as_str),
                Some(expected),
                "{form}: {job}: {jobs:?}"
            );
        }
    }
    let messages = errors(
        "pair-missing",
        "invariant t { Pair(n) == Pair(n: n, m: m) }\n",
    );
    for (form, message) in &messages[..3] {
        assert_eq!(
            message, "28:15: missing record fields for Pair: m",
            "{form}"
        );
    }
}

fn instance_errors(name: &str, property: &str) -> Vec<(&'static str, String)> {
    let cell = format!("{ERROR_CELL}\n{property}");
    [
        ("plain", ERROR_PLAIN),
        ("indexed", ERROR_INDEXED),
        ("mapped", ERROR_MAPPED),
    ]
    .into_iter()
    .map(|(form, entry)| {
        let folder = crate::support::test_folder("local_texts").join(format!("{name}-{form}"));
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join("main.tal"), entry).unwrap();
        std::fs::write(folder.join("cell.tal"), &cell).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("check")
            .arg(folder.join("main.tal"))
            .output()
            .unwrap();
        assert!(!output.status.success(), "{name}, {form}: {output:?}");
        let text = String::from_utf8_lossy(&output.stderr).to_string();
        assert_authored(form, &text);
        (form, message(&text))
    })
    .collect()
}

#[test]
fn the_advice_for_a_primed_let_names_the_state_of_the_module() {
    let block = "invariant t {\n  all w in 0..0 {\n    let n = n + w\n    n' == n\n  }\n}\n";
    for (form, message) in instance_errors("let-block", block) {
        assert_eq!(
            message,
            "31:5: n is a let value, fixed when it is computed; for the next value write n' + w, or declare derived n",
            "{form}"
        );
    }
    let statement = "pub action t {\n  let n = n + 1\n  next { m' = n' + n }\n}\n";
    for (form, message) in instance_errors("let-statement", statement) {
        assert_eq!(
            message,
            "30:15: n is a let value, fixed when it is computed; for the next value write n' + 1, or declare derived n",
            "{form}"
        );
    }
}
