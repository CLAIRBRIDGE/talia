use super::second_audit::{any_index, engines, talia};
use super::*;

fn cell(limit: u8) -> String {
    format!(
        "pub state n: Int

init {{ n = 0 }}

pub action inc {{
  require n < 2
  assert ok {{ n <= {limit} }}
  next {{ n' = n + 1 }}
}}
"
    )
}

fn two(spec: &str) -> String {
    format!(
        "use cell

inst a = cell()

inst b = cell()

step {{
  choose {{
    a.inc
    b.inc
    next {{}}
  }}
}}

spec main {{{spec}}}
"
    )
}

const INDEXED: &str = "use cell

inst cs[i in 0..1] = cell()

step {
  choose {
    choose i in 0..1 { cs[i].inc }
    next {}
  }
}

spec main {}
";

const OUTER: &str = "use cell

inst b = cell()
";

const NESTED: &str = "use outer

inst os[i in 0..1] = outer()

inst p = outer()

step {
  choose {
    choose i in 0..1 { os[i].b.inc }
    p.b.inc
    next {}
  }
}

spec main {}
";

fn jobs(name: &str, files: &[(&str, &str)], arguments: &[&str]) -> Vec<(String, String)> {
    let engine = arguments[1];
    let jobs = run(&format!("asserts-{engine}-{name}"), files, arguments);
    jobs.iter()
        .map(|(property, result)| {
            let verdict = match result.actual.as_str() {
                "BoundedHolds" => "Holds",
                other => other,
            };
            if verdict == "Counterexample" {
                let call = format!("{}.inc", property.strip_suffix(".ok").unwrap());
                assert_eq!(
                    result.calls.last(),
                    Some(&call),
                    "{name} on {engine}: {jobs:?}"
                );
            }
            (any_index(property), verdict.to_string())
        })
        .collect()
}

fn pairs(expected: &[(&str, &str)]) -> Vec<(String, String)> {
    expected
        .iter()
        .map(|(name, verdict)| (name.to_string(), verdict.to_string()))
        .collect()
}

#[test]
fn a_spec_and_the_command_line_name_the_assert_of_an_instance() {
    let report = |name: &str, main: &str, limit: u8, more: &[&str]| {
        let cell = cell(limit);
        let files = [("main.tal", main), ("cell.tal", cell.as_str())];
        let mut arguments = vec!["--engine", "native", "--json"];
        arguments.extend(more);
        let output = talia(&format!("asserts-{name}"), &files, &arguments);
        let report: serde_json::Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|e| panic!("{name}: {e}: {}", String::from_utf8_lossy(&output.stderr)));
        (output.status.success(), report)
    };
    let names = |report: &serde_json::Value| {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|job| job["property"].as_str().unwrap().to_string())
            .collect::<Vec<_>>()
    };
    let (passed, good) = report("states", &two(""), 5, &[]);
    assert!(passed, "{good}");
    assert_eq!(names(&good), ["<structural>", "a.ok", "b.ok"], "{good}");
    for job in good["jobs"].as_array().unwrap() {
        assert_eq!(job["states"], 9, "{good}");
    }
    let spec = "\n  check a.ok\n  expect Counterexample for a.ok\n";
    let (passed, listed) = report("check", &two(spec), 0, &[]);
    assert_eq!(names(&listed), ["<structural>", "a.ok"], "{listed}");
    assert_eq!(listed["jobs"][1]["actual"], "Counterexample", "{listed}");
    assert_eq!(listed["jobs"][1]["matched"], true, "{listed}");
    assert!(passed, "{listed}");
    let (passed, one) = report("property", &two(""), 0, &["--property", "b.ok"]);
    let selected = one["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["reason"] != "not selected")
        .map(|job| {
            (
                job["property"].as_str().unwrap(),
                job["actual"].as_str().unwrap(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(selected, [("b.ok", "Counterexample")], "{one}");
    assert!(!passed, "{one}");
    let cell = cell(0);
    let files = [("main.tal", two("")), ("cell.tal", cell)];
    let files = [
        ("main.tal", files[0].1.as_str()),
        ("cell.tal", files[1].1.as_str()),
    ];
    let output = talia("asserts-unknown", &files, &["--property", "ok"]);
    let text = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{text}");
    assert!(
        text.contains("Valid property names: <structural>, a.ok, b.ok"),
        "{text}"
    );
}

#[test]
fn an_assert_with_the_name_of_an_invariant_is_a_duplicate_in_each_form() {
    let cell = format!("{}\ninvariant ok {{ n <= 5 }}\n", cell(0));
    let one = "use cell\n\ninst a = cell()\n\nstep {\n  choose {\n    a.inc\n    next {}\n  }\n}\n\nspec main {}\n";
    let outer = "use cell\n\ninst bs[j in 0..1] = cell()\n";
    let inside = "use outer\n\ninst p = outer()\n\nstep {\n  choose {\n    choose j in 0..1 { p.bs[j].inc }\n    next {}\n  }\n}\n\nspec main {}\n";
    let plain = two("");
    let forms: [(&str, Vec<(&str, &str)>, &str); 5] = [
        (
            "alone",
            vec![("main.tal", cell.as_str())],
            "main.tal:7:10: duplicate property name ok",
        ),
        (
            "one",
            vec![("main.tal", one), ("cell.tal", cell.as_str())],
            "main.tal::a]:7:10: duplicate property name a.ok",
        ),
        (
            "two",
            vec![("main.tal", plain.as_str()), ("cell.tal", cell.as_str())],
            "main.tal::a]:7:10: duplicate property name a.ok",
        ),
        (
            "indexed",
            vec![("main.tal", INDEXED), ("cell.tal", cell.as_str())],
            "main.tal::cs]:7:10: duplicate property name cs.ok",
        ),
        (
            "inside",
            vec![
                ("main.tal", inside),
                ("outer.tal", outer),
                ("cell.tal", cell.as_str()),
            ],
            "main.tal::p]::bs]:7:10: duplicate property name p.bs.ok",
        ),
    ];
    for (name, files, expected) in &forms {
        let output = talia(&format!("asserts-duplicate-{name}"), files, &[]);
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{name}: {text}");
        assert!(text.contains(expected), "{name}: {text}");
        assert!(!text.contains("__"), "{name}: {text}");
    }
}

#[test]
fn an_assert_name_with_two_underscores_that_a_user_wrote_is_an_error_at_its_place() {
    let entry = |name: &str| {
        format!(
            "use cell

state m: Int

init {{ m = 0 }}

action minc {{
  require m < 2
  assert {name} {{ m <= 5 }}
  next {{ m' = m + 1 }}
}}

inst a = cell()

step {{
  choose {{
    minc
    a.inc
    next {{}}
  }}
}}

spec main {{}}
"
        )
    };
    let cell = cell(0);
    let wrong = entry("a__ok");
    let files = [("main.tal", wrong.as_str()), ("cell.tal", cell.as_str())];
    let output = talia("user-underscores", &files, &["--engine", "native"]);
    let text = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(
        text.contains(
            "main.tal:9:10: user-declared name a__ok cannot contain `__`; it is reserved for generated names"
        ),
        "{text}"
    );
    assert!(!text.contains("duplicate property name"), "{text}");
    let own = entry("mine");
    let files = [("main.tal", own.as_str()), ("cell.tal", cell.as_str())];
    let arguments: &[&str] = &["--engine", "native", "--workers", "2"];
    let jobs = run("asserts-native-own-name", &files, arguments);
    let verdicts = jobs
        .iter()
        .map(|(property, result)| (property.clone(), result.actual.clone()))
        .collect::<Vec<_>>();
    assert_eq!(
        verdicts,
        pairs(&[("a.ok", "Counterexample"), ("mine", "Holds")])
    );
}

mod tool_tlc {
    use super::*;

    #[test]
    fn the_assert_of_an_instance_is_a_job_of_that_instance() {
        let test = "the_assert_of_an_instance_is_a_job_of_that_instance";
        let (good, bad) = (cell(5), cell(0));
        let plain = two("");
        for arguments in engines(test) {
            for (label, cell, verdict) in
                [("good", &good, "Holds"), ("bad", &bad, "Counterexample")]
            {
                let files = [("main.tal", plain.as_str()), ("cell.tal", cell.as_str())];
                assert_eq!(
                    jobs(&format!("two-{label}"), &files, arguments),
                    pairs(&[("a.ok", verdict), ("b.ok", verdict)])
                );
                let files = [("main.tal", INDEXED), ("cell.tal", cell.as_str())];
                let indexed = if label == "good" { "cs.ok" } else { "cs[*].ok" };
                assert_eq!(
                    jobs(&format!("indexed-{label}"), &files, arguments),
                    pairs(&[(indexed, verdict)])
                );
                let files = [
                    ("main.tal", NESTED),
                    ("outer.tal", OUTER),
                    ("cell.tal", cell.as_str()),
                ];
                let nested = if label == "good" {
                    "os.b.ok"
                } else {
                    "os[*].b.ok"
                };
                assert_eq!(
                    jobs(&format!("nested-{label}"), &files, arguments),
                    pairs(&[(nested, verdict), ("p.b.ok", verdict)])
                );
            }
        }
    }
}
