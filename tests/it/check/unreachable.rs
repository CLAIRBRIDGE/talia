use std::process::Command;
use talia::{check, parser};

const MODELS: &str = "tests/fixtures/unreachable";

const REACHED: &[&str] = &[
    "reached_int",
    "reached_bool",
    "reached_enum",
    "reached_record",
    "reached_option",
    "reached_set",
    "reached_list",
    "reached_map",
    "reached_fn",
    "reached_generic",
    "reached_init",
    "reached_step",
    "reached_requires",
    "reached_derived",
    "reached_arg_unread",
    "reached_temporal",
    "reached_view",
];

const UNREACHED: &[(&str, &str)] = &[
    ("<structural>", "Holds"),
    ("orskip", "Holds"),
    ("andskip", "Counterexample"),
    ("impskip", "Holds"),
    ("intplace", "Holds"),
    ("enumplace", "Holds"),
    ("recordplace", "Holds"),
    ("optionplace", "Holds"),
    ("setplace", "Holds"),
    ("listplace", "Holds"),
    ("mapplace", "Holds"),
    ("fnskip", "Holds"),
    ("genericplace", "Holds"),
];

fn path(file: &str) -> String {
    format!("{MODELS}/{file}.tal")
}

fn located_error(file: &str) -> String {
    let source = std::fs::read_to_string(path(file)).unwrap();
    let (line, text) = source
        .lines()
        .enumerate()
        .find(|(_, text)| text.contains("unreachable(\"") && !text.starts_with('#'))
        .unwrap();
    let column = text.find("unreachable(\"").unwrap() + 1;
    let message = text[column + 12..].split('"').next().unwrap();
    format!(
        "{}:{}:{column}: reached unreachable: {message}",
        path(file),
        line + 1
    )
}

fn report(file: &str, arguments: &[&str]) -> serde_json::Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(path(file))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{file}: {error}: {}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn job<'a>(report: &'a serde_json::Value, name: &str) -> &'a serde_json::Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == name)
        .unwrap_or_else(|| panic!("no job {name}: {report}"))
}

fn stops(report: &serde_json::Value, file: &str) -> bool {
    let error = located_error(file);
    report["jobs"].as_array().unwrap().iter().any(|job| {
        job["actual"] == "ToolError"
            && job["error"]
                .as_str()
                .is_some_and(|text| text.ends_with(&error))
    })
}

fn reached_wrong(arguments: &[&str], skip: &[&str]) -> Vec<String> {
    REACHED
        .iter()
        .filter(|file| !skip.contains(file))
        .filter_map(|file| {
            let report = report(file, arguments);
            (!stops(&report, file)).then(|| format!("{file}: {report}"))
        })
        .collect()
}

fn unreached_wrong(arguments: &[&str], holds: &str) -> Vec<String> {
    let report = report("unreached", arguments);
    UNREACHED
        .iter()
        .filter_map(|(name, verdict)| {
            let verdict = if *verdict == "Holds" { holds } else { verdict };
            let actual = &job(&report, name)["actual"];
            (actual != verdict).then(|| format!("{name}: {actual}, not {verdict}"))
        })
        .collect()
}

#[test]
fn a_reached_unreachable_is_a_located_error_on_native() {
    let wrong = reached_wrong(&["--engine", "native", "--workers", "1"], &[]);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn an_unreached_unreachable_changes_no_verdict_on_native() {
    let wrong = unreached_wrong(&["--engine", "native", "--workers", "1"], "Holds");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let report = report("unreached_requires", &["--engine", "native"]);
    assert_eq!(job(&report, "requiresok")["actual"], "Holds", "{report}");
}

fn compile_error(source: &str) -> String {
    let declarations = match parser::parse("model.tal", source) {
        Ok(declarations) => declarations,
        Err(error) => return error.to_string(),
    };
    match check::check(declarations) {
        Ok(_) => String::from("no error"),
        Err(error) => error.to_string(),
    }
}

#[test]
fn unreachable_needs_one_text_and_a_typed_place() {
    let model = |body: &str| {
        format!(
            "state n: Int\ninit {{ n = 0 }}\nstep {{ next {{}} }}\ninvariant p {{ {body} }}\nspec main {{}}\n"
        )
    };
    let form = "write unreachable(\"text\"), with the text as one string literal";
    for (body, text) in [
        (
            "n < 2 || unreachable",
            format!("model.tal:4:24: unreachable needs its text: {form}"),
        ),
        (
            "n < 2 || unreachable()",
            format!("model.tal:4:24: unreachable needs its text: {form}"),
        ),
        (
            "n < 2 || unreachable(n)",
            format!("model.tal:4:36: the text of unreachable is no string literal: {form}"),
        ),
        (
            "n < 2 || unreachable(\"a\", \"b\")",
            format!("model.tal:4:41: unreachable takes one text: {form}"),
        ),
        (
            "\n  let v = unreachable(\"x\")\n  n >= 0\n",
            "model.tal:5:11: unreachable takes the type of its place, and the type here is not known; use it where a type is fixed, such as a state value, a fn result or an operand of a typed value".into(),
        ),
    ] {
        let error = compile_error(&model(body));
        assert!(error.contains(&text), "{body}: {error}");
    }
    let reserved = compile_error(
        "state unreachable: Int\ninit { unreachable = 0 }\nstep { next {} }\nspec main {}\n",
    );
    assert!(reserved.contains("`unreachable`"), "{reserved}");
    let typed = compile_error(&model(
        "(if n < 2 { n } else { unreachable(\"two\") }) >= 0",
    ));
    assert_eq!(typed, "no error");
}

mod tool_apalache;
mod tool_tlc;
mod tool_z3;
