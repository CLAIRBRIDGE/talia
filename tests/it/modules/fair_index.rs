use super::temporal_reads::{error, run};
use crate::support;
use std::collections::BTreeMap;

const CELL: &str = "pub state n: Int

init { n = 0 }

pub action go {
  next { n' = 1 - n }
}
";

const PAIR: &str = "pub state a: Int

pub state b: Int

init {
  a = 0
  b = 0
}

pub action bump(v: Int) {
  require v in 0..1
  next {
    a' = if v == 0 { 1 - a } else { a }
    b' = if v == 1 { 1 - b } else { b }
  }
}
";

const OUTER: &str = "use cell

inst bs[j in 0..1] = cell()

inst b = cell()
";

fn spec(fair: &[&str]) -> String {
    if fair.is_empty() {
        return "spec main {}\n".into();
    }
    let lines: String = fair.iter().map(|line| format!("  {line}\n")).collect();
    format!("spec main {{\n{lines}}}\n")
}

fn cells(declarations: &str, fair: &[&str]) -> String {
    format!(
        "use cell

{declarations}inst cs[i in 0..1] = cell()

step {{
  choose i in 0..1 {{ cs[i].go }}
}}

temporal l0 {{ always {{ eventually {{ cs[0].n == 1 }} }} }}

temporal l1 {{ always {{ eventually {{ cs[1].n == 1 }} }} }}

{}",
        spec(fair)
    )
}

fn pairs(fair: &[&str]) -> String {
    format!(
        "use pair

inst cs[i in 0..1] = pair()

step {{
  choose i in 0..1 {{
    choose v in 0..1 {{ cs[i].bump(v) }}
  }}
}}

temporal a0 {{ always {{ eventually {{ cs[0].a == 1 }} }} }}

temporal b0 {{ always {{ eventually {{ cs[0].b == 1 }} }} }}

temporal a1 {{ always {{ eventually {{ cs[1].a == 1 }} }} }}

temporal b1 {{ always {{ eventually {{ cs[1].b == 1 }} }} }}

{}",
        spec(fair)
    )
}

fn nested(fair: &[&str]) -> String {
    format!(
        "use outer

inst os[i in 0..1] = outer()

step {{
  choose {{
    choose i in 0..1 {{
      choose j in 0..1 {{ os[i].bs[j].go }}
    }}
    choose i in 0..1 {{ os[i].b.go }}
  }}
}}

temporal p00 {{ always {{ eventually {{ os[0].bs[0].n == 1 }} }} }}

temporal p01 {{ always {{ eventually {{ os[0].bs[1].n == 1 }} }} }}

temporal p10 {{ always {{ eventually {{ os[1].bs[0].n == 1 }} }} }}

temporal p11 {{ always {{ eventually {{ os[1].bs[1].n == 1 }} }} }}

temporal q0 {{ always {{ eventually {{ os[0].b.n == 1 }} }} }}

temporal q1 {{ always {{ eventually {{ os[1].b.n == 1 }} }} }}

{}",
        spec(fair)
    )
}

const ONE: &str = "where the free name i means each index";
const TWO: &str = "where the free names i and j mean each combination of indexes";
const FREE: &str = "an index of a fair line with no call must be a free name";

fn one_index(index: &str, kind: &str) -> String {
    format!(
        "fair cs[{index}].go: {FREE} ({index} is {kind}); write fair cs[{index}].go() for the fairness of the one index {index}, or fair cs[i].go, {ONE}"
    )
}

fn refused(name: &str, files: &[(&str, &str)], place: &str, text: &str) {
    let name = format!("fair-index-{name}");
    let message = error(&name, files);
    assert!(
        message.contains(&format!("{place}: {text}")),
        "{name}: {message}"
    );
}

fn refused_cells(name: &str, declarations: &str, fair: &str, place: &str, text: &str) {
    let main = cells(declarations, &[fair]);
    refused(
        name,
        &[("main.tal", main.as_str()), ("cell.tal", CELL)],
        place,
        text,
    );
}

fn refused_nested(name: &str, fair: &str, place: &str, text: &str) {
    let main = nested(&[fair]);
    let files = [
        ("main.tal", main.as_str()),
        ("outer.tal", OUTER),
        ("cell.tal", CELL),
    ];
    refused(name, &files, place, text);
}

#[test]
fn a_fair_line_with_a_literal_index_is_refused() {
    for index in ["0", "1"] {
        refused_cells(
            &format!("literal-{index}"),
            "",
            &format!("fair cs[{index}].go"),
            "main.tal:14:11",
            &one_index(index, "a value"),
        );
    }
}

#[test]
fn a_fair_line_with_an_expression_at_the_index_is_refused() {
    for (name, index) in [("sum", "1 - 0"), ("absent", "7"), ("text", "\"a\"")] {
        refused_cells(
            name,
            "",
            &format!("fair cs[{index}].go"),
            "main.tal:14:11",
            &one_index(index, "a value"),
        );
    }
}

#[test]
fn a_fair_line_with_a_declared_name_at_the_index_is_refused() {
    let cases = [
        ("const", "const k = 1\n\n", "k", "main.tal:16:11"),
        (
            "state",
            "state k: Int\n\ninit { k = 1 }\n\n",
            "k",
            "main.tal:18:11",
        ),
        ("param", "param k: Int\n\n", "k", "main.tal:16:11"),
        ("instance", "", "cs", "main.tal:14:11"),
    ];
    for (name, declarations, index, place) in cases {
        refused_cells(
            name,
            declarations,
            &format!("fair cs[{index}].go"),
            place,
            &one_index(index, "a declared name"),
        );
    }
}

#[test]
fn a_strong_fair_line_with_a_literal_index_is_refused() {
    refused_cells(
        "strong",
        "",
        "strong fair cs[1].go",
        "main.tal:14:18",
        &one_index("1", "a value"),
    );
}

#[test]
fn a_fair_line_of_an_action_with_a_parameter_and_a_literal_index_is_refused() {
    let main = pairs(&["fair cs[1].bump"]);
    refused(
        "parameter",
        &[("main.tal", main.as_str()), ("pair.tal", PAIR)],
        "main.tal:20:11",
        &format!(
            "fair cs[1].bump: {FREE} (1 is a value); write fair cs[1].bump(v) with a value for v for the fairness of one instance, or fair cs[i].bump, {ONE}"
        ),
    );
}

#[test]
fn the_call_form_in_the_text_lists_the_parameters_of_a_nested_action() {
    let outer = "use pair\n\ninst bs[j in 0..1] = pair()\n";
    let main = "use outer

inst os[i in 0..1] = outer()

step {
  choose i in 0..1 {
    choose j in 0..1 {
      choose v in 0..1 { os[i].bs[j].bump(v) }
    }
  }
}

spec main {
  fair os[1].bs[1].bump
}
";
    refused(
        "nested-parameter",
        &[("main.tal", main), ("outer.tal", outer), ("pair.tal", PAIR)],
        "main.tal:14:11",
        &format!(
            "fair os[1].bs[1].bump: {FREE} (1 is a value); write fair os[1].bs[1].bump(v) with a value for v for the fairness of one instance, or fair os[i].bs[j].bump, {TWO}"
        ),
    );
}

#[test]
fn a_fair_line_with_a_literal_at_an_index_of_a_nested_path_is_refused() {
    let open = |name: &str| format!("with a value for {name} for the fairness of one instance");
    let cases = [
        (
            "outer",
            "os[1].bs[j].go",
            "main.tal:27:11",
            open("j"),
            "os[i].bs[j].go",
            TWO,
        ),
        (
            "inner",
            "os[i].bs[1].go",
            "main.tal:27:17",
            open("i"),
            "os[i].bs[j].go",
            TWO,
        ),
        (
            "both",
            "os[1].bs[1].go",
            "main.tal:27:11",
            "for the fairness of the one combination of indexes 1 and 1".to_string(),
            "os[i].bs[j].go",
            TWO,
        ),
        (
            "plain",
            "os[1].b.go",
            "main.tal:27:11",
            "for the fairness of the one index 1".to_string(),
            "os[i].b.go",
            ONE,
        ),
    ];
    for (name, target, place, call, written, meaning) in cases {
        refused_nested(
            &format!("nested-{name}"),
            &format!("fair {target}"),
            place,
            &format!(
                "fair {target}: {FREE} (1 is a value); write fair {target}() {call}, or fair {written}, {meaning}"
            ),
        );
    }
}

#[test]
fn a_fair_line_with_one_name_at_two_indices_is_refused() {
    refused_nested(
        "nested-same",
        "fair os[i].bs[i].go",
        "main.tal:27:17",
        &format!(
            "fair os[i].bs[i].go: the name i stands for two indexes, but each free name of a fair line with no call means each index on its own; write fair os[i].bs[i].go() with a value for i for the fairness of one instance, or fair os[i].bs[j].go, {TWO}"
        ),
    );
}

#[test]
fn a_fair_line_with_a_literal_index_in_a_loaded_file_is_refused() {
    let base = "use cell

inst cs[i in 0..1] = cell()

action both {
  choose i in 0..1 { cs[i].go }
}

temporal l0 { always { eventually { cs[0].n == 1 } } }

spec main {
  fair cs[1].go
}
";
    let files = [
        ("main.tal", "use base *\n\nstep { both }\n"),
        ("base.tal", base),
        ("cell.tal", CELL),
    ];
    refused(
        "loaded",
        &files,
        "base.tal:12:11",
        &one_index("1", "a value"),
    );
}

fn verdicts(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
    pairs
        .iter()
        .map(|(property, verdict)| (property.to_string(), verdict.to_string()))
        .collect()
}

fn pinned() -> Vec<(
    &'static str,
    Vec<(&'static str, String)>,
    BTreeMap<String, String>,
)> {
    let (holds, fails) = ("Holds", "Counterexample");
    let cell = |main: String| vec![("main.tal", main), ("cell.tal", CELL.to_string())];
    let pair = |main: String| vec![("main.tal", main), ("pair.tal", PAIR.to_string())];
    let outer = |main: String| {
        vec![
            ("main.tal", main),
            ("outer.tal", OUTER.to_string()),
            ("cell.tal", CELL.to_string()),
        ]
    };
    let all = |names: &[&'static str], verdict: &'static str| {
        verdicts(
            &names
                .iter()
                .map(|name| (*name, verdict))
                .collect::<Vec<_>>(),
        )
    };
    let nested_names = ["p00", "p01", "p10", "p11", "q0", "q1"];
    vec![
        ("none", cell(cells("", &[])), all(&["l0", "l1"], fails)),
        (
            "free",
            cell(cells("", &["fair cs[i].go"])),
            all(&["l0", "l1"], holds),
        ),
        (
            "other-name",
            cell(cells("", &["fair cs[(element)].go"])),
            all(&["l0", "l1"], holds),
        ),
        (
            "strong",
            cell(cells("", &["strong fair cs[i].go"])),
            all(&["l0", "l1"], holds),
        ),
        (
            "parameter",
            pair(pairs(&["fair cs[i].bump"])),
            all(&["a0", "b0", "a1", "b1"], holds),
        ),
        ("nested-none", outer(nested(&[])), all(&nested_names, fails)),
        (
            "nested",
            outer(nested(&["fair os[i].bs[j].go", "fair os[i].b.go"])),
            all(&nested_names, holds),
        ),
        (
            "nested-bs",
            outer(nested(&["fair os[i].bs[j].go"])),
            verdicts(&[
                ("p00", holds),
                ("p01", holds),
                ("p10", holds),
                ("p11", holds),
                ("q0", fails),
                ("q1", fails),
            ]),
        ),
        (
            "call-index",
            cell(cells("", &["fair cs[1].go()"])),
            verdicts(&[("l0", fails), ("l1", holds)]),
        ),
        (
            "call-argument",
            pair(pairs(&["fair cs[1].bump(0)"])),
            verdicts(&[("a0", fails), ("b0", fails), ("a1", holds), ("b1", fails)]),
        ),
        (
            "call-nested",
            outer(nested(&["fair os[1].bs[1].go()"])),
            verdicts(&[
                ("p00", fails),
                ("p01", fails),
                ("p10", fails),
                ("p11", holds),
                ("q0", fails),
                ("q1", fails),
            ]),
        ),
    ]
}

fn assert_pinned(arguments: &[&str]) {
    let engine = arguments[1];
    let mut wrong = Vec::new();
    for (name, files, want) in pinned() {
        let files: Vec<(&str, &str)> = files
            .iter()
            .map(|(file, text)| (*file, text.as_str()))
            .collect();
        let jobs = run(&format!("fair-index-{engine}-{name}"), &files, arguments);
        if jobs != want {
            wrong.push(format!("{name}: {jobs:?}, by hand {want:?}"));
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn the_free_name_form_and_the_form_with_arguments_keep_their_verdicts() {
    assert_pinned(&["--engine", "native", "--workers", "2"]);
}

#[test]
fn a_fair_line_with_arguments_and_a_free_name_is_an_unknown_name() {
    let main = cells("", &["fair cs[i].go()"]);
    refused(
        "call-free",
        &[("main.tal", main.as_str()), ("cell.tal", CELL)],
        "main.tal:14:11",
        "unknown name i",
    );
}

mod tool_tlc {
    use super::*;

    #[test]
    fn the_free_name_form_and_the_form_with_arguments_keep_their_verdicts_on_tlc() {
        let test = "the_free_name_form_and_the_form_with_arguments_keep_their_verdicts_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        let tlc = [
            "--engine",
            "tlc",
            "--workers",
            "2",
            "--memory-limit",
            "2667",
        ];
        assert_pinned(&tlc);
    }
}
