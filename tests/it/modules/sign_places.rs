use super::temporal_reads::{error, run};
use crate::support;

const MESSAGE: &str = "a step invariant cannot be read here";

const CELL: &str = "pub state n: Int

init { n = 0 }

pub action go {
  next { n' = if n == 3 { 0 } else { n + 1 } }
}

pub invariant up { n' > n }
";

const MAPPED_CELL: &str = "pub state n: Int

init { n = 0 }

pub action go {
  next { n' = if n == 3 { 0 } else { n + 1 } }
}

pub invariant up { n' > n }

step { go }
";

fn plain(lines: &str) -> String {
    format!(
        "use cell

inst a = cell()

inst b = cell()

step {{ b.go }}

invariant q {{ a.up }}

invariant nq {{ !a.up }}

invariant w {{
  let k = 1
  a.up && k == 1
}}

invariant s_neg {{ !q }}

invariant s_eq {{ q == False }}

invariant s_imp {{ q => False }}

reach far {{ b.n == 3 }}

{lines}"
    )
}

fn indexed(lines: &str) -> String {
    format!(
        "use cell

inst cs[i in 0..1] = cell()

step {{ cs[1].go }}

invariant qi {{ cs[0].up }}

reach far {{ cs[1].n == 3 }}

{lines}"
    )
}

fn mapped(lines: &str) -> String {
    format!(
        "use cell

state x: Int

state y: Int

init {{
  x = 0
  y = 0
}}

action tick {{
  next {{ y' = if y == 3 {{ 0 }} else {{ y + 1 }} }}
}}

inst a = cell() maps {{ n = x }}

inst b = cell() maps {{ n = y }}

step {{ tick }}

invariant qm {{ a.up }}

reach far {{ y == 3 }}

{lines}"
    )
}

fn constraint(value: &str) -> String {
    format!("spec main {{\n  action constraint {value}\n}}\n")
}

fn place(text: &str) -> (String, String) {
    let at = text.find('@').expect("a marker");
    let before = &text[..at];
    let line = before.matches('\n').count() + 1;
    let column = at - before.rfind('\n').map_or(0, |newline| newline + 1) + 1;
    (text.replacen('@', "", 1), format!("{line}:{column}"))
}

type Model = fn(&str) -> String;

fn assert_constraints(arguments: &[&str]) {
    let engine = arguments[1];
    let cases: [(&str, Model, &str, &str, &str); 10] = [
        ("neg", plain, CELL, "!a.up", "Witness"),
        ("negq", plain, CELL, "!q", "Witness"),
        ("eq", plain, CELL, "a.up == False", "Witness"),
        ("imp", plain, CELL, "a.up => False", "Witness"),
        ("twin", plain, CELL, "nq", "Witness"),
        ("moves", plain, CELL, "!b.up", "Unreachable"),
        ("indexed", indexed, CELL, "!cs[0].up", "Witness"),
        ("indexed-q", indexed, CELL, "!qi", "Witness"),
        (
            "all",
            indexed,
            CELL,
            "all i in 0..0 { !cs[i].up }",
            "Witness",
        ),
        ("mapped", mapped, MAPPED_CELL, "!a.up", "Witness"),
    ];
    let mut wrong = Vec::new();
    for (name, model, cell, value, far) in cases {
        let main = model(&constraint(value));
        let files = [("main.tal", main.as_str()), ("cell.tal", cell)];
        let jobs = run(&format!("signplace-{engine}-{name}"), &files, arguments);
        let mut want = vec![("far", far)];
        if main.contains("invariant s_neg") {
            want.extend([("s_neg", "Holds"), ("s_eq", "Holds"), ("s_imp", "Holds")]);
        }
        for (property, verdict) in want {
            if jobs.get(property).map(String::as_str) != Some(verdict) {
                wrong.push(format!("{name}: {property} is not {verdict}: {jobs:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn an_action_constraint_reads_a_step_of_an_instance_as_an_invariant_does_on_native() {
    assert_constraints(&["--engine", "native", "--workers", "2"]);
}

#[test]
fn a_read_at_a_place_with_no_sign_in_an_invariant_of_the_owner_is_a_compile_error() {
    let cases: [(&str, Model, &str, &str); 12] = [
        (
            "condition",
            plain,
            CELL,
            "{ if @q { False } else { True } }",
        ),
        (
            "condition-pos",
            plain,
            CELL,
            "{ if @q { True } else { False } }",
        ),
        (
            "condition-name",
            plain,
            CELL,
            "{ if @a.up { False } else { True } }",
        ),
        ("member", plain, CELL, "{ @q in {False} }"),
        ("let", plain, CELL, "{\n  let x = @q\n  !x\n}"),
        ("domain", plain, CELL, "{ all k in {@q} { !k } }"),
        (
            "case",
            plain,
            CELL,
            "{\n  case @q {\n    True  -> False\n    False -> True\n  }\n}",
        ),
        ("tuple", plain, CELL, "{ (@q, 1) == (False, 1) }"),
        ("number", plain, CELL, "{ (if @q { 1 } else { 0 }) == 0 }"),
        ("formula-let", plain, CELL, "{ !@w }"),
        (
            "index",
            indexed,
            CELL,
            "{ !cs[if @qi { 0 } else { 1 }].up }",
        ),
        (
            "mapped",
            mapped,
            MAPPED_CELL,
            "{ if @qm { False } else { True } }",
        ),
    ];
    for (name, model, cell, body) in cases {
        let (main, at) = place(&model(&format!("invariant bad {body}\n")));
        let files = [("main.tal", main.as_str()), ("cell.tal", cell)];
        let text = error(&format!("signplace-invariant-{name}"), &files);
        assert!(
            text.contains(MESSAGE) && text.contains(&format!("main.tal:{at}:")),
            "{name}: {text}"
        );
    }
}

#[test]
fn a_read_at_a_place_with_no_sign_in_an_invariant_of_a_module_is_a_compile_error() {
    let (outer, at) = place(
        "use cell

pub state x: Int

init { x = 0 }

inst c = cell()

pub action tick {
  next { x' = 1 - x }
}

invariant qc { c.up }

invariant bad { if @qc { False } else { True } }
",
    );
    let main = "use outer

inst o = outer()

step { o.tick }
";
    let files = [
        ("main.tal", main),
        ("outer.tal", &outer),
        ("cell.tal", CELL),
    ];
    let text = error("signplace-invariant-module", &files);
    assert!(
        text.contains(MESSAGE)
            && text.contains("outer.tal[")
            && text.contains(&format!("main.tal::o]:{at}:")),
        "{text}"
    );
}

#[test]
fn a_read_at_a_place_with_no_sign_in_an_action_constraint_is_a_compile_error() {
    let cases: [(&str, Model, &str, &str); 5] = [
        ("condition", plain, CELL, "if @q { False } else { True }"),
        ("tuple", plain, CELL, "(@q, 1) == (False, 1)"),
        ("member", plain, CELL, "@a.up in {False}"),
        ("index", indexed, CELL, "!cs[if @qi { 0 } else { 1 }].up"),
        (
            "mapped",
            mapped,
            MAPPED_CELL,
            "if @qm { False } else { True }",
        ),
    ];
    for (name, model, cell, value) in cases {
        let (main, at) = place(&model(&constraint(value)));
        let files = [("main.tal", main.as_str()), ("cell.tal", cell)];
        let text = error(&format!("signplace-constraint-{name}"), &files);
        assert!(
            text.contains(MESSAGE) && text.contains(&format!("main.tal:{at}:")),
            "{name}: {text}"
        );
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn an_action_constraint_reads_a_step_of_an_instance_as_an_invariant_does_on_tlc() {
        let test = "an_action_constraint_reads_a_step_of_an_instance_as_an_invariant_does_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        assert_constraints(&[
            "--engine",
            "tlc",
            "--workers",
            "2",
            "--memory-limit",
            "2667",
        ]);
    }
}
