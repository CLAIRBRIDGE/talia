use super::*;

pub(super) const FOLDER: &str = "tests/fixtures/view-safety/gaps";

pub(super) const GAPS: [(&str, &str, &str, bool); 29] = [
    (
        "derived_guard",
        "derived hy = y",
        "derived hy = x + 1",
        true,
    ),
    ("derived_property", "derived hy = y", "derived hy = x", true),
    (
        "derived_constraint",
        "derived ok = y != 0 || x < 1",
        "derived ok = x < 3",
        true,
    ),
    ("fn_guard", "{ y == k }", "{ x + 1 == k }", true),
    ("fn_property", "{ y == k }", "{ x == k }", true),
    ("index_read", "m[y]", "m[x + 1]", true),
    ("enabled_property", "require y == 1", "require x == 1", true),
    ("prime_property", "y' == 0", "x' == 1", true),
    ("let_guard", "let seen = y", "let seen = x + 1", true),
    ("choose_set", "{y} - {0}", "{x + 1}", true),
    ("call_argument", "go(y)", "go(x + 1)", true),
    ("lambda_guard", "k == y", "k == x + 1", true),
    ("case_guard", "True  -> y == 1", "True  -> x == 0", true),
    ("temporal_body", "y == 0", "x == 0", true),
    ("instance_property", "c.val == 0", "x == 0", true),
    ("instance_guard", "c.val == 1", "x == 0", true),
    (
        "instance_check",
        "check c.val_zero",
        "check stays_zero",
        true,
    ),
    ("instance_write", "c.val' = 1", "x' = 1", true),
    (
        "instance_action_write",
        "invariant cell_zero { c.val == 0 }",
        "invariant cell_zero { x == 0 }",
        true,
    ),
    ("instance_write_liveness", "c.val' = 1", "x' = x", true),
    ("index_write", "next { h'[0] = 1 }", "next { x' = 0 }", true),
    ("update_write", "h' = 1", "x' = 0", true),
    (
        "constant_read",
        "choose k in 0..1 {\n    h = k\n  }",
        "h = 0",
        true,
    ),
    ("action_frame", "    y' = 1\n", "", true),
    ("step_change", "next { y' = 0 }", "next { x' = 0 }", true),
    (
        "step_change_by_name",
        "next { y' = 0 }",
        "next { x' = 0 }",
        true,
    ),
    ("action_constraint_frame", "    y' = 0\n", "", true),
    (
        "fair_on_written",
        "next { y' = 1 }",
        "next { x' = x }",
        true,
    ),
    (
        "fair_on_guard",
        "require x == 0 && y == 0",
        "require x == 0",
        true,
    ),
];

type Verdicts = BTreeMap<(String, String), String>;

fn judge(file: &str, text: &str) -> Result<(check::SpecView, Verdicts, Verdicts), String> {
    let checked = load(file, Some(text))?;
    let view = spec_view(&checked, "main");
    let with = verdicts(&run(&checked, "main"));
    let name = checked.names.display(&view.view).to_string();
    let model = load(file, Some(&without_view(text, &name)))?;
    let without = verdicts(&run(&model, "main"));
    Ok((view, with, without))
}

fn state(view: &check::SpecView) -> String {
    match view.first_reason() {
        None => "proved safe".into(),
        Some(reason) => format!(
            "not proved safe: {} (line {})",
            reason.text, reason.span.line
        ),
    }
}

#[test]
fn view_rule_sees_each_hidden_read_and_write() {
    let (mut unsafe_count, mut twins_proved) = (0, 0);
    let (mut faults, mut problems) = (Vec::new(), Vec::new());
    for (name, from, to, twin_proved) in GAPS {
        let file = format!("{FOLDER}/{name}.tal");
        let text = source(&file);
        assert_eq!(
            text.matches(from).count(),
            1,
            "{file}: `{from}` must occur once"
        );
        match judge(&file, &text) {
            Err(error) => problems.push(format!("{file}: {error}")),
            Ok((view, with, without)) => {
                println!(
                    "gap {name}: {}\n  with view: {with:?}\n  without:   {without:?}",
                    state(&view)
                );
                if with == without {
                    problems.push(format!("{file}: the view changes no verdict"));
                } else if view.proved_safe() {
                    faults.push(format!(
                        "WRONG VERDICT: {file} is proved safe and the view changes a verdict"
                    ));
                }
                unsafe_count += 1;
            }
        }
        let twin = text.replacen(from, to, 1);
        match judge(&file, &twin) {
            Err(error) => problems.push(format!("{file} twin: {error}")),
            Ok((view, with, without)) => {
                println!(
                    "gap {name} twin: {}\n  with view: {with:?}\n  without:   {without:?}",
                    state(&view)
                );
                if with != without {
                    problems.push(format!("{file} twin: the view changes a verdict"));
                }
                if view.proved_safe() != twin_proved {
                    problems.push(format!("{file} twin: {}", state(&view)));
                }
                twins_proved += usize::from(view.proved_safe());
            }
        }
    }
    println!(
        "gaps: {unsafe_count} unsafe models, {} proved safe; {twins_proved} of {} twins proved safe",
        faults.len(),
        GAPS.len()
    );
    faults.extend(problems);
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}

#[test]
fn view_rule_refuses_hidden_types_that_can_fail() {
    for name in ["type_range", "type_domain"] {
        let file = format!("{FOLDER}/{name}.tal");
        let (view, with, without) = judge(&file, &source(&file)).unwrap();
        println!(
            "type {name}: {}\n  with view: {with:?}\n  without:   {without:?}",
            state(&view)
        );
        assert!(!view.proved_safe(), "{file}: {view:?}");
        assert_eq!(with, without, "{file}: the view changes a verdict");
    }
}
