use super::*;
use std::time::Duration;
use talia::trace::{self, Actual};

const FUNCTIONS: &str = "\
use talia:functions { fold_set, fold_function, fold_function_on, sum_by, fold_list }
fn inc(total: Int, n: 0..1) -> Int { total + n }
fn small(n: 0..1) -> Int { n }
fn keep(n: 0..1) -> Bool { n == 0 }
fn capped(total: 0..2, n: Int) -> Int { total + n }
fn bounded(total: Int, n: Int) -> 0..2 { total + n }
fn pos(n: Int) -> Int
  requires n > 0
{ n }
fn positive(n: Int) -> Bool
  requires n > 0
{ n > 1 }
fn apply(op: fn(Int) -> Int, v: Int) -> Int { op(v) }
";

const RANGE: &str = "is outside its declared range";

pub(super) const FAILS: &[(&str, &str, &str, &str, &str)] = &[
    (
        "low",
        "state x: Int\ninit { x = fold_set({-1}, inc, 0) }",
        "init",
        "inc",
        "n",
    ),
    (
        "high",
        "state x: Int\ninit { x = fold_set({2}, inc, 0) }",
        "init",
        "inc",
        "n",
    ),
    (
        "accumulator",
        "state x: Int\ninit { x = fold_set({1, 2, 3}, capped, 0) }",
        "init",
        "capped",
        "total",
    ),
    (
        "result",
        "state x: Int\ninit { x = fold_set({1, 2}, bounded, 0) }",
        "fn bounded",
        "total + n",
        "bounded return value",
    ),
    (
        "function",
        "state x: Int\ninit { x = fold_function({1: 2}, inc, 0) }",
        "init",
        "inc",
        "n",
    ),
    (
        "function_on",
        "state x: Int\ninit { x = fold_function_on({1: 2}, {1}, inc, 0) }",
        "init",
        "inc",
        "n",
    ),
    (
        "sum_by",
        "state x: Int\ninit { x = sum_by({2}, small) }",
        "init",
        "small",
        "n",
    ),
    (
        "fold_list",
        "state x: Int\ninit { x = fold_list([2], inc, 0) }",
        "init",
        "inc",
        "n",
    ),
    (
        "list_filter",
        "state x: List(Int)\ninit { x = list.filter([2], keep) }",
        "init",
        "keep",
        "n",
    ),
    (
        "list_map",
        "state x: List(Int)\ninit { x = list.map([2], small) }",
        "init",
        "small",
        "n",
    ),
    (
        "set_filter",
        "state x: Set(Int)\ninit { x = set.filter({2}, keep) }",
        "init",
        "keep",
        "n",
    ),
    (
        "set_map",
        "state x: Set(Int)\ninit { x = set.map({2}, small) }",
        "init",
        "small",
        "n",
    ),
    (
        "from_keys",
        "state x: Map(Int, Int)\ninit { x = map.from_keys({2}, small) }",
        "init",
        "small",
        "n",
    ),
    (
        "all",
        "state x: Bool\ninit { x = all({2}, keep) }",
        "init",
        "keep",
        "n",
    ),
    (
        "any",
        "state x: Bool\ninit { x = any({2}, keep) }",
        "init",
        "keep",
        "n",
    ),
    (
        "through_function",
        "state x: Int\ninit { x = apply(small, 2) }",
        "init",
        "small",
        "n",
    ),
    (
        "requires_through_function",
        "state x: Int\ninit { x = apply(pos, 0) }",
        "init",
        "pos",
        "call to 'pos' violates requires",
    ),
    (
        "requires_list_filter",
        "state x: List(Int)\ninit { x = list.filter([0], positive) }",
        "init",
        "positive",
        "call to 'positive' violates requires",
    ),
];

pub(super) const HOLDS: &str = "state x: Int
init { x = 0 }
invariant fold { fold_set({0, 1}, inc, 0) == 1 }
invariant sum { sum_by({1}, small) == 1 }
invariant list_fold { fold_list([0], inc, 0) == 0 }
invariant function { fold_function({1: 1}, inc, 0) == 1 }
invariant function_on { fold_function_on({1: 1}, {1}, inc, 0) == 1 }
invariant accumulator { fold_set({1}, capped, 0) == 1 }
invariant result { fold_set({1}, bounded, 0) == 1 }
invariant filter { list.filter([0], keep) == [0] }
invariant map { list.map([1], small) == [1] }
invariant set_filter { set.filter({0}, keep) == {0} }
invariant set_map { set.map({1}, small) == {1} }
invariant from_keys { map.from_keys({1}, small) == {1: 1} }
invariant every { all({0}, keep) }
invariant through_function { apply(small, 1) == 1 }
invariant contract { apply(pos, 1) == 1 && list.filter([2], positive) == [2] }
";

pub(super) fn source(model: &str) -> String {
    format!("{FUNCTIONS}{model}\nstep {{ next {{}} }}\nspec main {{}}\n")
}

pub(super) fn expected(file: &str, model: &str, line: &str, text: &str, message: &str) -> String {
    let source = source(model);
    let (index, row) = source
        .lines()
        .enumerate()
        .find(|(_, row)| row.starts_with(line))
        .expect("the line of the place");
    let column = row.find(text).expect("the text of the place") + 1;
    let message = if message.starts_with("call to") {
        message.to_string()
    } else {
        format!("{message} {RANGE}")
    };
    format!("{file}.tal:{}:{column}: {message}", index + 1)
}

pub(super) fn compiled(file: &str, model: &str) -> (check::Checked, backend::Compilation) {
    let name = format!("{file}.tal");
    let provider = talia::modules::FileMapProvider::new(std::collections::BTreeMap::from([(
        name.clone(),
        source(model),
    )]))
    .unwrap();
    let project = talia::modules::load(&provider, &name).unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

pub(super) fn assert_report(name: &str, report: &trace::Report, expected: Option<&str>) {
    assert!(!report.jobs.is_empty(), "{name}");
    for job in &report.jobs {
        match expected {
            Some(expected) => {
                assert_eq!(job.actual, Actual::ToolError, "{name}: {job:#?}");
                let error = job.error.as_deref().unwrap_or_default();
                assert!(
                    error.contains(expected),
                    "{name}: {error}\nwanted {expected}"
                );
            }
            None => assert!(
                matches!(job.actual, Actual::Holds | Actual::BoundedHolds),
                "{name}: {job:#?}"
            ),
        }
    }
}

#[test]
fn callback_checks_fail_at_the_named_function_on_native_and_in_tla_text() {
    for (file, model, line, text, message) in FAILS {
        let expected = expected(file, model, line, text, message);
        let (checked, compilation) = compiled(file, model);
        assert!(
            compilation.artifacts.source.contains(&expected),
            "{file}: TLA text"
        );
        let report =
            talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert_report(file, &report, Some(&expected));
    }
    let (checked, compilation) = compiled("holds", HOLDS);
    let report = talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert_report("holds", &report, None);
}

#[test]
fn callback_checks_fail_at_the_named_function_on_z3() {
    if support::skip_without(
        "Z3",
        talia::symbolic::solver::discover().is_ok(),
        "callback_checks_on_z3",
    ) {
        return;
    }
    let run = |checked: &check::Checked, compilation: &backend::Compilation| {
        let jobs = &compilation.artifacts.jobs;
        let limit = talia::symbolic::DEFAULT_MEMORY_LIMIT_MB;
        let timeout = Duration::from_secs(120);
        talia::symbolic::check(&compilation.source, checked, jobs, 2, timeout, limit, None)
    };
    for (file, model, line, text, message) in FAILS {
        let expected = expected(file, model, line, text, message);
        let (checked, compilation) = compiled(file, model);
        assert_report(file, &run(&checked, &compilation), Some(&expected));
    }
    let (checked, compilation) = compiled("holds", HOLDS);
    assert_report("holds", &run(&checked, &compilation), None);
}

mod tool_tlc {
    use super::*;

    #[test]
    fn callback_checks_fail_at_the_named_function_on_tlc() {
        if support::skip_without(
            "Java/TLC",
            trace::discover().is_ok(),
            "callback_checks_on_tlc",
        ) {
            return;
        }
        let run = |checked: &check::Checked, compilation: &backend::Compilation| {
            let source = &compilation.source;
            trace::check(
                &compilation.artifacts,
                source,
                checked,
                Duration::from_secs(120),
                false,
            )
            .unwrap()
        };
        for (file, model, line, text, message) in FAILS {
            let expected = expected(file, model, line, text, message);
            let (checked, compilation) = compiled(file, model);
            assert_report(file, &run(&checked, &compilation), Some(&expected));
        }
        let (checked, compilation) = compiled("holds", HOLDS);
        assert_report("holds", &run(&checked, &compilation), None);
    }
}
