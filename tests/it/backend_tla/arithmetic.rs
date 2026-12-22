use crate::support;

use std::{collections::BTreeMap, time::Duration};
use talia::{backend, check, explore, format, modules, parser, symbolic, trace};

const MODEL: &str = r#"const no_violations: Set(Int) = {}
state count: 0..2
state cache[{1}]: Map(Int, Int)

init {
  count = 0
  cache = {1: {2: 0, 3: 0}}
}

action advance {
  require count < 2
  next {
    count'       = count + 1
    cache'[1][2] = cache[1][2] + 1
    cache'[1][3] = abs(-count)
  }
}

step {
  choose {
    advance
    next {}
  }
}

invariant division {
  -7 // 3 == -3 && int.div(-7, 3) == div(-7, 3)
}

invariant modulo {
  -7 % 3 == 2
}

invariant power {
  2 ^ 3 ^ 2 == 512 && -2 ^ 2 == -4 &&
  int.pow(3, 2) == pow(3, 2)
}

invariant absolute {
  int.abs(-4) == abs(-4)
}

invariant list_domain {
  all value in [-2, 0, 3] { abs(value) >= 0 }
}

invariant nested_writes {
  cache[1][2] == count
}

spec main {}
"#;

fn compile(source: &str) -> (check::Checked, backend::Compilation) {
    let checked = check::check(parser::parse("arithmetic.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

#[test]
fn arithmetic_nested_writes_list_domains_and_const_annotations_run_natively() {
    assert_eq!(
        format::format_checked("arithmetic.tal", MODEL).unwrap(),
        MODEL
    );
    let (checked, compilation) = compile(MODEL);
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::Holds),
        "{report:#?}"
    );
    assert!(
        report.jobs.iter().all(|job| job.states == Some(3)),
        "{report:#?}"
    );
    assert!(
        compilation.artifacts.source.contains("EXCEPT ![1][2] ="),
        "{}",
        compilation.artifacts.source
    );
}

#[test]
fn nested_writes_accept_action_parameters_at_every_key() {
    let source = r#"state cache[{1, 2}]: Map(Int, Int)

init {
  cache = {1: {1: 0, 2: 0}, 2: {1: 0, 2: 0}}
}

action mark(p: Int, q: Int) {
  require cache[p][q] == 0
  next { cache'[p][q] = 1 }
}

step {
  choose {
    choose p in {1, 2} {
      choose q in {1, 2} {
        mark(p, q)
      }
    }
    next {}
  }
}

invariant bounded {
  all p in {1, 2} { cache[p][p] <= 1 }
}

spec main {}
"#;
    let (checked, compilation) = compile(source);
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::Holds && job.states == Some(16)),
        "{report:#?}"
    );
}

#[test]
fn partial_arithmetic_errors_are_located() {
    let declarations = parser::parse("typed-const.tal", "const values: Set(Int) = 1\n").unwrap();
    let error = match check::check(declarations) {
        Ok(_) => panic!("mismatched const annotation unexpectedly checked"),
        Err(error) => error,
    };
    assert!(error.message.contains("incompatible types"), "{error}");

    for (expression, message) in [
        ("1 // 0", "division requires a positive divisor"),
        ("1 // -1", "division requires a positive divisor"),
        ("2 ^ -1", "power requires a non-negative exponent"),
        ("0 ^ 0", "0 ^ 0 is undefined"),
    ] {
        let source = format!(
            "state value: Int\ninit {{ value = {expression} }}\nstep {{ next {{}} }}\nspec main {{}}\n"
        );
        let (checked, compilation) = compile(&source);
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert_eq!(
            report.jobs[0].actual,
            trace::Actual::ToolError,
            "{report:#?}"
        );
        let error = report.jobs[0].error.as_deref().unwrap();
        assert!(error.contains("arithmetic.tal:2:16"), "{error}");
        assert!(error.contains(message), "{error}");
    }
}

fn zero_power_source() -> &'static str {
    "state value: Int\ninit { value = 0 ^ 0 }\nstep { next {} }\nspec main {}\n"
}

#[test]
fn apalache_emits_runtime_flags_for_state_dependent_partial_operations() {
    let source = "state base: 0..1\ninit { base = 0 }\nstep { next {} }\ninvariant power { base ^ 0 == 1 }\nspec main {}\n";
    let checked = check::check(parser::parse("dynamic-zero-power.tal", source).unwrap()).unwrap();
    let compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    assert!(!compilation.artifacts.runtime_checks.is_empty());
    let check = compilation
        .artifacts
        .runtime_checks
        .iter()
        .find(|check| check.message.contains("0 ^ 0 is undefined"))
        .unwrap();
    assert!(compilation.artifacts.source.contains(&check.flag));
    assert!(compilation.artifacts.source.contains(&check.invariant));
    let power = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "power")
        .unwrap();
    assert!(power.config.contains(&check.invariant));
}

#[test]
fn obsolete_and_fractional_division_are_located() {
    let slash = parser::parse("slash.tal", "const value = 7 / 2\n").unwrap_err();
    assert_eq!(
        slash.message,
        "Talia has no `/`; write `a // b` for division that rounds down"
    );
    assert_eq!((slash.span.line, slash.span.column), (1, 17));

    let old = parser::parse("div.tal", "const value = 7 div 2\n").unwrap_err();
    assert!(!old.message.is_empty());
}

mod tool_apalache;
mod tool_tlc;
mod tool_z3;
