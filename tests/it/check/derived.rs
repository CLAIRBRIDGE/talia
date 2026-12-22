use serde_json::Value;
use std::{process::Command, time::Duration};
use talia::{backend, check, explore, parser, symbolic, trace::Actual};

const FIXTURE: &str = "tests/fixtures/derived.tal";

fn run(engine: &str, extra: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            FIXTURE,
            "--engine",
            engine,
            "--json",
            "--no-assumption-check",
        ])
        .args(extra)
        .output()
        .unwrap()
}

fn text(output: &std::process::Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
fn parser_checker_and_tla_emission_preserve_derived_definitions() {
    let source = std::fs::read_to_string(FIXTURE).unwrap();
    let parsed = parser::parse(FIXTURE, &source).unwrap();
    assert!(parsed.iter().any(|declaration| {
        declaration.name == "doubled"
            && matches!(declaration.kind, talia::ast::DeclKind::Derived(_))
    }));
    let checked = check::check(parsed).unwrap();
    assert_eq!(checked.types.show(checked.globals["doubled"]), "Int");
    assert_eq!(checked.types.show(checked.globals["can_advance"]), "Bool");
    let emitted = backend::emit(&checked, "Model").unwrap().source;
    assert!(
        emitted.contains("def_doubled == (v_count * 2)"),
        "{emitted}"
    );
    assert!(
        emitted.contains("def_can_advance == (v_count < 2)"),
        "{emitted}"
    );
}

#[test]
fn derived_errors_are_direct_and_located() {
    for (source, expected) in [
        (
            "derived total(value) = value\n",
            "derived declarations have no parameters; write a fn",
        ),
        (
            "fn total() {\n  derived value = 1\n  value\n}\n",
            "inside a block, use let",
        ),
        (
            "derived NotSnake = 1\nstate x: Int\ninit { x = 0 }\nstep { next {} }\n",
            "is not snake_case",
        ),
    ] {
        let error = match parser::parse("derived-error.tal", source).and_then(check::check) {
            Err(error) => error,
            Ok(_) => panic!("accepted {source}"),
        };
        assert!(error.message.contains(expected), "{error}");
    }

    let cycle = "state x: Int\nderived first = second + x\nderived second = first + 1\ninit { x = 0 }\nstep { next {} }\n";
    let error = match check::check(parser::parse("cycle.tal", cycle).unwrap()) {
        Err(error) => error,
        Ok(_) => panic!("accepted derived cycle"),
    };
    assert!(
        error
            .message
            .contains("derived cycle: first -> second -> first")
            || error
                .message
                .contains("derived cycle: second -> first -> second"),
        "{error}"
    );

    let assignment =
        "state x: Int\nderived doubled = x * 2\ninit { x = 0 }\nstep { next { doubled' = 2 } }\n";
    let error = match check::check(parser::parse("assignment.tal", assignment).unwrap()) {
        Err(error) => error,
        Ok(_) => panic!("accepted assignment to derived"),
    };
    assert!(error.message.contains("doubled is not state"), "{error}");
}

#[test]
fn native_derived_values_follow_each_state_in_graph_order() {
    let source = "state value: 0..2\nderived doubled = value * 2\ninit { value = 0 }\naction advance { require value < 2\n  next { value' = value + 1 } }\nstep { choose { advance\n  next {} } }\ninvariant current { doubled == value * 2 }\nspec main { expect Holds for current }\n";
    let checked = check::check(parser::parse("derived-cache.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert_eq!(
        native
            .jobs
            .iter()
            .find(|job| job.property == "current")
            .unwrap()
            .actual,
        Actual::Holds
    );
}

mod tool_tlc;
mod tool_z3;
