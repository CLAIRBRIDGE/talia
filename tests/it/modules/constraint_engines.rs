use super::constraint_check::{NATIVE, Run, SMALL, cell, entry, jobs, messages, run, text};

const FLAG: &str = "--instance-constraints";

fn not_tested(engine: &str, label: &str) -> String {
    format!(
        "{engine} did not test the constraint small of cell.tal (spec main) on instance {label}. A result of cell.tal alone holds for {label} only if {label} keeps it.\nTo test it, add --instance-constraints to this command, or use --engine native."
    )
}

fn statuses(run: &Run) -> Vec<String> {
    run.json["warnings"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|warning| warning["kind"] == "instance_constraint")
        .map(|warning| warning["status"].as_str().unwrap_or("none").to_string())
        .collect()
}

fn clauses(run: &Run) -> Vec<String> {
    run.json["clauses"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|line| line.as_str().unwrap().to_string())
        .collect()
}

fn trace_changes(run: &Run) -> Vec<serde_json::Value> {
    run.json["warnings"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|warning| warning["kind"] == "instance_constraint")
        .flat_map(|warning| {
            warning["trace"]["steps"]
                .as_array()
                .cloned()
                .unwrap_or_default()
        })
        .map(|step| step["changes"].clone())
        .collect()
}

fn with(arguments: &[&str], more: &[&'static str]) -> Vec<String> {
    arguments
        .iter()
        .chain(more)
        .map(|argument| argument.to_string())
        .collect()
}

fn strs(arguments: &[String]) -> Vec<&str> {
    arguments.iter().map(String::as_str).collect()
}

fn default_warns(name: &str, engine: &str, arguments: &[&str]) {
    let constrained = cell(SMALL, "  constraint small\n");
    let control = cell(SMALL, "");
    for limit in [5, 2] {
        let main = entry(limit);
        let case = format!("{name}-default-{limit}");
        let files = [
            ("main.tal", main.as_str()),
            ("cell.tal", constrained.as_str()),
        ];
        let result = run(&case, &files, arguments);
        let twin = run(
            &format!("{case}-control"),
            &[("main.tal", main.as_str()), ("cell.tal", control.as_str())],
            arguments,
        );
        assert_eq!(
            messages(&result),
            [not_tested(engine, "a")],
            "{case}: {}",
            result.json
        );
        assert_eq!(statuses(&result), ["not_tested"], "{case}");
        assert!(result.json["warnings"][0].get("trace").is_none(), "{case}");
        assert!(messages(&twin).is_empty(), "{case}: {}", twin.json);
        assert!(!jobs(&result).is_empty(), "{case}: {}", result.json);
        assert_eq!(jobs(&result), jobs(&twin), "{case}");
        assert_eq!(result.code, twin.code, "{case}");
    }
}

fn bounded_flag(name: &str, engine: &str, arguments: &[&str]) {
    let constrained = cell(SMALL, "  constraint small\n");
    let broken = entry(5);
    let files = [
        ("main.tal", broken.as_str()),
        ("cell.tal", constrained.as_str()),
    ];
    let native = run(&format!("{name}-native"), &files, &NATIVE);
    for (length, breaks) in [("4", true), ("2", false)] {
        let owned = with(arguments, &["--length", length]);
        let plain = strs(&owned);
        let flagged = [plain.clone(), vec![FLAG]].concat();
        let case = format!("{name}-length-{length}");
        let result = run(&case, &files, &flagged);
        let without = run(&format!("{case}-plain"), &files, &plain);
        if breaks {
            assert_eq!(
                messages(&result),
                messages(&native),
                "{case}: {}",
                result.json
            );
            assert_eq!(statuses(&result), ["broken"], "{case}");
            assert_eq!(trace_changes(&result), trace_changes(&native), "{case}");
            assert!(clauses(&result).is_empty(), "{case}: {}", result.json);
        } else {
            assert!(messages(&result).is_empty(), "{case}: {}", result.json);
            let line = format!(
                "{engine}: no break of the constraint small of cell.tal (spec main) on instance a up to length 2"
            );
            assert_eq!(clauses(&result), [line], "{case}");
            assert!(!clauses(&result)[0].contains("hold"), "{case}");
        }
        assert_eq!(jobs(&result), jobs(&without), "{case}");
        assert_eq!(result.code, without.code, "{case}");
    }
}

#[test]
fn the_flag_changes_nothing_on_native() {
    let constrained = cell(SMALL, "  constraint small\n");
    for limit in [5, 2] {
        let main = entry(limit);
        let files = [
            ("main.tal", main.as_str()),
            ("cell.tal", constrained.as_str()),
        ];
        let flagged = with(&NATIVE, &[FLAG]);
        let name = format!("native-flag-{limit}");
        let result = run(&name, &files, &strs(&flagged));
        let plain = run(&name, &files, &NATIVE);
        assert_eq!(result.json, plain.json, "{limit}");
        assert_eq!(result.code, plain.code, "{limit}");
    }
}

mod tool_tlc {
    use super::*;

    const TLC: [&str; 6] = [
        "--engine",
        "tlc",
        "--workers",
        "1",
        "--memory-limit",
        "3000",
    ];

    fn skip(test: &str) -> bool {
        crate::support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
    }

    #[test]
    fn tlc_warns_by_default_that_it_did_not_test_the_constraint() {
        if skip("tlc_warns_by_default_that_it_did_not_test_the_constraint") {
            return;
        }
        default_warns("tlc", "TLC", &TLC);
        default_warns(
            "parity",
            "TLC",
            &["--engine", "parity", "--memory-limit", "3000"],
        );
    }

    #[test]
    fn tlc_tests_the_constraint_with_the_flag() {
        if skip("tlc_tests_the_constraint_with_the_flag") {
            return;
        }
        let constrained = cell(SMALL, "  constraint small\n");
        let flagged = with(&TLC, &[FLAG]);
        for (limit, breaks) in [(5, true), (2, false)] {
            let main = entry(limit);
            let files = [
                ("main.tal", main.as_str()),
                ("cell.tal", constrained.as_str()),
            ];
            let case = format!("tlc-flag-{limit}");
            let result = run(&case, &files, &strs(&flagged));
            let plain = run(&format!("{case}-plain"), &files, &TLC);
            let native = run(&format!("{case}-native"), &files, &NATIVE);
            assert_eq!(
                messages(&result),
                messages(&native),
                "{case}: {}",
                result.json
            );
            assert_eq!(trace_changes(&result), trace_changes(&native), "{case}");
            if breaks {
                let expected = [text("a reaches a.n = 3, which the constraint small", "a")];
                assert_eq!(messages(&result), expected, "{case}");
                assert_eq!(statuses(&result), ["broken"], "{case}");
                assert_eq!(trace_changes(&result).len(), 4, "{case}: {}", result.json);
            } else {
                let line =
                    "TLC: no break of the constraint small of cell.tal (spec main) on instance a";
                assert_eq!(clauses(&result), [line], "{case}: {}", result.json);
            }
            assert_eq!(jobs(&result), jobs(&plain), "{case}");
            assert_eq!(result.code, plain.code, "{case}");
        }
    }

    #[test]
    fn tlc_names_the_index_the_path_and_the_step_as_native() {
        if skip("tlc_names_the_index_the_path_and_the_step_as_native") {
            return;
        }
        let constrained = cell(SMALL, "  constraint small\n");
        let action = cell(SMALL, "  action constraint n' <= 2\n");
        let indexed = "use cell\n\ninst cs[i in 0..1] = cell()\n\naction go0 {\n  require cs[0].n < 2\n  cs[0].inc\n}\n\naction go1 {\n  require cs[1].n < 5\n  cs[1].inc\n}\n\nstep {\n  choose {\n    go0\n    go1\n  }\n}\n\nspec main {\n  allow Deadlock\n}\n";
        let outer =
            "use cell\n\ninst c = cell()\n\npub action go {\n  require c.n < 5\n  c.inc\n}\n";
        let nested =
            "use outer\n\ninst o = outer()\n\nstep { o.go }\n\nspec main {\n  allow Deadlock\n}\n";
        let broken = entry(5);
        let cases = [
            (
                "indexed",
                vec![("main.tal", indexed), ("cell.tal", constrained.as_str())],
                text(
                    "cs[1] reaches cs.n[1] = 3, which the constraint small",
                    "cs[1]",
                ),
            ),
            (
                "nested",
                vec![
                    ("main.tal", nested),
                    ("outer.tal", outer),
                    ("cell.tal", constrained.as_str()),
                ],
                text("o.c reaches o.c.n = 3, which the constraint small", "o.c"),
            ),
            (
                "action",
                vec![("main.tal", broken.as_str()), ("cell.tal", action.as_str())],
                text(
                    "a takes a step to a.n = 3 that the action constraint n' <= 2",
                    "a",
                ),
            ),
        ];
        let flagged = with(&TLC, &[FLAG]);
        for (name, files, expected) in cases {
            let case = format!("tlc-{name}");
            let result = run(&case, &files, &strs(&flagged));
            let native = run(&format!("{case}-native"), &files, &NATIVE);
            let plain = run(&format!("{case}-plain"), &files, &TLC);
            assert_eq!(messages(&result), [expected], "{case}: {}", result.json);
            assert_eq!(messages(&result), messages(&native), "{case}");
            assert_eq!(trace_changes(&result), trace_changes(&native), "{case}");
            assert_eq!(jobs(&result), jobs(&plain), "{case}");
            assert_eq!(result.code, plain.code, "{case}");
            if name == "indexed" {
                assert_eq!(messages(&plain), [not_tested("TLC", "cs")], "{case}");
            }
        }
    }
}

mod tool_z3 {
    use super::*;

    fn skip(test: &str) -> bool {
        crate::support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
    }

    #[test]
    fn z3_warns_by_default_and_tests_up_to_its_length_with_the_flag() {
        if skip("z3_warns_by_default_and_tests_up_to_its_length_with_the_flag") {
            return;
        }
        default_warns("z3", "Z3", &["--engine", "symbolic", "--length", "4"]);
        bounded_flag("z3", "Z3", &["--engine", "symbolic"]);
    }
}

mod tool_apalache {
    use super::*;

    fn skip(test: &str) -> bool {
        crate::support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test)
    }

    #[test]
    fn apalache_warns_by_default_and_tests_up_to_its_length_with_the_flag() {
        if skip("apalache_warns_by_default_and_tests_up_to_its_length_with_the_flag") {
            return;
        }
        let apalache = ["--engine", "apalache", "--memory-limit", "4608"];
        default_warns(
            "apalache",
            "Apalache",
            &[&apalache[..], &["--length", "4"]].concat(),
        );
        bounded_flag("apalache", "Apalache", &apalache);
    }
}
