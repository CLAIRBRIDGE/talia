use super::*;

#[test]
fn community_libraries_agree_on_tlc() {
    for path in COMMUNITY_LIBRARY_FIXTURES {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args([
                "check",
                path,
                "--engine",
                "tlc",
                "--property",
                "library_results",
                "--timeout",
                "120",
            ])
            .output()
            .unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let unavailable = text.contains("cannot run Java/TLC")
            || text.contains("Java not found")
            || text.contains("TLC jar not found")
            || text.contains("TLC jar checksum mismatch")
            || text.contains("Operation not permitted");
        if support::skip_without(
            "Java/TLC",
            output.status.success() || !unavailable,
            "community_libraries_agree_on_tlc",
        ) {
            return;
        }
        assert!(output.status.success(), "{path}: {text}");
        assert!(!text.contains("ToolError"), "{path}: {text}");
    }
}

#[test]
fn recursive_fold_oracle_agrees_on_tlc_when_requested() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "recursive_fold_oracle_agrees_on_tlc_when_requested",
    ) {
        return;
    }
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/folds/recursive-oracle.tal",
            "--engine",
            "tlc",
            "--timeout",
            "60",
        ])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{text}");
    assert!(!text.contains("ToolError"), "{text}");
}

#[test]
fn tlc_refinement_init_violation_is_a_counterexample_with_a_trace() {
    let loaded = refinement_fixture("initial_mismatch");
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "tlc_refinement_init_violation_is_a_counterexample_with_a_trace",
    ) {
        return;
    }
    let mut compilation = backend::compile(&checked, "RefinementInitMismatch").unwrap();
    compilation
        .artifacts
        .jobs
        .retain(|job| job.kind == "refinement");
    let report = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(120),
        false,
    )
    .unwrap();
    let refinement = &report.jobs[0];
    if support::skip_when_denied(
        refinement.actual == Actual::ToolError
            && refinement
                .error
                .as_deref()
                .is_some_and(|error| error.contains("java.rmi.server.ExportException")),
        "tlc_refinement_init_violation_is_a_counterexample_with_a_trace",
        "sandbox denied the TLC RMI socket",
    ) {
        return;
    }
    assert_eq!(refinement.actual, Actual::Counterexample, "{report:#?}");
    assert_eq!(refinement.error, None, "{report:#?}");
    assert!(
        refinement
            .trace
            .as_ref()
            .is_some_and(|trace| trace.steps.len() == 1 && trace.steps[0].initial),
        "{report:#?}"
    );
}

#[test]
fn symmetric_enum_refinement_uses_model_values_in_the_nested_module() {
    let loaded = refinement_fixture("symmetric_enum");
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let mut compilation = backend::compile(&checked, "SymmetricEnumRefinement").unwrap();
    let nested = compilation
        .artifacts
        .modules
        .iter()
        .find(|(name, _)| name == "TaliaRefinementModule_target")
        .map(|(_, source)| source)
        .expect("target refinement module");
    let constructor = checked
        .constructors
        .keys()
        .find(|constructor| checked.names.display(constructor).rsplit('.').next() == Some("NoNode"))
        .unwrap();
    let owner = &checked.constructors[constructor];
    let model_value = talia::plan::symmetry_model_value(&checked, owner, constructor);
    assert!(
        nested
            .lines()
            .any(|line| line.trim_start().starts_with(&model_value)),
        "{nested}"
    );
    assert!(nested.contains(&format!("= {model_value}")), "{nested}");
    assert!(
        !nested.contains(&format!("\"{owner}.{constructor}\"")),
        "{nested}"
    );

    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert_eq!(
        native
            .jobs
            .iter()
            .find(|job| job.kind == "refinement")
            .unwrap()
            .actual,
        Actual::Holds,
        "{native:#?}"
    );

    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "symmetric_enum_refinement_uses_model_values_in_the_nested_module",
    ) {
        return;
    }
    compilation
        .artifacts
        .jobs
        .retain(|job| job.kind == "refinement");
    let report = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(120),
        false,
    )
    .unwrap();
    let refinement = &report.jobs[0];
    if support::skip_when_denied(
        refinement.actual == Actual::ToolError
            && refinement
                .error
                .as_deref()
                .is_some_and(|error| error.contains("java.rmi.server.ExportException")),
        "symmetric_enum_refinement_uses_model_values_in_the_nested_module",
        "sandbox denied the TLC RMI socket",
    ) {
        return;
    }
    assert_eq!(refinement.actual, Actual::Holds, "{report:#?}");
    assert!(refinement.matched, "{report:#?}");
}

#[test]
fn abstract_fairness_is_checked_on_the_mapped_behavior() {
    let loaded = project(
        &[
            (
                "concrete.tal",
                "use abstract\nstate flag: Bool\ninit { flag = False }\ninst target = abstract() maps {\n  abstract_flag = flag\n}\nstep { next {} }\nspec main { refines target }\n",
            ),
            (
                "abstract.tal",
                "state abstract_flag: Bool\ninit { abstract_flag = False }\naction set(value: Bool) { require abstract_flag != value\nnext { abstract_flag' = value } }\nstep { set(True) }\nspec behavior { fair set(True) }\n",
            ),
        ],
        "concrete.tal",
    )
    .unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let jobs = talia::plan::jobs(&checked).unwrap();
    let refinement = jobs
        .iter()
        .find(|job| job.kind == "refinement_fairness")
        .unwrap();
    assert_eq!(refinement.refinement.as_ref().unwrap().fairness.len(), 1);
    assert!(
        refinement
            .config
            .contains("PROPERTIES TaliaRefinementFairness_")
    );
    let outer = compilation
        .artifacts
        .source
        .split("target == INSTANCE")
        .next()
        .unwrap();
    let nested = compilation
        .artifacts
        .modules
        .iter()
        .find(|(name, _)| name == "TaliaRefinementModule_target")
        .map(|(_, source)| source)
        .unwrap();
    assert!(nested.contains("WF_vars"));
    assert!(!outer.contains("v_abstract_flag"), "{outer}");
    assert!(nested.contains("v_abstract_flag"), "{nested}");
    assert!(!nested.contains("v_flag"), "{nested}");
    assert!(
        compilation
            .artifacts
            .source
            .contains("v_abstract_flag <- def_target__abstract_flag")
    );
    let report = talia::explore::check(&compilation.source, &checked, &jobs);
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.kind == "refinement_fairness")
            .unwrap()
            .actual,
        talia::trace::Actual::Counterexample
    );
    if !support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "abstract_fairness_is_checked_on_the_mapped_behavior",
    ) {
        let mut tlc = backend::compile(&checked, "Model").unwrap();
        tlc.artifacts
            .jobs
            .retain(|job| job.kind == "refinement_fairness");
        let report = trace::check(
            &tlc.artifacts,
            &tlc.source,
            &checked,
            Duration::from_secs(120),
            false,
        )
        .unwrap();
        let denied = report.jobs[0].actual == Actual::ToolError
            && report.jobs[0]
                .error
                .as_deref()
                .is_some_and(|error| error.contains("java.rmi.server.ExportException"));
        if !support::skip_when_denied(
            denied,
            "abstract_fairness_is_checked_on_the_mapped_behavior",
            "sandbox denied the TLC RMI socket",
        ) {
            assert_eq!(report.jobs[0].actual, Actual::Counterexample, "{report:#?}");
        }
    }
}

#[test]
fn mapped_refinement_safety_runs_on_z3_and_apalache_when_available() {
    let files = [
        (
            "concrete.tal",
            "use abstract\nstate count: 0..2\ninit { count = 0 }\naction inc { require count < 2\nnext { count' = count + 1 } }\ninst target = abstract() maps {}\nstep { choose { inc\nnext {} } }\nspec main { refines target }\n",
        ),
        (
            "abstract.tal",
            "state count: 0..2\ninit { count = 0 }\naction inc { require count < 2\nnext { count' = count + 1 } }\nstep { inc }\nspec behavior {}\n",
        ),
    ];
    let loaded = project(&files, "concrete.tal").unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();

    if !support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "mapped_refinement_safety_runs_on_z3_and_apalache_when_available",
    ) {
        let mut compilation = backend::compile(&checked, "Model").unwrap();
        compilation
            .artifacts
            .jobs
            .retain(|job| job.kind == "refinement");
        let report = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(120),
            false,
        )
        .unwrap();
        let denied = report.jobs[0].actual == Actual::ToolError
            && report.jobs[0]
                .error
                .as_deref()
                .is_some_and(|error| error.contains("java.rmi.server.ExportException"));
        if !support::skip_when_denied(
            denied,
            "mapped_refinement_safety_runs_on_z3_and_apalache_when_available",
            "sandbox denied the TLC RMI socket",
        ) {
            assert_eq!(report.jobs[0].actual, Actual::Holds, "{report:#?}");
        }
    }

    if !support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "mapped_refinement_safety_runs_on_z3_and_apalache_when_available",
    ) {
        let mut compilation = backend::compile(&checked, "Model").unwrap();
        compilation
            .artifacts
            .jobs
            .retain(|job| job.kind == "refinement");
        let report = symbolic::check(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            3,
            Duration::from_secs(30),
            symbolic::DEFAULT_MEMORY_LIMIT_MB,
            None,
        );
        assert_eq!(report.jobs[0].actual, Actual::BoundedHolds, "{report:#?}");
    }

    if !support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "mapped_refinement_safety_runs_on_z3_and_apalache_when_available",
    ) {
        let mut compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
        compilation
            .artifacts
            .jobs
            .retain(|job| job.kind == "refinement");
        let report = trace::check_apalache(
            &compilation.artifacts,
            &checked,
            3,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_eq!(report.jobs[0].actual, Actual::BoundedHolds, "{report:#?}");
    }
}

#[test]
fn mapped_refinement_surface_fixtures_run_on_tlc() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "mapped_refinement_surface_fixtures_run_on_tlc",
    ) {
        return;
    }
    for fixture in REFINEMENT_SURFACE_FIXTURES {
        let loaded = refinement_fixture(fixture);
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        let mut compilation = backend::compile(&checked, "Model").unwrap();
        compilation
            .artifacts
            .jobs
            .retain(|job| job.kind == "refinement");
        let report = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(60),
            false,
        )
        .unwrap();
        assert!(!report.jobs.is_empty());
        assert!(
            report.jobs.iter().all(|job| job.actual == Actual::Holds),
            "{fixture}: {report:#?}"
        );
    }
}

#[test]
fn indexed_refinement_fairness_has_a_tlc_supported_temporal_form() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "indexed_refinement_fairness_has_a_tlc_supported_temporal_form",
    ) {
        return;
    }
    for (name, expected) in [
        ("c27-fair", Actual::Counterexample),
        ("c27-fair-holds", Actual::Holds),
    ] {
        let (checked, mut compilation) = verdict_fixture(name);
        compilation
            .artifacts
            .jobs
            .retain(|job| job.kind == "refinement_fairness");
        let report = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(60),
            false,
        )
        .unwrap();
        assert_eq!(report.jobs.len(), 1, "{report:#?}");
        assert_eq!(report.jobs[0].actual, expected, "{report:#?}");
    }
}

#[test]
fn mapped_primes_keep_their_after_state_on_tlc() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "mapped_primes_keep_their_after_state_on_tlc",
    ) {
        return;
    }
    for name in ["c28-scalar", "c28", "c28-mapped-parenthesized"] {
        let (checked, mut compilation) = verdict_fixture(name);
        compilation
            .artifacts
            .jobs
            .retain(|job| job.property == "abstract_step");
        let report = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(60),
            false,
        )
        .unwrap();
        assert_eq!(report.jobs.len(), 1);
        assert_eq!(
            report.jobs[0].actual,
            Actual::Counterexample,
            "{name}: {report:#?}"
        );
    }
}

#[test]
fn tlc_set_fold_carries_the_initial_accumulator_in_pick_order() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "tlc_set_fold_carries_the_initial_accumulator_in_pick_order",
    ) {
        return;
    }
    let source = "use talia:functions { fold_set }\nstate n: Int\ninit { n = fold_set({2, 10}, fn(acc, x) { acc * 10 + x }, 7) }\nstep { next {} }\ninvariant ordered { n == 730 }\nspec main {}\n";
    let loaded = project(&[("ordered.tal", source)], "ordered.tal").unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.property == "ordered")
            .unwrap()
            .actual,
        Actual::Holds,
        "{report:#?}"
    );
}

#[test]
fn ordinary_requires_calls_are_errors_on_tlc() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "ordinary_requires_calls_are_errors_on_tlc",
    ) {
        return;
    }
    for (name, function) in [
        ("requires", "positive"),
        ("requires-step", "positive"),
        ("requires-domain", "values"),
        ("requires-callback", "positive"),
        ("requires-guard", "positive"),
        ("requires-nested", "gate"),
        ("requires-accumulator", "combine"),
    ] {
        let (checked, compilation) = verdict_fixture(name);
        let report = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(60),
            false,
        )
        .unwrap();
        assert!(!report.jobs.is_empty());
        assert!(
            report.jobs.iter().all(|job| job.actual == Actual::ToolError
                && job.error.as_deref().is_some_and(|error| error
                    .contains(&format!("call to '{function}' violates requires"))
                    && error.contains(&format!("{name}.tal:")))),
            "{name}: {report:#?}"
        );
    }
}

fn fair_abstract(extra: &str, step: &str, fair: &str) -> String {
    format!(
        "param n: Int\nstate v[1..n]: Int\ninit {{ v = {{k in 1..n |-> 0}} }}\n\
         pub action tick(k: Int) {{\n  require v[k] < 1\n  next {{ v'[k] = 1 }}\n}}\n\
         {extra}step {{\n  {step}\n}}\nspec main {{\n  allow Deadlock\n  {fair}\n}}\n"
    )
}

fn fair_concrete(moved: &str) -> String {
    format!(
        "use abstract\nparam n: Int\nstate w[1..n]: Int\n\
         inst a = abstract(n = n) maps {{\n  v = w\n}}\n\
         init {{ w = {{k in 1..n |-> 0}} }}\n\
         action move(k: Int) {{\n  require w[k] < 1\n  next {{ w'[k] = 1 }}\n}}\n\
         step {{\n  choose k in {moved} {{ move(k) }}\n}}\n\
         scenario s {{ n = 3 }}\n\
         spec main {{\n  allow Deadlock\n  fair move\n  refines a\n  run s\n}}\n"
    )
}

#[test]
fn abstract_fair_values_come_from_the_abstract_step_on_native_and_tlc() {
    const ALL: &str = "choose k in 1..n { tick(k) }";
    const GROUP: &str = "action group(i: Int) {\n  tick(i)\n}\n";
    const PAIR: &str = "action pair(i: Int, j: Int) {\n  require j == 1\n  tick(i)\n}\n\
                        pub action tock(i: Int, j: Int) {\n  require v[i] < 1 && j == 1\n  next { v'[i] = j }\n}\n";
    let cases = [
        (
            "skipped value",
            String::new(),
            ALL,
            "fair tick",
            "1..2",
            Actual::Counterexample,
        ),
        (
            "equal domains",
            String::new(),
            ALL,
            "fair tick",
            "1..3",
            Actual::Holds,
        ),
        (
            "value that is not fair",
            String::new(),
            "choose k in 1..3 { tick(k) }",
            "fair tick(1)\n  fair tick(2)",
            "1..2",
            Actual::Holds,
        ),
        (
            "step without the value",
            String::new(),
            "choose k in 1..2 { tick(k) }",
            "fair tick",
            "1..2",
            Actual::Holds,
        ),
        (
            "group skips a value",
            GROUP.into(),
            "choose k in 1..n { group(k) }",
            "fair tick",
            "1..2",
            Actual::Counterexample,
        ),
        (
            "group with equal domains",
            GROUP.into(),
            "choose k in 1..n { group(k) }",
            "fair tick",
            "1..3",
            Actual::Holds,
        ),
        (
            "literal instances skip a value",
            String::new(),
            "choose {\n    tick(1)\n    tick(2)\n    tick(3)\n  }",
            "fair tick",
            "1..2",
            Actual::Counterexample,
        ),
        (
            "literal instances",
            String::new(),
            "choose {\n    tick(1)\n    tick(2)\n    tick(3)\n  }",
            "fair tick",
            "1..3",
            Actual::Holds,
        ),
        (
            "two parameters skip a value",
            PAIR.into(),
            "choose i in 1..n, j in 1..1 { tock(i, j) }",
            "fair tock",
            "1..2",
            Actual::Counterexample,
        ),
        (
            "two parameters",
            PAIR.into(),
            "choose i in 1..n, j in 1..1 { tock(i, j) }",
            "fair tock",
            "1..3",
            Actual::Holds,
        ),
        (
            "tuple pattern skips a value",
            String::new(),
            "choose (k, j) in {(1, 1), (2, 1), (3, 1)} { tick(k) }",
            "fair tick",
            "1..2",
            Actual::Counterexample,
        ),
        (
            "tuple pattern",
            String::new(),
            "choose (k, j) in {(1, 1), (2, 1), (3, 1)} { tick(k) }",
            "fair tick",
            "1..3",
            Actual::Holds,
        ),
        (
            "tuple pattern with two parameters skips a value",
            PAIR.into(),
            "choose (j, i) in {(1, 1), (1, 2), (1, 3)} { tock(i, j) }",
            "fair tock",
            "1..2",
            Actual::Counterexample,
        ),
        (
            "tuple pattern with two parameters",
            PAIR.into(),
            "choose (j, i) in {(1, 1), (1, 2), (1, 3)} { tock(i, j) }",
            "fair tock",
            "1..3",
            Actual::Holds,
        ),
    ];
    let tlc = !support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "abstract_fair_values_come_from_the_abstract_step_on_native_and_tlc",
    );
    for (name, extra, step, fair, moved, expected) in cases {
        let abstract_source = fair_abstract(&extra, step, fair);
        let concrete_source = fair_concrete(moved);
        let loaded = project(
            &[
                ("concrete.tal", concrete_source.as_str()),
                ("abstract.tal", abstract_source.as_str()),
            ],
            "concrete.tal",
        )
        .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        let checked = check::check_with_names(loaded.declarations, loaded.names)
            .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        let mut compilation =
            backend::compile(&checked, "Model").unwrap_or_else(|error| panic!("{name}: {error:?}"));
        compilation
            .artifacts
            .jobs
            .retain(|job| job.kind == "refinement_fairness");
        assert_eq!(compilation.artifacts.jobs.len(), 1, "{name}");
        let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert_eq!(native.jobs[0].actual, expected, "{name}: {native:#?}");
        if tlc {
            let report = trace::check(
                &compilation.artifacts,
                &compilation.source,
                &checked,
                Duration::from_secs(60),
                false,
            )
            .unwrap();
            assert_eq!(report.jobs[0].actual, expected, "{name}: {report:#?}");
        }
    }
}

#[test]
fn abstract_fair_values_that_cannot_be_found_are_a_located_error() {
    let abstract_source = fair_abstract(
        "type Slot {\n  Used(k: Int)\n  Spare(k: Int)\n}\n",
        "choose Used(k) in {Used(k: 1), Used(k: 2), Spare(k: 3)} { tick(k) }",
        "fair tick",
    );
    let concrete_source = fair_concrete("1..3");
    let error = project(
        &[
            ("concrete.tal", concrete_source.as_str()),
            ("abstract.tal", abstract_source.as_str()),
        ],
        "concrete.tal",
    )
    .expect_err("a compile error at the abstract fair clause");
    let error = error.to_string();
    assert!(
        error.contains("refines a: fair tick cannot take its instances from the step")
            && error.contains("under the pattern Used(k) at abstract.tal")
            && error.contains("write each instance as fair tick(args)")
            && error.starts_with("abstract.tal"),
        "{error}"
    );
}

#[test]
fn abstract_fair_steps_must_change_the_frame_on_native_and_tlc() {
    const FLIP: &str = "state v: Int\nstate z: Int\ninit {\n  v = 0\n  z = 0\n}\npub action flip {\n  choose {\n    next { v' = 1 - v }\n    next {\n      v' = 1 - v\n      z' = 1 - z\n    }\n  }\n}\nstep { flip }\nspec main {\n  fair flip on (z)\n}\n";
    const FLIP_ONLY_V: &str = "use abstract\nstate a_v: Int\nstate a_z: Int\ninst a = abstract() maps {\n  v = a_v\n  z = a_z\n}\ninit {\n  a_v = 0\n  a_z = 0\n}\naction move { next { a_v' = 1 - a_v } }\nstep { move }\nspec main {\n  fair move\n  refines a\n}\n";
    const FLIP_BOTH: &str = "use abstract\nstate a_v: Int\nstate a_z: Int\ninst a = abstract() maps {\n  v = a_v\n  z = a_z\n}\ninit {\n  a_v = 0\n  a_z = 0\n}\naction move {\n  next {\n    a_v' = 1 - a_v\n    a_z' = 1 - a_z\n  }\n}\nstep { move }\nspec main {\n  fair move\n  refines a\n}\n";
    const STUTTER: &str = "state v: Int\ninit { v = 0 }\npub action t {\n  choose {\n    next { v' = v }\n    next { v' = 1 - v }\n  }\n}\nstep { t }\nspec main {\n  fair t\n}\n";
    const STUTTER_CONCRETE: &str = "use abstract\nstate a_v: Int\nstate c: Int\ninst a = abstract() maps {\n  v = a_v\n}\ninit {\n  a_v = 0\n  c   = 0\n}\naction move { next { c' = 1 - c } }\nstep { move }\nspec main {\n  fair move\n  refines a\n}\n";
    const MOVES_V: &str = "use abstract\nstate a_v: Int\ninst a = abstract() maps {\n  v = a_v\n}\ninit { a_v = 0 }\naction move { next { a_v' = 1 - a_v } }\nstep { move }\nspec main {\n  fair move\n  refines a\n}\n";
    const SETTLES: &str = "state v: Int\ninit { v = 0 }\npub action settle { next { v' = 1 } }\nstep { settle }\nspec main {\n  allow Deadlock\n  fair settle\n}\n";
    const SETTLES_CONCRETE: &str = "use abstract\nstate a_v: Int\nstate c: Int\ninst a = abstract() maps {\n  v = a_v\n}\ninit {\n  a_v = 0\n  c   = 0\n}\naction move {\n  next {\n    a_v' = 1\n    c'   = 1 - c\n  }\n}\nstep { move }\nspec main {\n  fair move\n  refines a\n}\n";
    const MIXED: &str = "state n: Int\nstate s: Set(Int)\nstate p: String\ninit {\n  n = 0\n  s = {}\n  p = \"a\"\n}\npub action go {\n  when n == 0 {\n    next {\n      n' = 1\n      s' = s union {1}\n      p' = \"b\"\n    }\n  } else {\n    next {\n      n' = 0\n      s' = s - {1}\n      p' = \"a\"\n    }\n  }\n}\nstep { go }\nspec main {\n  fair go\n}\n";
    const MIXED_CONCRETE: &str = "use abstract\nstate a_n: Int\nstate a_s: Set(Int)\nstate a_p: String\ninst a = abstract() maps {\n  n = a_n\n  s = a_s\n  p = a_p\n}\ninit {\n  a_n = 0\n  a_s = {}\n  a_p = \"a\"\n}\naction move {\n  when a_n == 0 {\n    next {\n      a_n' = 1\n      a_s' = a_s union {1}\n      a_p' = \"b\"\n    }\n  } else {\n    next {\n      a_n' = 0\n      a_s' = a_s - {1}\n      a_p' = \"a\"\n    }\n  }\n}\nstep { move }\nspec main {\n  fair move\n  refines a\n}\n";
    let cases = [
        (
            "states of different types",
            MIXED,
            MIXED_CONCRETE,
            Actual::Holds,
        ),
        (
            "frame never changes",
            FLIP,
            FLIP_ONLY_V,
            Actual::Counterexample,
        ),
        ("frame changes", FLIP, FLIP_BOTH, Actual::Holds),
        (
            "abstract stutter",
            STUTTER,
            STUTTER_CONCRETE,
            Actual::Counterexample,
        ),
        ("abstract state changes", STUTTER, MOVES_V, Actual::Holds),
        (
            "no step can change the frame",
            SETTLES,
            SETTLES_CONCRETE,
            Actual::Holds,
        ),
    ];
    let tlc = !support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "abstract_fair_steps_must_change_the_frame_on_native_and_tlc",
    );
    for (name, abstract_source, concrete_source, expected) in cases {
        let loaded = project(
            &[
                ("concrete.tal", concrete_source),
                ("abstract.tal", abstract_source),
            ],
            "concrete.tal",
        )
        .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        let checked = check::check_with_names(loaded.declarations, loaded.names)
            .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        let mut compilation =
            backend::compile(&checked, "Model").unwrap_or_else(|error| panic!("{name}: {error:?}"));
        compilation
            .artifacts
            .jobs
            .retain(|job| job.kind == "refinement_fairness");
        let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        if tlc {
            let report = trace::check(
                &compilation.artifacts,
                &compilation.source,
                &checked,
                Duration::from_secs(60),
                false,
            )
            .unwrap();
            assert_eq!(
                native.jobs[0].actual, report.jobs[0].actual,
                "{name}: engines disagree: {native:#?} {report:#?}"
            );
        }
        assert_eq!(native.jobs[0].actual, expected, "{name}: {native:#?}");
    }
}
