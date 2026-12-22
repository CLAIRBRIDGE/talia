use super::*;

#[test]
fn filtered_pick_evaluates_predicate_once_per_element_regression() {
    let tools = trace::discover();
    if support::skip_without(
        "Java/TLC",
        tools.is_ok(),
        "filtered_pick_evaluates_predicate_once_per_element_regression",
    ) {
        return;
    }
    let (java, jar) = tools.unwrap();
    let source = "state n: Int\ninit { n = pick {x in 1..100 | x == 100} }\nstep { next {} }\ninvariant last { n == 100 }\nspec main {}\n";
    let checked = check::check(parser::parse("pick-count.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let binder = compilation
        .target
        .expressions
        .iter()
        .find_map(|node| {
            if let backend::tla::Kind::SetFilter { binder, .. } = node.kind {
                Some(compilation.target.name(binder))
            } else {
                None
            }
        })
        .expect("materialized filter");
    let predicate = format!("({binder} = 100)");
    assert_eq!(compilation.artifacts.source.matches(&predicate).count(), 1);
    let instrumented = compilation.artifacts.source.replace(
        &predicate,
        &format!("(PrintT(\"fx-predicate-evaluation\") /\\ {predicate})"),
    );
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let directory =
        std::env::temp_dir().join(format!("talia-pick-count-{}-{stamp}", std::process::id()));
    fs::create_dir(&directory).unwrap();
    fs::write(directory.join("Model.tla"), instrumented).unwrap();
    fs::write(
        directory.join("Model.cfg"),
        &compilation.artifacts.jobs[0].config,
    )
    .unwrap();
    let output = Command::new(java)
        .args(["-Xmx512m", "-cp"])
        .arg(jar)
        .args(["tlc2.TLC", "-workers", "1", "-config", "Model.cfg", "Model"])
        .current_dir(&directory)
        .output()
        .unwrap();
    fs::remove_dir_all(directory).unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{text}");
    let evaluations = text.matches("\"fx-predicate-evaluation\"").count();
    assert_eq!(evaluations, 100, "{text}");
    eprintln!("filtered pick: 100 elements, {evaluations} predicate evaluations");
}

#[test]
fn filtered_pick_preserves_later_error_laziness_and_empty_error_location() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "filtered_pick_preserves_later_error_laziness_and_empty_error_location",
    ) {
        return;
    }
    for (predicate, expected) in [
        ("x == 1 || 1 // (2 - x) > 0", trace::Actual::Holds),
        ("x > 2", trace::Actual::ToolError),
    ] {
        let source = format!(
            "state n: Int\ninit {{ n = pick {{x in {{1, 2}} | {predicate}}} }}\nstep {{ next {{}} }}\ninvariant first {{ n == 1 }}\nspec main {{}}\n"
        );
        let checked = check::check(parser::parse("pick-error.tal", &source).unwrap()).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(60),
            false,
        )
        .unwrap();
        assert_eq!(report.jobs.len(), 2);
        assert!(
            report.jobs.iter().all(|job| job.actual == expected),
            "{report:#?}"
        );
        if expected == trace::Actual::ToolError {
            let error = report.jobs[0].error.as_deref().unwrap();
            assert!(
                error.contains("pick has no element to choose (empty set)"),
                "{error}"
            );
            assert!(error.contains("pick-error.tal:2:12"), "{error}");
        }
    }
}

#[test]
fn enabled_parameters_keep_unused_arguments_and_ranges_lazy() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "enabled_parameters_keep_unused_arguments_and_ranges_lazy",
    ) {
        return;
    }
    let source = "state n: Int\ninit { n = 0 }\naction ranged(p: 0..1) { require p > 0\nnext {} }\naction via_range { ranged(2) }\naction unused(p: Int) { next {} }\naction via_unused { unused(1 // 0) }\nstep { next {} }\ninvariant unchanged_guards { enabled via_range && enabled via_unused }\nspec main {}\n";
    let checked =
        check::check(parser::parse("enabled-lazy-arguments.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let native = talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let tlc = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    for report in [native, tlc] {
        assert_eq!(report.jobs.len(), 2);
        assert!(
            report
                .jobs
                .iter()
                .all(|job| job.actual == trace::Actual::Holds),
            "{report:#?}"
        );
    }
}

#[test]
fn partial_pick_multiple_matches_tlc_rejects_eager_filter() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "partial_pick_multiple_matches_tlc_rejects_eager_filter",
    ) {
        return;
    }
    let source = "const selected = pick {x in {1, 2, 3, 4} | x < 3 || 1 // (3 - x) > 0}\nstate n: Int\ninit { n = selected }\nstep { next {} }\ninvariant first { n == 1 }\nspec main {}\n";
    let checked = check::check(parser::parse("partial-multi-pick.tal", source).unwrap()).unwrap();
    let mut compilation = backend::compile(&checked, "Model").unwrap();
    assert!(compilation.artifacts.source.contains("\\E "));
    let old = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    assert_eq!(old.jobs.len(), 2);
    assert!(
        old.jobs
            .iter()
            .all(|job| job.actual == trace::Actual::Holds),
        "{:?}",
        old.jobs
            .iter()
            .map(|job| (&job.actual, &job.error))
            .collect::<Vec<_>>()
    );
    let start = compilation
        .artifacts
        .source
        .find("def_selected ==")
        .unwrap();
    let end = start + compilation.artifacts.source[start..].find("\n\n").unwrap();
    compilation.artifacts.source.replace_range(
        start..end,
        r#"def_selected ==
  LET candidates == {x \in {1, 2, 3, 4}: x < 3 \/ (1 \div (3 - x)) > 0}
  IN IF candidates # {} THEN CHOOSE x \in candidates: TRUE ELSE 0"#,
    );
    let eager = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    assert_eq!(eager.jobs.len(), 2);
    assert!(
        eager.jobs.iter().any(|job| job
            .error
            .as_deref()
            .is_some_and(|error| error.contains("\\div is 0"))),
        "{:?}",
        eager
            .jobs
            .iter()
            .map(|job| (&job.actual, &job.error))
            .collect::<Vec<_>>()
    );
    assert!(
        eager
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::ToolError),
        "{:?}",
        eager
            .jobs
            .iter()
            .map(|job| (&job.actual, &job.error))
            .collect::<Vec<_>>()
    );
}
