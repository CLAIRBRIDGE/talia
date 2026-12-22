use super::*;

#[test]
fn filtered_pick_multiple_matches_agrees_with_old_tlc_choose() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "filtered_pick_multiple_matches_agrees_with_old_tlc_choose",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/repeated-work/pick.tal");
    let checked = check::check(parser::parse("pick-order.tal", source).unwrap()).unwrap();
    let mut compilation = talia::backend::compile(&checked, "Model").unwrap();
    let native = talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert_eq!(native.jobs.len(), 2);
    assert!(
        native
            .jobs
            .iter()
            .all(|job| job.actual == talia::trace::Actual::Holds)
    );
    let old = r#"(IF (\E old_x \in {7, 2, 5, 1, 3}: old_x > 1) THEN (CHOOSE old_x \in {7, 2, 5, 1, 3}: old_x > 1) ELSE Assert(FALSE, "empty"))"#;
    assert!(compilation.artifacts.source.contains("v_value = 2"));
    compilation.artifacts.source = compilation
        .artifacts
        .source
        .replace("v_value = 2", &format!("v_value = {old}"));
    let report = talia::trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    assert_eq!(report.jobs.len(), 2);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == talia::trace::Actual::Holds),
        "{report:#?}"
    );
    let error = talia::backend::compile_apalache(&checked, "Model", Some(1))
        .err()
        .unwrap();
    assert_eq!(
        error.message,
        "pick is not supported on the Apalache engine yet"
    );
    assert_eq!(error.span.line, 1);
}

#[test]
fn shared_enabled_tail_preserves_distinct_arguments() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "shared_enabled_tail_preserves_distinct_arguments",
    ) {
        return;
    }
    let source = "state n: Int\ninit { n = 1 }\naction leaf(p: Int) { require n < p\nnext {} }\naction diamond(p: Int) { choose { leaf(p)\nleaf(p + 1) } }\nstep { next {} }\ninvariant distinct { enabled diamond(1) && !enabled diamond(0) }\nspec main {}\n";
    let checked =
        check::check(parser::parse("shared-guard-arguments.tal", source).unwrap()).unwrap();
    let compilation = talia::backend::compile(&checked, "Model").unwrap();
    let native = talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let tlc = talia::trace::check(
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
                .all(|job| job.actual == talia::trace::Actual::Holds),
            "{report:#?}"
        );
    }
}

#[test]
fn parameterized_guard_dag_depth24_regression() {
    let depth = 24;
    let mut source = String::from("state n: Int\ninit { n = 0 }\n");
    source.push_str("action a0(p: Int, unused: Int) { require n < p\nnext {} }\n");
    for i in 1..=depth {
        source.push_str(&format!(
            "action a{i}(p: Int, unused: Int) {{ choose {{ a{}(p, unused)\na{}(p, unused) }} }}\n",
            i - 1,
            i - 1
        ));
    }
    source.push_str(&format!("action root(p: Int) {{ a{depth}(p, 1 // 0) }}\nstep {{ next {{}} }}\ninvariant guard {{ enabled root(1) }}\nspec main {{}}\n"));
    let checked =
        check::check(parser::parse("parameterized-guard-diamond.tal", &source).unwrap()).unwrap();
    let helpers = checked
        .declarations
        .iter()
        .filter(|d| d.name.starts_with("$enabled$"))
        .collect::<Vec<_>>();
    let expected = (0..=depth)
        .map(|i| format!("$enabled$a{i}"))
        .chain(["$enabled$root".into(), "$enabled$step".into()])
        .collect::<Vec<_>>();
    assert_eq!(
        helpers.iter().map(|d| d.name.clone()).collect::<Vec<_>>(),
        expected
    );
    let mut edges = 0;
    for helper in helpers {
        let DeclKind::Fn(function) = &helper.kind else {
            panic!("expected helper")
        };
        let body = format!("{:?}", function.body);
        edges += body.matches("$enabled$").count();
        assert!(body.len() < 10_000, "{}", helper.name);
    }
    assert_eq!(edges, 2 * depth + 1);
    let compilation = talia::backend::compile(&checked, "Model").unwrap();
    assert!(compilation.source.expressions.len() < 10_000);
    assert!(compilation.artifacts.source.len() < 100_000);
    let native = talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert_eq!(native.jobs.len(), 2);
    assert!(
        native
            .jobs
            .iter()
            .all(|job| job.actual == talia::trace::Actual::Holds),
        "{native:#?}"
    );
    if !support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "parameterized_guard_dag_depth24_regression",
    ) {
        let tlc = talia::trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(60),
            false,
        )
        .unwrap();
        assert_eq!(tlc.jobs.len(), 2);
        assert!(
            tlc.jobs
                .iter()
                .all(|job| job.actual == talia::trace::Actual::Holds),
            "{tlc:#?}"
        );
    }
}
