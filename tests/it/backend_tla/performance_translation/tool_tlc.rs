use super::*;

#[test]
fn set_extrema_keep_empty_set_errors_on_tlc() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "set_extrema_keep_empty_set_errors_on_tlc",
    ) {
        return;
    }
    for operation in ["min", "max"] {
        let source = format!(
            "param zero: Int\nstate x: Int\ninit {{ x = set.{operation}(1..zero) }}\nstep {{ next {{}} }}\nscenario empty {{ zero = 0 }}\nspec main {{ allow Deadlock }}\n"
        );
        let checked = check::check(parser::parse("empty-extremum.tal", &source).unwrap()).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        let tlc = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(60),
            false,
        )
        .unwrap();
        let message = format!("set.{operation} requires a non-empty set");
        for report in [&native, &tlc] {
            assert!(!report.jobs.is_empty());
            for job in &report.jobs {
                assert_eq!(job.actual, trace::Actual::ToolError, "{job:#?}");
                assert!(
                    job.error.as_deref().unwrap_or_default().contains(&message),
                    "{job:#?}"
                );
            }
        }
    }
}

#[test]
fn set_images_preserve_dependent_domains_and_empty_prefixes() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "set_images_preserve_dependent_domains_and_empty_prefixes",
    ) {
        return;
    }
    let source = r#"
param zero: Int
const rectangle = {(x, y) for x in 1..2, y in 3..4}
const triangle = {(x, y) for x in 1..2, y in 1..x}
const skipped = {(x, y) for x in 1..zero, y in {1 // zero}}
const later_empty = {(x, y, z) for x in 1..2, y in 1..zero, z in {1 // zero}}
state ready: Bool
init { ready = True }
step { next {} }
invariant product { rectangle == {(1, 3), (1, 4), (2, 3), (2, 4)} }
invariant dependent { triangle == {(1, 1), (2, 1), (2, 2)} }
invariant empty_prefix { skipped == {} && later_empty == {} }
scenario one { zero = 0 }
spec main { allow Deadlock }
"#;
    let checked = check::check(parser::parse("set-images.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let tlc = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    for report in [&native, &tlc] {
        for job in &report.jobs {
            assert_eq!(job.actual, trace::Actual::Holds, "{job:#?}");
            assert_eq!(job.states, Some(1), "{job:#?}");
        }
    }
}
