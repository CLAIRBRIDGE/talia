use super::*;

#[test]
fn generic_list_recursion_is_unrolled_for_apalache_and_z3() {
    let checked = check::check(fixture("valid/generic-recursion")).unwrap();
    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    assert!(apalache.artifacts.source.contains("__unroll_0"));
    assert!(!apalache.artifacts.source.contains("RECURSIVE"));
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let symbolic = symbolic::check(
        &ordinary.source,
        &checked,
        &ordinary.artifacts.jobs,
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        symbolic
            .jobs
            .iter()
            .all(|job| job.actual == talia::trace::Actual::BoundedHolds)
    );
}

#[test]
fn recursion_with_an_unbounded_element_type_names_the_function_and_reason() {
    let source = "fn remove(values: Set(Int), item: Int) -> Set(Int) {\n  if item in values { let chosen = pick values\nremove(values - {chosen}, item) } else { values }\n}\nstate remaining: Set(Int)\ninit { remaining = remove({1}, 1) }\nstep { next {} }\nspec main {}\n";
    let checked =
        check::check(talia::parser::parse("unbounded-recursion.tal", source).unwrap()).unwrap();
    let apalache = backend::compile_apalache(&checked, "Model", Some(1))
        .map(|_| ())
        .unwrap_err();
    assert!(apalache.message.contains("recursive function 'remove'"));
    assert!(apalache.message.contains("size is not fixed by the model"));
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let symbolic = symbolic::check(
        &ordinary.source,
        &checked,
        &ordinary.artifacts.jobs,
        1,
        Duration::from_secs(1),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        symbolic.jobs.iter().all(|job| {
            job.error.as_deref().is_some_and(|error| {
                error.contains("recursive function 'remove'")
                    && error.contains("size is not fixed by the model")
            })
        }),
        "{symbolic:#?}"
    );
}

#[test]
fn unknown_list_capacity_is_located_and_names_each_symbolic_engine() {
    let path = "tests/fixtures/contracts/unknown_list_bound.tal";
    let checked = check::check(parse_file(path)).unwrap();
    let apalache = match backend::compile_apalache(&checked, "Model", Some(1)) {
        Ok(_) => panic!("unknown list capacity unexpectedly compiled for Apalache"),
        Err(error) => error,
    };
    assert_eq!((apalache.span.line, apalache.span.column), (9, 24));
    assert_eq!(
        apalache.message,
        "not supported on the Apalache engine yet: cannot compute the longest length of state list 'queue': the set's element type Int has no finite size fixed by the model"
    );

    let ordinary = backend::compile(&checked, "Model").unwrap();
    let z3 = symbolic::check(
        &ordinary.source,
        &checked,
        &ordinary.artifacts.jobs,
        1,
        Duration::from_secs(1),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    let error = z3.jobs[0].error.as_deref().unwrap();
    assert_eq!(
        error,
        "tests/fixtures/contracts/unknown_list_bound.tal:9:24: not supported on the symbolic engine (Z3) yet: cannot compute the longest length of state list 'queue': the set's element type Int has no finite size fixed by the model"
    );
}

#[test]
fn recursion_emits_recursive_operators_and_call_site_assertions() {
    let structural = check::check(parse_file(
        "tests/compiler/fixtures/valid/recursion-list.tal",
    ))
    .unwrap();
    let compilation = backend::compile(&structural, "Model").unwrap();
    let source = &compilation.artifacts.source;
    assert!(source.contains("RECURSIVE def_sum(_)"), "{source}");
    assert!(!source.contains('`'), "{source}");
    assert!(
        source.contains("recursive call to 'sum' does not structurally shrink parameter 'values'"),
        "{source}"
    );
    assert!(source.contains("Len("), "{source}");

    let measured = check::check(parse_file(
        "tests/compiler/fixtures/valid/recursion-fixpoint.tal",
    ))
    .unwrap();
    let compilation = backend::compile(&measured, "Model").unwrap();
    let source = &compilation.artifacts.source;
    assert!(source.contains("RECURSIVE def_close(_, _)"), "{source}");
    assert!(source.contains("LET local_generated_"), "{source}");
    assert!(!source.contains('`'), "{source}");
    for message in [
        "recursive call to 'close' violates requires",
        "recursive call to 'close' has a negative decreases measure",
        "recursive call to 'close' does not decrease",
    ] {
        assert!(source.contains(message), "missing {message}: {source}");
    }

    let apalache = backend::compile_apalache(&measured, "Model", Some(1)).unwrap();
    assert!(apalache.artifacts.source.contains("def_close__unroll_0"));
    assert!(!apalache.artifacts.source.contains("RECURSIVE def_close"));
    let ordinary = backend::compile(&measured, "Model").unwrap();
    let symbolic = symbolic::check(
        &ordinary.source,
        &measured,
        &ordinary.artifacts.jobs,
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        symbolic
            .jobs
            .iter()
            .all(|job| job.actual == talia::trace::Actual::BoundedHolds)
    );
}

#[test]
fn decreases_recursion_runs_on_z3() {
    let checked = check::check(parse_file(
        "tests/compiler/fixtures/valid/recursion-decreases.tal",
    ))
    .unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == talia::trace::Actual::BoundedHolds)
    );
}
