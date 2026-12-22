use super::*;

#[test]
fn derived_prime_is_a_step_invariant_on_native_and_z3() {
    let source = "state beans: 0..2\nstate counts: Map(Int, Int)\nderived bean_count = beans\nderived first_count = counts[0]\nderived combined_count = bean_count + first_count\ninit {\n  beans = 2\n  counts = {0: 2}\n}\naction consume {\n  require beans > 0 && counts[0] > 0\n  next {\n    beans' = beans - 1\n    counts'[0] = counts[0] - 1\n  }\n}\nstep { choose {\n  consume\n  next {}\n} }\ninvariant beans_decrease { bean_count' < bean_count }\ninvariant indexed_decrease { first_count' < first_count }\ninvariant combined_decrease { combined_count' < combined_count }\nspec main { expect Holds for beans_decrease, indexed_decrease, combined_decrease }\n";
    let checked = check::check(parser::parse("derived-step.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    for property in ["beans_decrease", "indexed_decrease", "combined_decrease"] {
        let job = compilation
            .artifacts
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        assert!(job.step, "{property}");
    }

    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    for property in ["beans_decrease", "indexed_decrease", "combined_decrease"] {
        assert_eq!(
            native
                .jobs
                .iter()
                .find(|job| job.property == property)
                .unwrap()
                .actual,
            Actual::Holds,
            "{property}: {native:#?}"
        );
    }

    if !crate::support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "derived_prime_is_a_step_invariant_on_native_and_z3 (Z3 part)",
    ) {
        let z3 = symbolic::check(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            3,
            Duration::from_secs(30),
            symbolic::DEFAULT_MEMORY_LIMIT_MB,
            None,
        );
        for property in ["beans_decrease", "indexed_decrease", "combined_decrease"] {
            assert_eq!(
                z3.jobs
                    .iter()
                    .find(|job| job.property == property)
                    .unwrap()
                    .actual,
                Actual::BoundedHolds,
                "{property}: {z3:#?}"
            );
        }
    }
}
