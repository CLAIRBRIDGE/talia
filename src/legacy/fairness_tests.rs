use super::*;

const SOURCE: &str =
    include_str!("../../tests/compiler/fixtures/invalid/fairness-inferred-state-domain.tal");
const DIAGNOSTIC: &str = "cannot infer parameter domains for poke from the step choices; a relevant choose domain depends on current state, so choose from a constant set in the step, or write each instance as fair poke(args)";

fn checked(source: &str) -> Checked {
    crate::check::check(crate::parser::parse("fairness.tal", source).unwrap()).unwrap()
}

#[test]
fn legacy_and_structured_reject_an_inferred_state_domain_at_the_fair_clause() {
    let indirect = SOURCE
        .replace("step {", "derived eligible = choices\nstep {")
        .replace("d in choices", "d in eligible");
    for (source, line) in [(SOURCE, 10), (&indirect, 11)] {
        let model = checked(source);
        let reference = crate::backend::compile(&model, "Model")
            .err()
            .expect("structured must reject the domain");
        let legacy = emit(&model, "Model")
            .err()
            .expect("legacy must reject the domain");
        assert_eq!(legacy.to_string(), reference.to_string());
        assert_eq!(legacy.message, DIAGNOSTIC);
        assert_eq!((legacy.span.line, legacy.span.column), (line, 8));
    }
}

#[test]
fn legacy_keeps_constant_domains_and_does_not_ban_ordinary_state_choices() {
    for source in [
        SOURCE.replace("d in choices", "d in set.of(1, 2)"),
        SOURCE.replace("  fair poke\n", ""),
    ] {
        let model = checked(&source);
        assert!(crate::backend::compile(&model, "Model").is_ok());
        assert!(emit(&model, "Model").is_ok());
    }
}
