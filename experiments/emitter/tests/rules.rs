use talia_emitter_eval::{frontend, isle, module, rust_ast, template};
use tla_syntax::{Expr, parse_expression, token::Op};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

#[test]
fn candidate_rules_agree_on_authored_scalar_cases() {
    for source in [
        "tests/compiler/fixtures/valid/swap.tal",
        "tests/compiler/fixtures/valid/partial-update.tal",
        "tests/compiler/fixtures/valid/guarded-choice.tal",
        "tests/fixtures/contracts/choice_updates.tal",
        "tests/fixtures/contracts/swap.tal",
        "tests/fixtures/contracts/branch_guard.tal",
    ] {
        let text = std::fs::read_to_string(format!("{ROOT}/{source}")).unwrap();
        let model = frontend::read(source, &text).unwrap();
        let rust = rust_ast::lower(&model, &model.action);
        assert_eq!(rust, isle::lower(&model, &model.action), "{source}");
        let text = template::lower(&model, &model.action);
        // The parser associates flat conjunctions differently from the template's
        // explicit groups. Behavioral equivalence is checked with TLC, not AST equality.
        assert!(parse_expression(&text).is_ok(), "{source}: {text}");
        assert!(tla_syntax::parse_module(&module(&model, rust).to_string()).is_ok());
    }
}

#[test]
fn omitted_state_and_incoming_reads_are_structural_nodes() {
    let source = include_str!("../fixtures/swap-preserve.tal");
    let model = frontend::read("swap.tal", source).unwrap();
    let text = rust_ast::lower(&model, &model.action).to_string();
    assert!(text.contains("v_x' = v_y"));
    assert!(text.contains("v_y' = v_x"));
    assert!(text.contains("UNCHANGED v_z"));
}

#[test]
fn library_boundary_probes_are_recorded_without_workarounds() {
    assert!(tla_syntax::parse_expression("9223372036854775808").is_err());
    let guarded = Expr::If {
        cond: Box::new(Expr::Bool(true)),
        then: Box::new(Expr::Bool(true)),
        otherwise: Box::new(Expr::Bool(false)),
    };
    let choice = Expr::Binary(Op::Or, Box::new(guarded), Box::new(Expr::Bool(false)));
    assert_eq!(parse_expression(&choice.to_string()).unwrap(), choice);
}

#[test]
fn isle_rejects_a_rule_returning_the_wrong_representation() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/fixtures/wrong-type.isle");
    let result = cranelift_isle::compile::from_files([path], &Default::default());
    let error = result.expect_err("Name must not satisfy the Value result type");
    assert!(error.to_string().contains("type"), "{error}");
}
