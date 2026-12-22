use talia::{ast::*, parser};

#[test]
fn cost_conditional_updates_preserve_sorted_first_matches() {
    let mut source = String::from("# wide updates\nstep { next { if True {\n");
    for i in 0..2_000 {
        source.push_str(&format!("v_{i:05}' = {i}\n"));
    }
    source.push_str("} else {\n");
    for i in (0..2_000).rev() {
        source.push_str(&format!("v_{i:05}' = 0\n"));
    }
    source.push_str("} } }\n");
    let declarations = parser::parse("wide.tal", &source).unwrap();
    let DeclKind::Step(statements) = &declarations[0].kind else {
        panic!("step");
    };
    let StmtKind::Next(next) = &statements[0].kind else {
        panic!("next");
    };
    assert_eq!(next.updates.len(), 2_000);
    assert_eq!(next.authored_updates.len(), 4_000);
    for (i, update) in next.updates.iter().enumerate() {
        assert!(
            matches!(&update.target.kind, ExprKind::Name(name) if name == &format!("v_{i:05}"))
        );
        let ExprKind::Case(_, arms) = &update.value.kind else {
            panic!("conditional");
        };
        assert!(matches!(&arms[0].1.value.kind, ExprKind::Int(value) if value == &i.to_string()));
    }
}

#[test]
fn cost_instance_formatting_preserves_every_declaration() {
    let source = (0..5_000)
        .map(|i| format!("inst item_{i}=module(value=1)\n"))
        .collect::<String>();
    let formatted = talia::format::format_source(&source).unwrap();
    assert_eq!(formatted.lines().count(), 5_000);
    assert!(
        formatted
            .lines()
            .enumerate()
            .all(|(i, line)| line == format!("inst item_{i} = module(value = 1)"))
    );
}

#[test]
fn cost_deep_source_rendering_uses_one_output_buffer() {
    let mut expression = parser::parse_expression("deep.tal", "x").unwrap();
    for _ in 0..20_000 {
        expression = Expr {
            span: expression.span.clone(),
            kind: ExprKind::Unary("!".into(), Box::new(expression)),
        };
    }
    assert_eq!(
        talia::structure::expression_text(&expression),
        format!("{}x", "!".repeat(20_000))
    );
    drop(expression);
}

#[test]
fn cost_wide_record_construction_preserves_field_order() {
    let fields = (0..2_000)
        .map(|i| format!("field_{i}: Int"))
        .collect::<Vec<_>>()
        .join(", ");
    let values = (0..2_000)
        .map(|i| format!("field_{i}: {i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!(
        "type Wide {{ Wide({fields}) }}\nstate item: Wide\ninit {{ item = Wide({values}) }}\nstep {{ next {{}} }}\n"
    );
    let model = talia::check::check(parser::parse("wide.tal", &source).unwrap()).unwrap();
    let fields = model.records["Wide"].constructor_fields("Wide").unwrap();
    assert_eq!(fields.len(), 2_000);
    for (i, (name, ty)) in fields.iter().enumerate() {
        assert_eq!(name, &format!("field_{i}"));
        assert_eq!(model.types.show(*ty), "Int");
    }
}
