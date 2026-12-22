use super::*;
use std::sync::Arc;

#[test]
fn cost_list_bounds_reuse_nodes_and_separate_environments() {
    let checked = crate::check::check(
        crate::parser::parse(
            "bounds.tal",
            "state xs: List(Int)\ninit { xs = [] }\nstep { next {} }\nspec main {}\n",
        )
        .unwrap(),
    )
    .unwrap();
    let mut model = crate::backend::resolve::resolve(&checked).unwrap();
    let span = model.symbols[0].origin.clone();
    let ty = ValueType::List(Arc::new(ValueType::Int));
    let item = ExprId(model.expressions.len());
    model.expressions.push(super::super::core::Expression {
        kind: ExprKind::Literal(Literal::Int("0".into())),
        ty: ValueType::Int,
        effect: super::super::core::Effect::at(super::super::core::Level::Constant),
        origin: span.clone(),
    });
    let first = ExprId(model.expressions.len());
    model.expressions.push(super::super::core::Expression {
        kind: ExprKind::Builtin(Builtin::ListEmpty, vec![]),
        ty: ty.clone(),
        effect: super::super::core::Effect::at(super::super::core::Level::Constant),
        origin: span.clone(),
    });
    let mut previous = first;
    for _ in 0..20_000 {
        let id = ExprId(model.expressions.len());
        model.expressions.push(super::super::core::Expression {
            kind: ExprKind::Builtin(Builtin::ListAppend, vec![previous, item]),
            ty: ty.clone(),
            effect: super::super::core::Effect::at(super::super::core::Level::Constant),
            origin: span.clone(),
        });
        previous = id;
    }
    let state = model.states[0];
    let state_id = ExprId(model.expressions.len());
    model.expressions.push(super::super::core::Expression {
        kind: ExprKind::Name(state),
        ty,
        effect: super::super::core::Effect::at(super::super::core::Level::State),
        origin: span,
    });
    let mut analyzer = Analyzer::new(&model);
    for index in first.0..=previous.0 {
        let id = ExprId(index);
        assert!(!analyzer.has_free_local(id, &mut Vec::new()));
        analyzer
            .visit(id, &Env::default(), &BTreeMap::new())
            .unwrap();
        assert_eq!(
            analyzer
                .list_bound(id, &Env::default(), &BTreeMap::new())
                .unwrap(),
            index - first.0
        );
    }
    for bound in [2, 9, 2] {
        assert_eq!(
            analyzer
                .list_bound(state_id, &Env::default(), &BTreeMap::from([(state, bound)]))
                .unwrap(),
            bound
        );
    }
}
