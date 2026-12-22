use super::tests::compile;
use super::*;

pub(super) fn expression(model: &mut core::Model, kind: ExprKind, ty: ValueType) -> ExprId {
    let mut node = model.expressions[0].clone();
    node.kind = kind;
    node.ty = ty;
    let id = ExprId(model.expressions.len());
    model.expressions.push(node);
    id
}

#[test]
fn failed_constant_probes_restore_calls_quantifiers_and_set_maps_even_when_cached() {
    let (checked, compilation) = compile(
        "fn pair(a: Int, b: Int) -> Int { a + b }\nstate x: Int\ninit { x = 0 }\nstep { next {} }\ninvariant probes { pair(1, x) == 0 && (all q in {1} { q > x }) && ({q + x for q in {1}} == {1}) }\nspec main {}\n",
    );
    let model = &compilation.source;
    let bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
    let encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
    let probes = model
        .expressions
        .iter()
        .enumerate()
        .filter_map(|(index, expression)| {
            matches!(
                expression.kind,
                ExprKind::Call(..) | ExprKind::Quant { .. } | ExprKind::SetMap { .. }
            )
            .then_some(ExprId(index))
        })
        .collect::<Vec<_>>();
    assert!(probes.len() >= 3);
    for probe in probes {
        let mut locals = HashMap::new();
        for (index, symbol) in model.symbols.iter().enumerate() {
            if symbol.kind == core::SymbolKind::Local {
                locals.insert(SymbolId(index), Constant::Int("99".into()));
            }
        }
        let before = locals.clone();
        for _ in 0..2 {
            assert!(encoder.constant(probe, &mut locals).is_err());
            assert_eq!(locals, before, "probe {probe:?}");
        }
    }
}
