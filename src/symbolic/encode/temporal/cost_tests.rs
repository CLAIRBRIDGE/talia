use super::super::tests::compile;
use super::*;

#[test]
fn cost_temporal_equivalence_reuses_both_polarities() {
    let (checked, mut compilation) = compile(
        "state x: Bool\ninit { x = False }\nstep { next {} }\ntemporal safe { always { x == x } }\nspec main {}\n",
    );
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "safe")
        .unwrap();
    let property = compilation
        .source
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == "safe")
        .unwrap();
    let definition = compilation
        .source
        .definitions
        .iter()
        .position(|definition| definition.symbol.0 == property)
        .unwrap();
    let DefinitionKind::Value(mut root) = compilation.source.definitions[definition].kind else {
        unreachable!()
    };
    for _ in 0..40 {
        let mut node = compilation.source.expression(root).clone();
        node.kind = ExprKind::Binary(Binary::Equivalent, root, root);
        root = ExprId(compilation.source.expressions.len());
        compilation.source.expressions.push(node);
    }
    compilation.source.definitions[definition].kind = DefinitionKind::Value(root);
    let bounds = crate::backend::list_bounds::analyze(&compilation.source, Some(1)).unwrap();
    let mut encoder = Encoder::new(&compilation.source, &checked, "", &bounds).unwrap();
    let formula = encoder.temporal_formula(job).unwrap();
    assert!(formula.nodes.len() < 500);
    assert_eq!(formula.atoms.len(), 1);
}
