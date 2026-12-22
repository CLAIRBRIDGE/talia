use super::*;

#[test]
fn closed_values_match_the_encoded_refinement() {
    let backend = Backend::configured();
    if crate::test_tools::skip_without(
        "Z3",
        backend.is_ok(),
        "closed_values_match_the_encoded_refinement",
    ) {
        return;
    }
    let backend = backend.unwrap();
    for (raw, ty, render) in [
        ("Int", "0..2", "{n}"),
        ("Color", "Color", "{color}"),
        ("Set(Int)", "Set(0..2)", "{{n}}"),
        ("Set(Set(Int))", "Set(Set(0..2))", "{{{n}}}"),
        ("Map(Int, Int)", "Map(0..2, 0..2)", "{{n}: {m}}"),
        ("Option(Int)", "Option(0..2)", "Some(value: {n})"),
        ("Slot", "Slot", "Slot(number: {n})"),
        ("List(Int)", "List(0..2)", "[{n}]"),
    ] {
        for n in -1..=3 {
            let value = render
                .replace("{n}", &n.to_string())
                .replace("{m}", &(2 - n).to_string())
                .replace("{color}", if n % 2 == 0 { "Red" } else { "Blue" });
            let source = format!(
                "type Color {{\nRed\nBlue\n}}\ntype Slot {{ Slot(number: 0..2) }}\nparam sample: {raw}\n\
                 const bounded: {ty} = sample\n\
                 state x: Int\ninit {{ x = 0 }}\nstep {{ next {{}} }}\n\
                 scenario chosen {{ sample = {value} }}\nspec main {{}}\n"
            );
            let (checked, compilation) = super::super::tests::compile(&source);
            let model = &compilation.source;
            let list_bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
            let mut encoder = Encoder::new(model, &checked, "chosen", &list_bounds).unwrap();
            let (id, body) = model
                .definitions
                .iter()
                .find_map(|definition| match definition.kind {
                    DefinitionKind::Value(body)
                        if model.symbol(definition.symbol).source_name == "bounded" =>
                    {
                        Some((definition.symbol, body))
                    }
                    _ => None,
                })
                .unwrap();
            let ty = model.symbol(id).ty.as_ref().unwrap();
            let refinement = model
                .refinements
                .get(&id)
                .unwrap_or(&core::Refinement::None);
            let mut locals = HashMap::new();
            let value = encoder.constant(body, &mut locals).unwrap();
            let expected = raw == "Color" || (0..=2).contains(&n);
            if raw != "Slot" {
                assert_eq!(
                    encoder.constant_fits(ty, refinement, &value, &mut locals),
                    expected,
                    "{source}"
                );
            }
            assert_eq!(
                encoder.closed_refinement_fits(refinement, &value, &mut locals),
                Some(expected),
                "{source}"
            );
            let term = constant_term(&value, model).unwrap();
            let mut environment = encoder.base_environment();
            let predicate = encoder
                .refinement_predicate(ty, refinement, &term, 0, &mut environment, "true")
                .unwrap();
            assert!(encoder.errors.is_empty(), "{source}");
            let mut solver = SmtSolver::start(&backend, 4_000, 2048, false).unwrap();
            encoder.declare_prelude(&mut solver).unwrap();
            encoder.declare_pending(&mut solver).unwrap();
            solver
                .assert(&format!("(not (= {predicate} {expected}))"))
                .unwrap();
            assert_eq!(solver.check_sat().unwrap(), Sat::Unsat, "{source}");
        }
    }
}
