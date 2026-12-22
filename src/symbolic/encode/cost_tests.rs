use super::tests::compile;
use super::*;

#[test]
fn cost_nested_constant_sort_keeps_authored_order() {
    let (_, compilation) =
        compile("state x: Bool\ninit { x = False }\nstep { next {} }\nspec main {}\n");
    let mut values = (0..20_000)
        .rev()
        .map(|i| {
            Constant::Set(
                std::sync::Arc::new(ValueType::Int),
                (0..32)
                    .rev()
                    .map(|j| Constant::Int((i * 32 + j).to_string()))
                    .collect(),
            )
        })
        .collect::<Vec<_>>();
    constant_order::sort(
        &mut values,
        |value| value,
        &compilation.source,
        &Default::default(),
    );
    for (i, value) in values.iter().enumerate() {
        let Constant::Set(_, items) = value else {
            unreachable!()
        };
        assert_eq!(items[0], Constant::Int((i * 32 + 31).to_string()));
    }
    let mut reference = values[..100].iter().rev().cloned().collect::<Vec<_>>();
    let mut actual = reference.clone();
    reference.sort_by(|a, b| constant_pick_order(a, b, &compilation.source));
    constant_order::sort(
        &mut actual,
        |value| value,
        &compilation.source,
        &Default::default(),
    );
    assert_eq!(actual, reference);
}
