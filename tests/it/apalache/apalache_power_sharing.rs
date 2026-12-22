use std::collections::BTreeMap;
use talia::backend::{
    core::SymbolId,
    tla::{self, Binary, Kind, Literal},
};
use talia::{backend, check, parser};

fn evaluate(module: &tla::Module, id: tla::Id, env: &mut BTreeMap<usize, i128>) -> i128 {
    match &module.expressions[id.0].kind {
        Kind::Literal(Literal::Int(value)) => value.parse().unwrap(),
        Kind::Name(SymbolId(symbol)) => env[symbol],
        Kind::Binary(Binary::Mul, left, right) => {
            evaluate(module, *left, env) * evaluate(module, *right, env)
        }
        Kind::Let { bindings, value } => {
            let mut env = env.clone();
            for (symbol, value) in bindings {
                let value = evaluate(module, *value, &mut env);
                env.insert(symbol.0, value);
            }
            evaluate(module, *value, &mut env)
        }
        other => panic!("unexpected power node {other:?}"),
    }
}

#[test]
fn apalache_power_sharing_regression() {
    for exponent in [8u32, u32::MAX] {
        let source = format!(
            "state n: Int\ninit {{ n = 1 }}\nstep {{ next {{}} }}\ninvariant safe {{ n ^ {exponent} == 1 }}\nspec main {{}}\n"
        );
        let checked = check::check(parser::parse("power.tal", &source).unwrap()).unwrap();
        let compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
        let module = &compilation.target;
        let (index, _) = module
            .expressions
            .iter()
            .enumerate()
            .find(
                |(_, node)| matches!(&node.kind, Kind::Let { bindings, .. } if bindings.len() > 1),
            )
            .unwrap();
        let state = compilation.source.states[0];
        for base in [-1, 0, 1] {
            let actual = evaluate(
                module,
                tla::Id(index),
                &mut BTreeMap::from([(state.0, base)]),
            );
            assert_eq!(actual, base.pow(exponent));
        }
        assert!(compilation.artifacts.source.len() < 30_000);
        let tlc = backend::compile(&checked, "Model").unwrap();
        assert!(tlc.artifacts.source.contains(&format!("^ {exponent}")));
    }
}
