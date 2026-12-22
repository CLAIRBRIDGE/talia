use crate::support;
use std::time::{Duration, Instant};
use talia::{ast::DeclKind, check, parser};

#[test]
fn guard_dag_depth24_regression() {
    let depth = 24;
    let mut source = String::from("state n: Int\ninit { n = 0 }\n");
    source.push_str("action a0 { require n < 1\nnext {} }\n");
    for i in 1..=depth {
        source.push_str(&format!(
            "action a{i} {{ choose {{ a{}\na{} }} }}\n",
            i - 1,
            i - 1,
        ));
    }
    source.push_str(&format!(
        "step {{ next {{}} }}\ninvariant guard {{ enabled a{depth} }}\nspec main {{}}\n"
    ));
    let started = Instant::now();
    let checked = check::check(parser::parse("guard-diamond.tal", &source).unwrap()).unwrap();
    let elapsed = started.elapsed();
    let helpers = checked
        .declarations
        .iter()
        .filter(|declaration| declaration.name.starts_with("$enabled$"))
        .collect::<Vec<_>>();
    assert_eq!(helpers.len(), depth + 2);
    let mut edges = 0;
    for helper in helpers {
        let DeclKind::Fn(function) = &helper.kind else {
            panic!("expected helper")
        };
        let body = format!("{:?}", function.body);
        edges += body.matches("$enabled$").count();
        assert!(body.len() < 10_000, "{}", helper.name);
    }
    assert_eq!(edges, 2 * depth);
    eprintln!(
        "guard depth={depth}, helpers={}, elapsed={elapsed:?}",
        depth + 2
    );
    assert!(
        elapsed < Duration::from_secs(5),
        "normalization took {elapsed:?}"
    );
}

#[test]
fn plain_map_depth24_regression() {
    let started = Instant::now();
    let mut ty = String::from("Int");
    let mut value = String::from("0");
    for _ in 0..24 {
        ty = format!("Map(Int, {ty})");
        value = format!("{{0: {value}}}");
    }
    let source = format!(
        "state m: {ty}\ninit {{ m = {value} }}\nstep {{ next {{}} }}\ninvariant okay {{ True }}\nspec main {{}}\n"
    );
    let checked = check::check(parser::parse("nested-map.tal", &source).unwrap()).unwrap();
    for compilation in [
        talia::backend::compile(&checked, "Model").unwrap(),
        talia::backend::compile_apalache(&checked, "Model", Some(1)).unwrap(),
    ] {
        assert!(
            compilation.artifacts.source.contains("TaliaTypeOK == TRUE"),
            "{}",
            compilation.artifacts.source
        );
    }
    let elapsed = started.elapsed();
    eprintln!("map depth=24, runtime type traversals=0, elapsed={elapsed:?}");
    assert!(elapsed < Duration::from_secs(5), "{elapsed:?}");
}

#[test]
fn type_ok_keeps_nested_ranges_and_only_apalache_keeps_fixed_domains() {
    let source = "state plain: Map(Int, Int)\nstate fixed[1..2]: Int\nstate bounded: Map(Int, 0..3)\ninit { plain = {1: 9}\nfixed = {1: 7, 2: 8}\nbounded = {1: 2} }\nstep { next {} }\ninvariant okay { True }\nspec main {}\n";
    let checked = check::check(parser::parse("type-obligations.tal", source).unwrap()).unwrap();
    for (compilation, apalache) in [
        (talia::backend::compile(&checked, "Model").unwrap(), false),
        (
            talia::backend::compile_apalache(&checked, "Model", Some(1)).unwrap(),
            true,
        ),
    ] {
        let predicate = compilation
            .artifacts
            .source
            .split("TaliaTypeOK ==")
            .nth(1)
            .unwrap()
            .split("\n\n")
            .next()
            .unwrap();
        assert_eq!(
            predicate.contains("DOMAIN v_fixed"),
            apalache,
            "{predicate}"
        );
        assert_eq!(
            predicate.contains("DOMAIN v_bounded"),
            apalache,
            "{predicate}"
        );
        assert_eq!(predicate.contains("<= 3"), apalache, "{predicate}");
        assert!(!predicate.contains("v_plain"), "{predicate}");
        assert!(!predicate.contains("\\in Int"), "{predicate}");
    }
}

#[test]
fn filtered_pick_depth24_regression() {
    let predicate = format!("{}(x > 23)", "! ".repeat(24));
    let source = format!(
        "const picked = pick {{x in 1..100 | {predicate}}}\nstate n: Int\ninit {{ n = picked }}\nstep {{ next {{}} }}\ninvariant okay {{ n == 24 }}\nspec main {{}}\n"
    );
    let started = Instant::now();
    let checked = check::check(parser::parse("pick-depth.tal", &source).unwrap()).unwrap();
    let compilation = talia::backend::compile(&checked, "Model").unwrap();
    let text = &compilation.artifacts.source;
    let compact = text.split_whitespace().collect::<Vec<_>>().join(" ");
    assert_eq!(compact.matches(" > 23").count(), 1, "{text}");
    assert_eq!(text.matches("~").count(), 24, "{text}");
    assert!(text.contains("LET ") && text.contains("CHOOSE "), "{text}");
    assert!(!text.contains("\\E "), "{text}");
    let elapsed = started.elapsed();
    eprintln!("pick predicate depth=24, predicate copies=1, elapsed={elapsed:?}");
    assert!(elapsed < Duration::from_secs(5), "{elapsed:?}");
}

#[test]
fn partial_and_lazy_pick_predicates_keep_short_circuit_lowering() {
    for expression in [
        "pick {x in {1, 2} | x == 1 || 1 // (2 - x) > 0}",
        "choose_with_lazy(1 // 0)",
    ] {
        let helper = if expression.starts_with("choose_with_lazy") {
            "fn choose_with_lazy(n: Int) -> Int { pick {x in {1, 2} | x == 1 || n > 0} }\n"
        } else {
            ""
        };
        let source = format!(
            "{helper}const chosen = {expression}\nstate n: Int\ninit {{ n = chosen }}\nstep {{ next {{}} }}\nspec main {{}}\n"
        );
        let checked = check::check(parser::parse("partial-pick.tal", &source).unwrap()).unwrap();
        let compilation = talia::backend::compile(&checked, "Model").unwrap();
        assert!(
            compilation.artifacts.source.contains("\\E "),
            "{}",
            compilation.artifacts.source
        );
    }
}

mod tool_tlc;
