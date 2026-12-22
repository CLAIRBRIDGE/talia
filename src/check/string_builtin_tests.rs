use super::*;

const MAKE_STRINGS: &[&str] = &[];

fn checker() -> Checker<'static> {
    let model = crate::check::check(
        crate::parser::parse(
            "strings.tal",
            "state x: Int\ninit { x = 0 }\nstep { next {} }\n",
        )
        .unwrap(),
    )
    .unwrap();
    Checker {
        declarations: &[],
        model,
        indices: BTreeMap::new(),
        cases: vec![],
        prime_context: PrimeContext::Forbidden,
        deferred: vec![],
        ordered_types: vec![],
        checking_function: None,
        checking_action: None,
        enabled_allowed: false,
        synthetic_eval: false,
        let_values: ScopeMap::new(),
        record_schemas: BTreeMap::new(),
        narrowed_options: FactSet::default(),
        parameterized_constructor_uses: vec![],
        unreachable_uses: vec![],
        map_literals: BTreeMap::new(),
        step_names: BTreeSet::new(),
    }
}

fn builtin_names() -> BTreeSet<&'static str> {
    let source = include_str!("builtins.rs");
    let mut names = BTreeSet::from(["all", "any", "min", "max"]);
    for (start, _) in source.match_indices('"') {
        let rest = &source[start + 1..];
        let length = rest
            .find(|c: char| !(c.is_ascii_lowercase() || c == '.' || c == '_'))
            .unwrap_or(rest.len());
        let name = &rest[..length];
        if rest[length..].starts_with('"')
            && name.contains('.')
            && !name.starts_with('.')
            && !name.ends_with('.')
            && !name.ends_with(".rs")
        {
            names.insert(name);
        }
    }
    names
}

#[test]
fn no_builtin_makes_a_string() {
    let names = builtin_names();
    assert!(
        names.len() > 50 && names.contains("set.pick") && names.contains("list.first"),
        "{names:?}"
    );
    let span = Span {
        file: "strings.tal".into(),
        line: 1,
        column: 1,
        start: 0,
        end: 0,
        node: None,
    };
    for name in names {
        let mut checker = checker();
        let arity = builtin_arity(name).unwrap_or(2);
        let arguments = (0..arity)
            .map(|_| checker.model.types.fresh())
            .collect::<Vec<_>>();
        let result = checker
            .builtin_types(name, &arguments, &span)
            .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        let shown = checker.model.types.show(result);
        assert!(
            MAKE_STRINGS.contains(&name) || !shown.contains("String"),
            "the builtin {name} gives {shown}: add each String it makes to \
             Model::string_literals (backend/resolve.rs) and to MAKE_STRINGS"
        );
    }
}

#[test]
fn a_sum_of_strings_is_a_type_error() {
    let model = |value: &str| {
        let source = format!("state s: String\ninit {{ s = {value} }}\nstep {{ next {{}} }}\n");
        crate::check::check(crate::parser::parse("sum.tal", &source).unwrap())
    };
    assert!(model("\"a\"").is_ok());
    assert!(model("\"a\" + \"b\"").is_err());
}
