use crate::support;
use support::*;
use talia::{
    ast::{DeclKind, Expr, ExprKind},
    check, parser, trace,
};

#[test]
fn parameterized_type_declarations_parse_and_monomorphize_injectively() {
    let parsed = parser::parse("option-parse.tal", "type Box(a) {\n  Box(value: a)\n}\n").unwrap();
    assert_eq!(parsed[0].type_parameters.len(), 1);
    assert_eq!(parsed[0].type_parameters[0].name, "a");

    let model = check::check(parse_file(
        "tests/fixtures/contracts/parameterized_options.tal",
    ))
    .unwrap();
    assert!(check::warnings(&model).is_empty());
    let tuple = model.types.show(model.globals["tuple_value"]);
    let named_tuple = model.types.show(model.globals["named_tuple_value"]);
    assert_ne!(
        tuple, named_tuple,
        "tuple and user Tuple manglings must differ"
    );
    assert!(tuple.contains("__T"), "{tuple}");
    assert!(named_tuple.contains("__T"), "{named_tuple}");
    for declaration in model
        .declarations
        .iter()
        .filter(|declaration| declaration.synthetic_eval && declaration.name.contains("__T"))
    {
        assert!(
            declaration
                .name
                .chars()
                .all(|character| character.is_ascii_alphanumeric() || character == '_'),
            "{}",
            declaration.name
        );
        if let DeclKind::Message(constructors) = &declaration.kind {
            assert!(constructors.iter().all(|constructor| {
                constructor
                    .name
                    .starts_with(|character: char| character.is_ascii_uppercase())
            }));
        }
    }
    assert_eq!(
        trace::Value::Record(
            "Some".into(),
            vec![("value".into(), trace::Value::Atom("N1".into()))]
        )
        .human(),
        "Some(N1)"
    );
    assert_eq!(trace::Value::Record("None".into(), vec![]).human(), "None");
}

#[test]
fn parameterized_type_arguments_monomorphize_through_type_variables() {
    compile(parse_file(
        "tests/fixtures/contracts/parameterized_type_variable.tal",
    ))
    .unwrap();
}

#[test]
fn generic_callback_specialization_flows_through_two_generic_functions() {
    let source = r#"
type Box(a) { Box(value: a) }
fn unbox(value: Box(a)) -> a { value.value }
fn apply(op: fn(Box(a)) -> a, value: Box(a)) -> a { op(value) }
fn forward(op: fn(Box(a)) -> a, value: Box(a)) -> a { apply(op, value) }
fn run(value: Box(a)) -> a { forward(unbox, value) }
state result: Int
init { result = run(Box(value: 1)) }
step { next {} }
spec main {}
"#;
    let build = compile(parser::parse("callback-two-levels.tal", source).unwrap()).unwrap();
    assert!(
        build.source.matches("unbox__T0").count() >= 2,
        "specialized callback must be both declared and referenced:\n{}",
        build.source
    );
}

#[test]
fn generic_callback_gets_exactly_the_two_reached_specializations() {
    let source = r#"
type Box(a) { Box(value: a) }
fn unbox(value: Box(a)) -> a { value.value }
fn apply(op: fn(Box(a)) -> a, value: Box(a)) -> a { op(value) }
state number: Int
state flag: Bool
init {
  number = apply(unbox, Box(value: 1))
  flag = apply(unbox, Box(value: True))
}
step { next {} }
spec main {}
"#;
    let model = check::check(parser::parse("callback-two-types.tal", source).unwrap()).unwrap();
    let specializations = model
        .declarations
        .iter()
        .filter(|declaration| declaration.name.starts_with("unbox__T"))
        .collect::<Vec<_>>();
    assert_eq!(specializations.len(), 2);
    assert!(
        specializations
            .iter()
            .all(|declaration| declaration.synthetic_eval)
    );
}

#[test]
fn unreachable_generic_function_value_gets_no_specialization() {
    let source = r#"
type Box(a) { Box(value: a) }
fn unbox(value: Box(a)) -> a { value.value }
fn apply(op: fn(Box(a)) -> a, value: Box(a)) -> a { op(value) }
fn unused(value: Box(a)) -> a { apply(unbox, value) }
fn used(value: Box(a)) -> a { value.value }
state value: Int
init { value = used(Box(value: 1)) }
step { next {} }
spec main {}
"#;
    let parsed = parser::parse("callback-unreachable.tal", source).unwrap();
    let model = check::check(parsed.clone()).unwrap();
    assert!(model.declarations.iter().all(|declaration| {
        !declaration.name.starts_with("unbox__T")
            && !declaration.name.starts_with("apply__T")
            && !declaration.name.starts_with("unused__T")
    }));
    assert_eq!(
        model
            .declarations
            .iter()
            .filter(|declaration| declaration.name.starts_with("used__T"))
            .count(),
        1
    );
    compile(parsed).unwrap();
}

#[test]
fn recursive_generic_function_value_specialization_terminates() {
    let source = r#"
type Box(a) { Box(value: a) }
fn unbox(value: Box(a)) -> a { value.value }
fn recurse(op: fn(Box(a)) -> a, value: Box(a), remaining: Int) -> a {
  if remaining == 0 { op(value) } else { recurse(op, value, remaining - 1) }
}
fn run(value: Box(a)) -> a { recurse(unbox, value, 1) }
state result: Int
init { result = run(Box(value: 1)) }
step { next {} }
spec main {}
"#;
    let parsed = parser::parse("callback-recursion.tal", source).unwrap();
    let model = check::check(parsed.clone()).unwrap();
    assert_eq!(
        model
            .declarations
            .iter()
            .filter(|declaration| declaration.name.starts_with("recurse__T"))
            .count(),
        1
    );
    compile(parsed).unwrap();
}

#[test]
fn parameterized_type_errors_are_located_and_keep_owner_texts() {
    let error = |name: &str, source: &str| {
        check::check(parser::parse(name, source).unwrap())
            .map(|_| ())
            .unwrap_err()
    };
    let suffix = "\nstate value: Int\ninit { value = 0 }\nstep { next {} }\nspec main {}\n";
    for (name, declaration, expected) in [
        (
            "arity.tal",
            "state bad: Option(Int, Bool)",
            "type Option expects 1 type argument, but 2 were given",
        ),
        (
            "bare.tal",
            "state bad: Option",
            "type Option expects 1 type argument, but none were given; write Option(...)",
        ),
        (
            "unknown.tal",
            "type Box(a) { Box(value: b) }",
            "unknown type variable b; add it to the parameters: type Box(a, b)",
        ),
        (
            "duplicate-type-parameter.tal",
            "type Pair(a, a) { Pair(left: a, right: a) }",
            "duplicate type parameter a; give each its own name, as in type Pair(a, b)",
        ),
        (
            "unused.tal",
            "type Box(a) { Empty }",
            "type parameter a is not used in any constructor field",
        ),
        (
            "recursive.tal",
            "type Box(a) { Box(value: Box(a)) }",
            "recursive parameterized type Box is not supported yet",
        ),
        (
            "none.tal",
            "const missing = None",
            "cannot tell which Option this None is; use it where the type is declared, such as a typed state, parameter or fn result",
        ),
    ] {
        let diagnostic = error(name, &format!("{declaration}{suffix}"));
        assert_eq!(diagnostic.message, expected, "{name}");
        assert_eq!(diagnostic.span.file, name);
        assert!(diagnostic.span.line > 0 && diagnostic.span.column > 0);
    }
}

#[test]
fn parameterized_case_still_requires_every_constructor() {
    let source = "state value: Option(Int)\ninit { value = None }\nstep { next {} }\ninvariant incomplete { case value { None -> True } }\nspec main {}\n";
    let error = check::check(parser::parse("option-case.tal", source).unwrap())
        .map(|_| ())
        .unwrap_err();
    assert_eq!(error.message, "non-exhaustive case; missing Some");
}

#[test]
fn generic_functions_specialize_parameterized_types_per_call() {
    let source = "fn fallback(o: a?, default: a) -> a { o ?? default }\nfn unused(value: a) -> a? { None }\nstate number: Int\nstate flag: Bool\ninit { number = fallback(None, 1)\nflag = option.unwrap_or(None, True) }\nstep { next {} }\ninvariant values { number == 1 && flag }\nspec main {}\n";
    check::check(parser::parse("generic-options.tal", source).unwrap()).unwrap();
}

#[test]
fn lambda_tuple_positions_wait_for_the_callback_type() {
    compile(parse_file("tests/fixtures/folds/lambda-tuple-position.tal")).unwrap();
}

#[test]
fn lambda_record_fields_wait_for_the_callback_type() {
    for unrelated in ["", "type Other { Other(payload: Bool) }\n"] {
        let source = format!(
            "type Entry {{ Entry(payload: Int) }}\n{unrelated}fn apply(read: fn(Entry) -> Int, entry: Entry) -> Int {{ read(entry) }}\nstate entry: Entry\ninit {{ entry = Entry(payload: 1) }}\nstep {{ next {{}} }}\ninvariant payload {{ apply(fn(value) {{ value.payload }}, entry) == 1 }}\n"
        );
        check::check(parser::parse("lambda-record-field.tal", &source).unwrap()).unwrap();
    }
}

#[test]
fn a_range_in_a_function_type_is_a_compile_error() {
    for (signature, place) in [
        ("g: fn(0..1) -> Int, v: Int", "1:16"),
        ("g: fn(Int) -> 0..1, v: Int", "1:24"),
        ("g: fn(Set(0..1)) -> Int, v: Int", "1:20"),
    ] {
        let source = format!(
            "fn apply({signature}) -> Int {{ 0 }}\nstate x: Int\ninit {{ x = 0 }}\nstep {{ next {{}} }}\ninvariant p {{ x >= 0 }}\n"
        );
        let error = check::check(parser::parse("range-fn-type.tal", &source).unwrap())
            .map(|_| ())
            .unwrap_err()
            .to_string();
        assert!(error.contains(place), "{signature}: {error}");
        assert!(
            error.contains("a range in a function type is not checked yet"),
            "{signature}: {error}"
        );
    }
}

#[test]
fn a_range_on_an_update_parameter_compiles() {
    for (parameter, argument) in [("x: 0..1", "1"), ("x: Set(0..1)", "{1}"), ("x: Int", "1")] {
        let source = format!(
            "state n: Int\nupdate u({parameter}) {{ n' = n }}\ninit {{ n = 0 }}\nstep {{ next {{ u({argument}) }} }}\n"
        );
        check::check(parser::parse("range-update.tal", &source).unwrap())
            .unwrap_or_else(|error| panic!("{parameter}: {error}"));
    }
}

#[test]
fn lambda_parameterized_record_fields_wait_for_the_callback_type() {
    let source = "type Box(a) { Box(item: a) }\nfn apply(read: fn(Box(a)) -> a, value: Box(a)) -> a { read(value) }\nstate value: Box(Int)\ninit { value = Box(item: 1) }\nstep { next {} }\ninvariant item { apply(fn(box) { box.item }, value) == 1 }\n";
    check::check(parser::parse("lambda-parameterized-field.tal", source).unwrap()).unwrap();
}

#[test]
fn deferred_record_fields_resolve_from_the_inside_out() {
    let source = "type Inner { Inner(number: Int) }\ntype Outer { Outer(inner: Inner) }\nfn apply(read: fn(Outer) -> Int, value: Outer) -> Int { read(value) }\nstate value: Outer\ninit { value = Outer(inner: Inner(number: 1)) }\nstep { next {} }\ninvariant nested { apply(fn(outer) { outer.inner.number }, value) == 1 }\n";
    check::check(parser::parse("nested-deferred-field.tal", source).unwrap()).unwrap();
}

#[test]
fn unresolved_record_field_reports_the_receiver_at_the_field_read() {
    let source = "type Answer { Answer(answer: Int) }\nfn read(value) -> Int { value.answer }\nstate value: Int\ninit { value = 0 }\nstep { next {} }\n";
    let error = check::check(parser::parse("unresolved-field.tal", source).unwrap())
        .map(|_| ())
        .unwrap_err();
    assert_eq!(
        error.message,
        "cannot tell the type of value here; give value a type"
    );
    assert_eq!(error.span.file, "unresolved-field.tal");
    assert_eq!((error.span.line, error.span.column), (2, 25));
}

#[test]
fn core_option_constructors_keep_the_global_duplicate_error() {
    for constructor in ["Some(value: Int)", "None"] {
        let source = format!(
            "type Other {{ {constructor} }}\nstate value: Int\ninit {{ value = 0 }}\nstep {{ next {{}} }}\nspec main {{}}\n"
        );
        let error = check::check(parser::parse("duplicate-option.tal", &source).unwrap())
            .map(|_| ())
            .unwrap_err();
        let name = constructor.split(['(', ' ']).next().unwrap();
        assert_eq!(error.message, format!("ambiguous constructor {name}"));
    }
}

#[test]
fn option_shorthand_errors_use_canonical_option_type_text() {
    let source = "state value: Int?\ninit { value = None }\nstep { next {} }\ninvariant invalid { 1 in value }\nspec main {}\n";
    let error = check::check(parser::parse("option-type-text.tal", source).unwrap())
        .map(|_| ())
        .unwrap_err();
    assert!(error.message.contains("value is Option(Int)"), "{error}");
}

#[test]
fn option_payload_narrows_in_boolean_if_and_require_contexts() {
    let source = r#"
const keys = {0, 1}
state current: Int?
state parent[keys]: Int?
init {
  current = Some(1)
  parent |-> None
}
action keep {
  require current != None
  next { current' = Some(current.value) }
}
step { keep }
invariant implication { current != None => current.value == 1 }
invariant conjunction { option.has_value(current) && current.value == 1 }
invariant disjunction { current == None || current.value == 1 }
invariant conditional {
  if option.has_value(current) { current.value == 1 } else { True }
}
spec main {}
"#;
    check::check(parser::parse("narrowing.tal", source).unwrap()).unwrap();

    let invalid = r#"
const keys = {0, 1}
state parent[keys]: Int?
init { parent |-> None }
step { next {} }
invariant invalid { all n in keys { parent[n].value == 1 } }
spec main {}
"#;
    let error = check::check(parser::parse("narrowing-error.tal", invalid).unwrap())
        .map(|_| ())
        .unwrap_err();
    assert_eq!(
        error.message,
        "parent[n] may be None; test parent[n] != None first, or write parent[n] ?? default"
    );

    let primed = r#"
state value: Int?
init { value = Some(1) }
step { next {} }
invariant invalid { value != None => value'.value == 1 }
spec main {}
"#;
    let error = check::check(parser::parse("primed-narrowing-error.tal", primed).unwrap())
        .map(|_| ())
        .unwrap_err();
    assert_eq!(
        error.message,
        "value' may be None; test value' != None first, or write value' ?? default"
    );
}

#[test]
fn a_fair_call_with_a_frame_is_checked_and_not_a_panic() {
    let model = |frame: &str| {
        format!(
            "state selected: Int\nstate other: Int\ninit {{ selected = 0\n other = 0 }}\naction poke(d: Int) {{ next {{ selected' = d }} }}\nstep {{ poke(1) }}\nspec main {{\n  fair poke(1) on ({frame})\n}}\n"
        )
    };
    check::check(parser::parse("fair-call-frame.tal", &model("selected")).unwrap()).unwrap();
    let error = match check::check(parser::parse("fair-call-frame.tal", &model("other")).unwrap()) {
        Ok(_) => panic!("a frame that the action does not write must be an error"),
        Err(error) => error.message,
    };
    assert!(error.contains("other"), "{error}");
}

#[test]
fn single_field_patterns_are_positional_but_multi_field_patterns_stay_named() {
    let valid = r#"
state value: Int?
init { value = Some(1) }
step { next {} }
invariant positional { case value { Some(payload) -> payload == 1
None -> False } }
spec main {}
"#;
    check::check(parser::parse("positional-option.tal", valid).unwrap()).unwrap();

    let invalid = r#"
type Pair { Pair(left: Int, right: Int) }
state pair: Pair
init { pair = Pair(left: 1, right: 2) }
step { next {} }
invariant positional { case pair { Pair(a, b) -> a == b } }
spec main {}
"#;
    let error = check::check(parser::parse("positional-pair.tal", invalid).unwrap())
        .map(|_| ())
        .unwrap_err();
    assert_eq!(
        error.message,
        "constructor Pair has several fields; write Pair(left: a, right: b)"
    );
}

#[test]
fn infers_simple_without_scenario_specialization() {
    let model = check::check(simple()).unwrap();
    assert_eq!(model.types.show(model.globals["worker_count"]), "Int");
    assert_eq!(model.types.show(model.globals["phase"]), "Map(Int, Phase)");
    assert_eq!(
        model.types.show(model.globals["published"]),
        "Map(Int, Bool)"
    );
    assert_eq!(
        model.types.show(model.globals["everyone_finished"]),
        "fn(Map(Int, Phase)) -> Bool"
    );
}

#[test]
fn rejects_shadowing_and_builtin_redefinition() {
    reject_fixture("builtin-redefinition", "builtin name cannot be redeclared");
}

#[test]
fn fairness_diagnostics_name_the_source_error() {
    for (fixture, message) in [
        ("fairness-unknown", "unknown name absent"),
        ("fairness-wrong-arity", "wrong argument count for advance"),
    ] {
        reject_fixture(fixture, message);
    }
}

#[test]
fn fairness_instances_are_constant_step_choices() {
    for (fixture, message) in [
        (
            "fairness-state-argument",
            "fairness instance arguments must be constant expressions; selected reads state",
        ),
        (
            "fairness-state-domain",
            "a relevant choose domain depends on current state",
        ),
        (
            "fairness-inferred-state-domain",
            "a relevant choose domain depends on current state",
        ),
    ] {
        reject_fixture(fixture, message);
    }
    let error = compile(parse_file(
        "tests/fixtures/contracts/fair_instance_not_step_choice.tal",
    ))
    .map(|_| ())
    .expect_err("fairness instance outside step choices");
    assert_eq!(
        error.message,
        "poke(99) is not a step choice; step chooses poke with d in 1..2"
    );
    compile(parse_file(
        "tests/fixtures/contracts/fair_instance_choice.tal",
    ))
    .expect("fairness instance selected by step");

    let literal_branches = |fair| {
        format!(
            "state selected: Int\ninit {{ selected = 0 }}\naction pick(value: Int) {{ next {{ selected' = value }} }}\nstep {{ choose {{\n  pick(1)\n  pick(2)\n}} }}\nspec main {{ fair pick({fair}) }}\n"
        )
    };
    compile(talia::parser::parse("literal-fair.tal", &literal_branches(2)).unwrap())
        .expect("checker searches every literal-call branch");
    let error = compile(talia::parser::parse("literal-unfair.tal", &literal_branches(99)).unwrap())
        .map(|_| ())
        .expect_err("no literal-call branch selects 99");
    assert!(error.message.contains("pick(99) is not a step choice"));
}

#[test]
fn fairness_instances_in_nested_choices_use_constant_set_operators() {
    let source = r#"
param left: Set(String)
param right: Set(String)
const actors = left union right
state selected: String
init { selected = "a" }
action poke(actor: String) { next { selected' = actor } }
step { choose actor in actors { choose { poke(actor) } } }
scenario sample {
  left = {"a"}
  right = {"b"}
}
spec main {
  run sample
  fair poke("a")
}
"#;
    compile(talia::parser::parse("fair-union.tal", source).unwrap()).unwrap();
    let invalid = source.replace("fair poke(\"a\")", "fair poke(\"c\")");
    let error = compile(talia::parser::parse("fair-union-invalid.tal", &invalid).unwrap())
        .map(|_| ())
        .expect_err("instance outside both constant sets");
    assert!(error.message.contains("is not a step choice"), "{error}");
}

#[test]
fn scenarios_cannot_coerce_or_override_declarations() {
    for (fixture, message) in [
        ("scenario-wrong-type", "incompatible types"),
        ("scenario-const", "only declared parameters"),
        ("scenario-state", "only declared parameters"),
        ("scenario-missing", "missing required parameter"),
        (
            "scenario-unresolved",
            "cannot infer a complete type for unused",
        ),
    ] {
        reject_fixture(fixture, message);
    }
}

#[test]
fn rejects_incomplete_cases_and_overlapping_updates() {
    reject_fixture("nonexhaustive-case", "non-exhaustive");
    reject_fixture("duplicate-write", "overlapping updates");
    reject_fixture("whole-map-overlap", "overlapping updates");
}

#[test]
fn collection_builtins_instantiate_fresh_types() {
    let model = check::check(fixture("valid/builtin-freshness")).unwrap();
    for (name, expected) in [
        ("integer_map", "Map(Int, Int)"),
        ("boolean_map", "Map(Bool, Bool)"),
        ("integer_empty", "Set(Int)"),
        ("boolean_empty", "Set(Bool)"),
    ] {
        assert_eq!(model.types.show(model.globals[name]), expected, "{name}");
    }
}

#[test]
fn generic_functions_instantiate_per_call_and_report_conflicts() {
    let source = "fn identity(value: a) -> a { value }\nstate number: Int\nstate flag: Bool\ninit { number = identity(1)\nflag = identity(True) }\nstep { next {} }\nspec main {}\n";
    let model = check::check(parser::parse("generic-identity.tal", source).unwrap()).unwrap();
    assert_eq!(model.types.show(model.globals["identity"]), "fn(a) -> a");
    assert_eq!(model.types.show(model.globals["number"]), "Int");
    assert_eq!(model.types.show(model.globals["flag"]), "Bool");

    let conflict = "fn same(left: k, right: k) -> k { left }\nstate value: Int\ninit { value = same(1, \"two\") }\nstep { next {} }\nspec main {}\n";
    let error = check::check(parser::parse("generic-conflict.tal", conflict).unwrap())
        .map(|_| ())
        .unwrap_err();
    assert_eq!(error.span.line, 3);
    assert_eq!(
        error.message,
        "type variable k is Int from argument 1 but String from argument 2"
    );

    let unbound = "fn invent(value: Int) -> a { value }\nstate value: Int\ninit { value = 0 }\nstep { next {} }\nspec main {}\n";
    let error = check::check(parser::parse("generic-unbound.tal", unbound).unwrap())
        .map(|_| ())
        .unwrap_err();
    assert_eq!(
        error.message,
        "type variable a in the return type must appear in a parameter"
    );

    let functions = check::check(fixture("valid/generic-functions")).unwrap();
    assert_eq!(
        functions.types.show(functions.globals["range"]),
        "fn(Map(k, v)) -> Set(v)"
    );
    assert_eq!(
        functions.types.show(functions.globals["nested"]),
        "fn(Map(k, List(v))) -> (Set(k), List(v))"
    );
    check::check(fixture("valid/generic-recursion")).unwrap();

    for (fixture_name, expected) in [
        (
            "generic-conflict",
            "type variable k is Int from argument 1 but String from argument 2",
        ),
        (
            "generic-unbound-return",
            "type variable a in the return type must appear in a parameter",
        ),
    ] {
        reject_fixture(fixture_name, expected);
    }

    for source in [
        "state value: a\ninit { value = 0 }\nstep { next {} }\nspec main {}\n",
        "state value: Int\ninit { value = 0 }\naction keep(input: a) { next {} }\nstep { keep(0) }\nspec main {}\n",
    ] {
        let error = check::check(parser::parse("nongeneric-position.tal", source).unwrap())
            .map(|_| ())
            .unwrap_err();
        assert_eq!(error.message, "unsupported type a");
    }
}

#[test]
fn higher_order_function_parameters_unify_named_functions_and_lambdas() {
    let model = check::check(fixture("valid/higher-order-functions")).unwrap();
    assert_eq!(
        model.types.show(model.globals["fold_function"]),
        "fn(Map(k, v), fn(a, v) -> a, a) -> a"
    );
    assert_eq!(
        model.types.show(model.globals["forward"]),
        "fn(fn(a) -> b, a) -> b"
    );
}

#[test]
fn set_library_and_scenario_collection_types_are_inferred() {
    let sets = check::check(parse_file("tests/fixtures/contracts/set_library.tal")).unwrap();
    assert_eq!(sets.types.show(sets.globals["logs"]), "Set(Log)");
    assert_eq!(sets.types.show(sets.globals["team_numbers"]), "Set(Int)");
    assert_eq!(sets.types.show(sets.globals["chosen"]), "Set(Log)");
    assert_eq!(sets.types.show(sets.globals["cursor"]), "Map(Log, Int)");

    let scenarios = check::check(parse_file(
        "tests/fixtures/contracts/scenario_parameters.tal",
    ))
    .unwrap();
    assert_eq!(scenarios.types.show(scenarios.globals["ids"]), "Set(Int)");
    assert_eq!(
        scenarios.types.show(scenarios.globals["modes"]),
        "Set(Mode)"
    );
}

#[test]
fn record_fields_and_list_elements_are_inferred() {
    let records = check::check(parse_file("tests/fixtures/contracts/records.tal")).unwrap();
    assert_eq!(records.types.show(records.globals["reply"]), "Reply");
    assert_eq!(records.types.show(records.globals["replies"]), "Set(Reply)");
    assert_eq!(
        records.types.show(records.globals["by_process"]),
        "Map(Int, Reply)"
    );
    let reply = &records.records["Reply"];
    assert_eq!(
        reply
            .fields
            .iter()
            .map(|(name, ty)| format!("{name}: {}", records.types.show(*ty)))
            .collect::<Vec<_>>(),
        ["process: Int", "code: Code", "readable: Bool"]
    );

    let lists = check::check(parse_file("tests/fixtures/contracts/lists.tal")).unwrap();
    assert_eq!(lists.types.show(lists.globals["values"]), "List(Int)");
    assert_eq!(lists.types.show(lists.globals["four"]), "List(Int)");

    let inferred = talia::parser::parse(
        "inferred-record.tal",
        "type Pair {\n  Pair(left, right)\n}\nstate pair: Pair\ninit { pair = Pair(right: True, left: 1) }\nstep { next {} }\n",
    )
    .unwrap();
    let inferred = check::check(inferred).unwrap();
    assert_eq!(
        inferred.records["Pair"]
            .fields
            .iter()
            .map(|(name, ty)| format!("{name}: {}", inferred.types.show(*ty)))
            .collect::<Vec<_>>(),
        ["left: Int", "right: Bool"]
    );
}

#[test]
fn constructor_puns_desugar_and_keep_field_first_diagnostics() {
    let checked = check::check(fixture("valid/constructor-punning")).unwrap();
    let all_bare = checked
        .declarations
        .iter()
        .find(|declaration| declaration.name == "all_bare")
        .unwrap();
    assert!(matches!(
        &all_bare.kind,
        DeclKind::Const(Expr {
            kind: ExprKind::Record { fields, .. },
            ..
        }, _) if fields.len() == 3
    ));

    for (fixture, message) in [
        (
            "constructor-pun-not-field",
            "no field named a in Accepted\nhelp: fields in Accepted: acceptor, ballot, value",
        ),
        ("constructor-pun-unbound", "unknown name acceptor"),
        (
            "constructor-pun-duplicate",
            "repeated record field acceptor",
        ),
    ] {
        reject_fixture(fixture, message);
    }
}

#[test]
fn message_patterns_bind_fields_and_report_message_specific_errors() {
    let messages = check::check(fixture("valid/message-patterns")).unwrap();
    assert_eq!(messages.types.show(messages.globals["message"]), "Message");
    assert_eq!(messages.records["Message"].constructors.len(), 3);

    for (fixture, message) in [
        (
            "message-pattern-missing-fields",
            "constructor pattern Promise is missing fields: accepted",
        ),
        (
            "message-field-access",
            "help: use case to match Prepare or Promise",
        ),
        (
            "message-copy",
            "record copy is not available on multi-constructor type Message",
        ),
        (
            "message-tag-field",
            "field name tag is reserved for multi-constructor types",
        ),
        ("message-nonexhaustive", "non-exhaustive case; missing Ack"),
    ] {
        reject_fixture(fixture, message);
    }
}

#[test]
fn scenario_collection_bindings_report_type_and_constructor_errors() {
    reject_fixture("set-mismatched-elements", "incompatible types");
    reject_fixture("scenario-set-wrong-type", "incompatible types");
    reject_fixture(
        "scenario-unknown-constructor",
        "unknown enum constructor PerQueri",
    );
}

#[test]
fn rejects_invalid_builtin_usage_and_state_dependencies() {
    for (name, message) in [
        (
            "builtin-arity-before-arguments",
            "wrong argument count for min",
        ),
        ("builtin-map-key", "incompatible types"),
        ("function-value", "function values cannot be compared"),
        (
            "function-state",
            "function values cannot be stored in state",
        ),
        ("function-set", "function values cannot be stored in a set"),
        ("function-map", "function values cannot be stored in a map"),
        ("shadowed-builtin", "incompatible types"),
        ("inconsistent-update", "incompatible types"),
        ("state-dependent-constant", "cannot depend on current state"),
    ] {
        reject_fixture(name, message);
    }
}

#[test]
fn value_quantifiers_accept_boolean_sets_lists_and_computed_values() {
    let source = r#"
state flags: Set(Bool)
init { flags = {True, False} }
step { next {} }
invariant set_literal { !all {True, False} && any {True, False} }
invariant list_literal { !all [True, False] && any [True, False] }
invariant state_value { !all flags && any flags }
invariant computed_set { all set.union({True}, {True}) }
invariant computed_list { any list.append([False], True) }
spec main {}
"#;
    let declarations = parser::parse("value-quantifiers.tal", source).unwrap();
    check::check(declarations).unwrap();
}

#[test]
fn value_quantifiers_reject_non_boolean_or_non_collection_values() {
    for (value, message) in [
        ("{1, 2}", "incompatible types"),
        ("[1, 2]", "incompatible types"),
        ("1", "all needs a Set(Bool) or List(Bool)"),
        ("{:}", "all needs a Set(Bool) or List(Bool)"),
    ] {
        let source = format!(
            "state ready: Bool\ninit {{ ready = True }}\nstep {{ next {{}} }}\ninvariant bad {{ all {value} }}\nspec main {{}}\n"
        );
        let declarations = parser::parse("bad-value-quantifier.tal", &source).unwrap();
        let error = match check::check(declarations) {
            Ok(_) => panic!("accepted {value}"),
            Err(error) => error,
        };
        assert!(error.message.contains(message), "{value}: {error}");
    }
}

#[test]
fn honest_syntax_limits_name_the_accepted_form() {
    let init = parser::parse(
        "init-read.tal",
        "state source: Int\nstate copy: Int\ninit { source = 0\ncopy = source }\nstep { next {} }\n",
    )
    .unwrap();
    assert_eq!(
        check::check(init).map(|_| ()).unwrap_err().message,
        "an init value cannot read state; use a const or let"
    );

    let case = parser::parse(
        "case-pattern.tal",
        "state value: Int\ninit { value = 0 }\nstep { next {} }\ninvariant valid { case value { Zero -> True } }\n",
    )
    .unwrap();
    assert_eq!(
        check::check(case).map(|_| ()).unwrap_err().message,
        "a case pattern is an enum constructor, True, False or _"
    );

    let step = parser::parse(
        "step-line.tal",
        "state value: Int\ninit { value = 0 }\nstep { value + 1 }\n",
    )
    .unwrap();
    assert_eq!(
        check::check(step).map(|_| ()).unwrap_err().message,
        "a step line must call an action or a branch"
    );
}

#[test]
fn fixed_domain_state_maps_use_indexed_updates() {
    let error = compile(parse_file(
        "tests/fixtures/contracts/functional_domain_violation.tal",
    ))
    .map(|_| ())
    .expect_err("map.insert on fixed-domain state");
    assert_eq!(
        error.message,
        "flags has a fixed key set; write one key with flags[k] = v"
    );
    assert_eq!((error.span.line, error.span.column), (3, 35));
}

#[test]
fn discarded_parameters_keep_distinct_positional_bindings() {
    let build = compile(parse_file(
        "tests/fixtures/contracts/discard_parameters.tal",
    ))
    .unwrap();
    for name in ["def_ignored", "action_preserve"] {
        let signature = build
            .source
            .lines()
            .find(|line| line.starts_with(name))
            .unwrap();
        let parameters = signature
            .split_once('(')
            .unwrap()
            .1
            .split_once(')')
            .unwrap()
            .0;
        let names: Vec<_> = parameters.split(", ").collect();
        assert_eq!(names.len(), 2);
        assert_ne!(names[0], names[1], "{signature}");
    }
}

#[test]
fn invalid_recursion_and_stateful_initialization_are_not_approximated() {
    for (name, message) in [
        ("recursive-helper", "must shrink a parameter"),
        (
            "mutual-recursion",
            "mutual recursion is unsupported; only direct self-recursion is supported",
        ),
        (
            "state-dependent-init-helper",
            "an init value cannot read state; use a const or let",
        ),
        (
            "state-dependent-assumption",
            "cannot depend on current state",
        ),
        (
            "unicode-string",
            "string character U+0E44 is unsupported by the current TLA+ backend",
        ),
    ] {
        reject_fixture(name, message);
    }
}

#[test]
fn duplicate_bindings_and_case_coverage_have_diagnostics() {
    for (name, message) in [
        ("duplicate-parameter", "duplicate parameter"),
        ("duplicate-constructor", "ambiguous constructor"),
        ("duplicate-case", "duplicate case pattern"),
        ("wildcard-not-last", "wildcard must be the last"),
        ("empty-case", "non-exhaustive case"),
    ] {
        reject_fixture(name, message);
    }
}
