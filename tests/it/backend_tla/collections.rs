use crate::support;

use std::time::Duration;
use support::parse_file;
use talia::{
    backend, backend::core, check, explore, format::format_checked, modules, parser, symbolic,
    trace,
};

fn tla_definition<'a>(source: &'a str, name: &str) -> &'a str {
    let start = source
        .find(&format!("{name} =="))
        .unwrap_or_else(|| panic!("missing TLA+ definition {name}"));
    source[start..].split("\n\n").next().unwrap()
}

#[test]
fn existing_simple_sources_still_parse_on_the_default_test_stack() {
    let mut declarations = parse_file("examples/public/drafts/simple.tal");
    declarations.extend(parse_file("examples/public/drafts/simple-execution.tal"));
    assert!(!declarations.is_empty());
}

#[test]
fn collection_syntax_checks_and_lowers_to_structural_tla() {
    let declarations = parse_file("tests/fixtures/contracts/collections_syntax.tal");
    let checked = check::check(declarations).unwrap();
    let build = backend::emit(&checked, "Model").unwrap();
    for spelling in [
        "{1, 2}",
        "<<1, 2>>",
        "(0 :> TRUE @@ 1 :> FALSE)",
        "\\cup",
        "\\cap",
        "\\subseteq",
        "SUBSET",
        "Cardinality",
    ] {
        assert!(
            build.source.contains(spelling),
            "missing {spelling}: {}",
            build.source
        );
    }
}

#[test]
fn scenario_constant_names_have_the_literal_only_error() {
    let declarations = parse_file("tests/compiler/fixtures/invalid/scenario-constant-value.tal");
    let error = check::check(declarations).map(|_| ()).unwrap_err();
    assert_eq!(
        error.message,
        "scenario values must be literals; max_workers is a constant (value 5)"
    );
}

#[test]
fn deferred_prefix_free_calls_report_unknown_and_wrong_selectors() {
    let unknown = parser::parse(
        "unknown.tal",
        "fn has(xs, x) { contains(xs, x) }\nstate ready: Bool\ninit { ready = False }\nstep { next {} }\n",
    )
    .unwrap();
    let error = check::check(unknown).map(|_| ()).unwrap_err();
    assert_eq!(
        error.message,
        "contains: cannot tell whether xs is a set or a list here; give xs a type"
    );

    let wrong = parser::parse(
        "wrong.tal",
        "const count = 1\nconst bad = contains(count, 1)\nstate ready: Bool\ninit { ready = False }\nstep { next {} }\n",
    )
    .unwrap();
    let error = check::check(wrong).map(|_| ()).unwrap_err();
    assert_eq!(
        error.message,
        "contains needs a set or a list; count is Int"
    );

    for (expression, message) in [
        (
            "range(True, 1)",
            "range needs an integer; this value is Bool",
        ),
        (
            "unwrap_or(1, 2)",
            "unwrap_or needs an option; this value is Int",
        ),
        (
            "map(1, fn(value) { value })",
            "map needs a set, a list, or an option; this value is Int",
        ),
        (
            "bounded([1], 1)",
            "bounded needs a set; this value is List(Int)",
        ),
    ] {
        let source = format!(
            "const bad = {expression}\nstate ready: Bool\ninit {{ ready = False }}\nstep {{ next {{}} }}\n"
        );
        let error = check::check(parser::parse("wrong-new-selector.tal", &source).unwrap())
            .map(|_| ())
            .unwrap_err();
        assert_eq!(error.message, message);
    }
}

#[test]
fn authored_functions_win_and_record_size_wins_over_collection_size() {
    let source = "type Box {\n  Box(size: Int)\n}\nfn contains(values: Set(Int), value: Int) -> Bool { False }\nfn filter(values: List(Int), value: Int) -> Int { list.first(values) - value }\nfn map(values: List(Int), value: Int) -> Int { list.first(values) + value }\nconst box = Box(size: 7)\nconst authored = contains({1}, 1)\nconst authored_filter = filter([3], 2)\nconst authored_map = map([1], 2)\nconst field = box.size\nstate ready: Bool\ninit { ready = False }\nstep { next {} }\n";
    let checked = check::check(parser::parse("priority.tal", source).unwrap()).unwrap();
    let resolved = backend::resolve::resolve(&checked).unwrap();
    assert!(resolved.expressions.iter().any(|expression| {
        matches!(&expression.kind, core::ExprKind::Field(_, field) if field == "size")
    }));
    assert!(
        resolved
            .definitions
            .iter()
            .any(|definition| { resolved.symbol(definition.symbol).source_name == "contains" })
    );
    for name in ["filter", "map"] {
        assert!(resolved.expressions.iter().any(|expression| {
            matches!(
                expression.kind,
                core::ExprKind::Call(symbol, _)
                    if resolved.symbol(symbol).source_name == name
            )
        }));
    }
}

#[test]
fn authored_max_wins_over_the_integer_and_collection_builtins() {
    let source = "fn max(left: Int, right: Int) -> Int { left + right }\nconst total = max(2, 3)\nstate ready: Bool\ninit { ready = True }\nstep { next {} }\ninvariant authored { total == 5 }\nspec main {}\n";
    let provider = modules::FileMapProvider::new(std::collections::BTreeMap::from([(
        "authored-max.tal".into(),
        source.into(),
    )]))
    .unwrap();
    let project = modules::load(&provider, "authored-max.tal").unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let authored = report
        .jobs
        .iter()
        .find(|job| job.property == "authored")
        .unwrap_or_else(|| panic!("no job authored: {report:#?}"));
    assert_eq!(authored.actual, trace::Actual::Holds, "{report:#?}");
}

#[test]
fn unprefixed_library_calls_match_prefixed_calls_natively() {
    let path = "tests/fixtures/contracts/unprefixed_library.tal";
    let source = std::fs::read_to_string(path).unwrap();
    assert_eq!(format_checked(path, &source).unwrap(), source);
    let checked = check::check(parser::parse(path, &source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::Holds),
        "{report:#?}"
    );
}

#[test]
fn mixed_set_operators_require_parentheses() {
    for (expression, first, second) in [
        ("a union b - c", "(a union b) - c", "a union (b - c)"),
        (
            "a union b intersect c",
            "(a union b) intersect c",
            "a union (b intersect c)",
        ),
    ] {
        let source = format!(
            "const a: Set(Int) = {{1}}\nconst b: Set(Int) = {{2}}\nconst c: Set(Int) = {{3}}\nconst bad = {expression}\n"
        );
        let error = match check::check(parser::parse("mixed.tal", &source).unwrap()) {
            Ok(_) => panic!("mixed set operators unexpectedly checked"),
            Err(error) => error,
        };
        assert!(
            error
                .message
                .contains("mixed set operators need parentheses"),
            "{error}"
        );
        assert!(error.message.contains(first), "{error}");
        assert!(error.message.contains(second), "{error}");
    }
}

#[test]
fn set_subtraction_errors_name_the_new_spellings() {
    let element = "const active: Set(Int) = {1}\nconst n = 1\nconst bad = active - n\n";
    let error = match check::check(parser::parse("element.tal", element).unwrap()) {
        Ok(_) => panic!("set minus element unexpectedly checked"),
        Err(error) => error,
    };
    assert!(error.message.contains("write active - {n}"), "{error}");

    let old_source = ["const bad = {1} mi", "nus {1}\n"].concat();
    let old = parser::parse("minus.tal", &old_source).unwrap_err();
    assert!(!old.message.is_empty());
}

#[test]
fn exclusive_conditional_indexed_writes_do_not_overlap() {
    let source = r#"
type Key {
  A
  B
}
state values[Key]: 0..1
init { values = {key in Key |-> 1} }
action clear {
  next {
    if True {
      values'[B] = 0
    } else {
      values'[if False { A } else { B }] = 1
    }
  }
}
step { clear }
invariant in_range { values[B] in 0..1 }
spec main {}
"#;
    let checked = check::check(parser::parse("conditional-indexed.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report.jobs.iter().all(|job| job.error.is_none()),
        "{report:#?}"
    );
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.property == "in_range")
            .unwrap()
            .actual,
        trace::Actual::Holds
    );
}

#[test]
fn let_bindings_are_substituted_inside_every_collection_form() {
    let source = r#"
fn set_literal() { let value = 1
  {value} }
fn list_literal() { let value = 1
  [value] }
fn map_literal() { let key = 1
  let value = True
  {key: value} }
fn map_from_keys() { let keys = {1}
  let value = True
  {key in keys |-> value} }
fn set_filter() { let values = {1, 2}
  let limit = 1
  {value in values | value > limit} }
fn set_image() { let values = {1, 2}
  let increment = 1
  {value + increment for value in values} }
fn map_update() { let original = {0: False}
  let key = 1
  let value = True
  {..original, key: value} }
fn list_slice() { let values = [1, 2]
  let start = 1
  values[start:] }
state ready: Bool
init { ready = False }
step { next {} }
"#;
    let checked = check::check(parser::parse("collection-lets.tal", source).unwrap()).unwrap();
    backend::resolve::resolve(&checked).unwrap();
}

#[test]
fn list_comprehensions_parse_format_typecheck_and_run_natively() {
    let path = "tests/fixtures/contracts/list_comprehensions.tal";
    let source = std::fs::read_to_string(path).unwrap();
    let formatted = format_checked(path, &source).unwrap();
    assert_eq!(format_checked(path, &formatted).unwrap(), formatted);

    let checked = check::check(parser::parse(path, &source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    assert!(compilation.artifacts.source.contains("SelectSeq("));
    assert!(compilation.artifacts.source.contains("TaliaListOp_"));
    assert!(tla_definition(&compilation.artifacts.source, "def_imaged").contains("|->"));
    assert!(
        compilation
            .artifacts
            .source
            .contains("TaliaListComprehensionFold(")
    );
    assert!(compilation.artifacts.source.contains("LET TaliaListFold_"));
    assert!(
        !compilation
            .artifacts
            .source
            .contains("RECURSIVE TaliaListComprehensionFold")
    );
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::Holds),
        "{report:#?}"
    );

    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    assert!(apalache.artifacts.source.contains("ApaFoldSeqLeft("));
    assert!(apalache.artifacts.source.contains("TaliaListOp_"));
    assert!(
        apalache
            .artifacts
            .source
            .contains("LET\n  \\* @type: (Seq(<<Int, Int>>), Int) => Seq(<<Int, Int>>);")
    );
    let imaged = tla_definition(&apalache.artifacts.source, "def_imaged");
    assert!(imaged.contains("\\* @type: (Int) => Int;"), "{imaged}");
    assert!(
        imaged.contains("\\* @type: (Seq(Int), Int) => Seq(Int);"),
        "{imaged}"
    );
    for name in [
        "def_imaged",
        "def_filtered_image",
        "def_long_imaged",
        "def_short_imaged",
        "def_read_actors",
        "def_message_readers",
        "def_pairs",
        "def_grouped_pairs",
    ] {
        let definition = tla_definition(&apalache.artifacts.source, name);
        assert!(
            definition.contains("ApaFoldSeqLeft("),
            "{name}: {definition}"
        );
        assert!(!definition.contains("|->"), "{name}: {definition}");
        assert!(!definition.contains("LAMBDA"), "{name}: {definition}");
    }
}

fn has_module_level_fold(source: &str) -> bool {
    source
        .lines()
        .any(|line| line.starts_with("RECURSIVE Talia"))
}

#[test]
fn core_list_functions_typecheck_lower_and_run_natively() {
    let path = "tests/fixtures/contracts/list_functions.tal";
    let source = std::fs::read_to_string(path).unwrap();
    let formatted = format_checked(path, &source).unwrap();
    assert_eq!(format_checked(path, &formatted).unwrap(), formatted);

    let checked = check::check(parser::parse(path, &source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    assert!(!has_module_level_fold(&compilation.artifacts.source));
    assert!(compilation.artifacts.source.contains("LET TaliaListFold_"));
    assert!(
        compilation
            .artifacts
            .source
            .contains("LET RECURSIVE TaliaSetFold_")
    );
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::Holds),
        "{report:#?}"
    );

    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    assert!(apalache.artifacts.source.contains("ApaFoldSeqLeft("));
    assert!(apalache.artifacts.source.contains("ApaFoldSet("));
}

#[test]
fn core_list_partial_functions_report_located_native_errors() {
    for (name, expression, expected, list_result) in [
        (
            "remove_at",
            "list.remove_at([1], 1)",
            "list.remove_at index is out of range",
            true,
        ),
        (
            "index_of",
            "list.index_of([], 1)",
            "list.index_of element is absent",
            false,
        ),
        (
            "longest_common_prefix",
            "list.longest_common_prefix(set.empty())",
            "list.longest_common_prefix requires a non-empty set",
            true,
        ),
    ] {
        let path = format!("{name}.tal");
        let value = if list_result {
            format!("typed_list({expression})")
        } else {
            expression.into()
        };
        let source = format!(
            "fn typed_list(value: List(Int)) -> List(Int) {{ value }}\nconst bad = {value}\nstate ready: Bool\ninit {{ ready = True }}\nstep {{ next {{}} }}\n"
        );
        let checked = check::check(parser::parse(&path, &source).unwrap()).unwrap();
        let model = backend::resolve::resolve(&checked).unwrap();
        let error = explore::evaluate_constant(&model, &checked, "main", "bad").unwrap_err();
        assert_eq!(error.message, expected);
        assert_eq!(error.source.file, path);
        assert_eq!(error.source.line, 2);
    }
}

#[test]
fn ordered_collection_functions_lower_and_run_natively() {
    for path in [
        "tests/fixtures/contracts/ordered_collections.tal",
        "tests/fixtures/contracts/ordered_composites.tal",
        "tests/fixtures/contracts/ordered_nested.tal",
        "tests/fixtures/contracts/ordered_tuples.tal",
    ] {
        let source = std::fs::read_to_string(path).unwrap();
        let formatted = format_checked(path, &source).unwrap();
        assert_eq!(format_checked(path, &formatted).unwrap(), formatted);

        let checked = check::check(parser::parse(path, &source).unwrap()).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        assert!(!has_module_level_fold(&compilation.artifacts.source));
        assert!(compilation.artifacts.source.contains("LET TaliaListFold_"));
        assert!(
            compilation
                .artifacts
                .source
                .contains("LET RECURSIVE TaliaSetFold_")
        );
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(
            report
                .jobs
                .iter()
                .all(|job| job.actual == trace::Actual::Holds),
            "{path}: {report:#?}"
        );

        let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
        assert!(apalache.artifacts.source.contains("TaliaValueLess_"));
        assert!(apalache.artifacts.source.contains("ApaFoldSet("));
        assert!(apalache.artifacts.source.contains("ApaFoldSeqLeft("));
    }
}

#[test]
fn ordered_collection_empty_inputs_report_located_native_errors() {
    for (name, expression, expected, list_result) in [
        (
            "set_max",
            "set.max(set.empty())",
            "set.max requires a non-empty set",
            false,
        ),
        (
            "set_min",
            "set.min(set.empty())",
            "set.min requires a non-empty set",
            false,
        ),
        (
            "list_max",
            "list.max([])",
            "list.max requires a non-empty list",
            false,
        ),
        (
            "list_min",
            "list.min([])",
            "list.min requires a non-empty list",
            false,
        ),
    ] {
        let path = format!("{name}.tal");
        let value = if list_result {
            format!("typed_list({expression})")
        } else {
            format!("typed_int({expression})")
        };
        let source = format!(
            "fn typed_int(value: Int) -> Int {{ value }}\nfn typed_list(value: List(Int)) -> List(Int) {{ value }}\nconst bad = {value}\nstate ready: Bool\ninit {{ ready = True }}\nstep {{ next {{}} }}\n"
        );
        let checked = check::check(parser::parse(&path, &source).unwrap()).unwrap();
        let model = backend::resolve::resolve(&checked).unwrap();
        let error = explore::evaluate_constant(&model, &checked, "main", "bad").unwrap_err();
        assert_eq!(error.message, expected);
        assert_eq!(error.source.file, path);
        assert_eq!(error.source.line, 3);
    }
}

#[test]
fn ordered_collection_functions_reject_unordered_nested_types() {
    for (name, declarations, expression, expected_type) in [
        ("set_to_list", "", "set.to_list({{1}})", "Set(Int)"),
        ("set_max", "", "set.max({{1}})", "Set(Int)"),
        (
            "set_min",
            "type Bad { Bad(ok: Int, values: Set(Int)) }\n",
            "set.min({Bad(ok: 0, values: {1})})",
            "Set(Int)",
        ),
        ("list_max", "", "list.max([[1]])", "List(Int)"),
        ("list_min", "", "list.min([\"a\"])", "String"),
    ] {
        let path = format!("{name}_type.tal");
        let source = format!(
            "{declarations}const bad = {expression}\nstate ready: Bool\ninit {{ ready = True }}\nstep {{ next {{}} }}\n"
        );
        let error = check::check(parser::parse(&path, &source).unwrap())
            .map(|_| ())
            .unwrap_err();
        assert_eq!(
            error.message,
            format!(
                "{}.{} needs an order on {expected_type}, which is not defined yet; numbers, Bool, enums, and records and tuples of them have one",
                if name.starts_with("set_") {
                    "set"
                } else {
                    "list"
                },
                name.strip_prefix("set_")
                    .or_else(|| name.strip_prefix("list_"))
                    .unwrap()
            )
        );
    }
}

#[test]
fn bounded_lists_lower_and_run_natively() {
    let path = "tests/fixtures/contracts/bounded_lists.tal";
    let source = std::fs::read_to_string(path).unwrap();
    let formatted = format_checked(path, &source).unwrap();
    assert_eq!(format_checked(path, &formatted).unwrap(), formatted);

    let checked = check::check(parser::parse(path, &source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    assert!(compilation.artifacts.source.contains("UNION"));
    assert!(compilation.artifacts.source.contains(" -> "));
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::Holds),
        "{report:#?}"
    );

    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    assert!(apalache.artifacts.source.contains("MkSeq("));
    assert!(apalache.artifacts.source.contains("ApaFoldSeqLeft("));
}

#[test]
fn bounded_lists_reject_negative_lengths_natively() {
    let source = "fn typed(value: Set(List(Int))) -> Set(List(Int)) { value }\nconst bad = typed(list.bounded({1}, -1))\nstate ready: Bool\ninit { ready = True }\nstep { next {} }\n";
    let checked = check::check(parser::parse("bounded-negative.tal", source).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let error = explore::evaluate_constant(&model, &checked, "main", "bad").unwrap_err();
    assert_eq!(error.message, "list.bounded length must be nonnegative");
    assert_eq!(error.source.file, "bounded-negative.tal");
    assert_eq!(error.source.line, 2);
}

#[test]
fn bounded_lists_require_a_constant_apalache_length() {
    let source = "const nodes = {1, 2}\nstate n: Int\ninit { n = 0 }\nstep { next {} }\ninvariant bounded { list.bounded(nodes, n) == {[]} }\nspec main {}\n";
    let checked = check::check(parser::parse("bounded-state.tal", source).unwrap()).unwrap();
    let error = backend::compile_apalache(&checked, "Model", Some(1))
        .map(|_| ())
        .unwrap_err();
    assert_eq!(
        error.message,
        "not supported on the Apalache engine yet: cannot compute the longest length of lists produced by 'list.bounded': its maximum length is not a fixed nonnegative integer"
    );
    assert_eq!(error.span.file, "bounded-state.tal");
    assert_eq!((error.span.line, error.span.column), (5, 21));
}

#[test]
fn list_comprehension_domains_must_be_lists() {
    let error = check::check(
        parser::parse(
            "wrong-list-domain.tal",
            "const bad = [value in {1, 2} | value > 0]\n",
        )
        .unwrap(),
    )
    .map(|_| ())
    .unwrap_err();
    assert_eq!(
        error.message,
        "incompatible types: List(unresolved type) and Set(Int)"
    );
    assert_eq!((error.span.line, error.span.column), (1, 23));
}

#[test]
fn bracketed_membership_without_a_pipe_stays_a_one_element_list() {
    let checked = check::check(
        parser::parse(
            "membership-list.tal",
            "const values = [1, 2]\nconst membership = [1 in values]\nstate ready: Bool\ninit { ready = True }\nstep { next {} }\n",
        )
        .unwrap(),
    )
    .unwrap();
    let resolved = backend::resolve::resolve(&checked).unwrap();
    assert!(resolved.expressions.iter().any(|expression| {
        matches!(
            &expression.kind,
            core::ExprKind::Builtin(core::Builtin::ListOf, values) if values.len() == 1
        )
    }));
}

#[test]
fn a_map_domain_that_reads_an_earlier_binder_is_not_in_a_tla_binder_list() {
    let declarations = parse_file("tests/fixtures/contracts/dependent_map_lookup.tal");
    let checked = check::check(declarations).unwrap();
    for (apalache, compilation) in [
        (false, backend::compile(&checked, "Model").unwrap()),
        (
            true,
            backend::compile_apalache(&checked, "Model", Some(1)).unwrap(),
        ),
    ] {
        let source = &compilation.artifacts.source;
        let independent = tla_definition(source, "def_independent");
        assert!(independent.contains(" \\in {5},"), "{source}");
        assert!(independent.contains(" \\in {6} |-> "), "{source}");
        assert!(!source.contains(" + 1)} |-> "), "{source}");
        assert!(source.contains("UNION {{<<"), "{source}");
        let typed = source.contains("\\* @type: Set(<<Int, Int>>);");
        assert_eq!(typed, apalache, "{source}");
        assert_eq!(source.contains("TaliaMapKeys_"), apalache, "{source}");
    }
}

mod tool_tlc;
mod tool_z3;
