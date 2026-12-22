use crate::support;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, SystemTime, UNIX_EPOCH},
};
use support::*;
use talia::{
    backend::{self, core, tla},
    check, legacy, symbolic,
};

fn assert_variant_get_tags_are_literals(source: &str) {
    for operator in ["VariantGetUnsafe(", "VariantGetOrElse("] {
        let mut remaining = source;
        while let Some(index) = remaining.find(operator) {
            let arguments = &remaining[index + operator.len()..];
            assert!(
                arguments.trim_start().starts_with('"'),
                "{operator} must receive a string literal first argument: {arguments}"
            );
            remaining = arguments;
        }
    }
}

#[test]
fn lowering_eliminates_additive_identity_nodes() {
    let source = "state value: Int\ninit { value = 0 }\nstep { next {} }\ninvariant identity { value + 0 == 0 + value }\nspec main {}\n";
    let checked = check::check(talia::parser::parse("identity.tal", source).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let lowered = backend::lower::lower(&model, "Model", &checked).unwrap();
    let is_zero = |id: tla::Id| {
        matches!(
            &lowered.expressions[id.0].kind,
            tla::Kind::Literal(tla::Literal::Int(value)) if value == "0"
        )
    };
    assert!(lowered.expressions.iter().all(|expression| {
        !matches!(
            &expression.kind,
            tla::Kind::Binary(tla::Binary::Add, left, right)
                if is_zero(*left) || is_zero(*right)
        )
    }));
    for compilation in [
        backend::compile(&checked, "Model").unwrap(),
        backend::compile_apalache(&checked, "Model", Some(1)).unwrap(),
    ] {
        assert!(
            !compilation.artifacts.source.contains("+ 0")
                && !compilation.artifacts.source.contains("0 +"),
            "{}",
            compilation.artifacts.source
        );
    }
}

#[test]
fn resolved_ir_keeps_types_names_effects_and_origins() {
    let checked = check::check(simple()).unwrap();
    let ir = backend::resolve::resolve(&checked).unwrap();
    backend::validate::source(&ir).unwrap();
    assert!(
        ir.symbols
            .iter()
            .any(|s| s.kind == core::SymbolKind::Local && s.source_name == "phases")
    );
    assert!(
        ir.expressions
            .iter()
            .all(|e| !e.origin.file.is_empty() && e.origin.line > 0)
    );
    assert!(
        ir.expressions
            .iter()
            .any(|e| e.ty == core::ValueType::Bool && e.effect.base == core::Level::Temporal)
    );
    for state in &ir.states {
        assert_eq!(ir.symbol(*state).kind, core::SymbolKind::State);
    }
}

#[test]
fn generic_operator_keeps_one_tla_definition_and_apalache_type_variables() {
    let source = "fn identity(value: a) -> a { value }\nstate number: Int\nstate flag: Bool\ninit { number = identity(1)\nflag = identity(True) }\nstep { next {} }\nspec main {}\n";
    let checked = check::check(talia::parser::parse("generic.tal", source).unwrap()).unwrap();
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let source = &ordinary.artifacts.source;
    assert_eq!(source.matches("def_identity(").count(), 1, "{source}");
    assert_eq!(source.matches("\ndef_identity(").count(), 1, "{source}");
    let options = backend::CompileOptions {
        tla_passes: backend::TlaPasses {
            inline_state_args: false,
            ..Default::default()
        },
        ..Default::default()
    };
    let calls = backend::compile_with_options(&checked, "Model", options).unwrap();
    let source = &calls.artifacts.source;
    assert_eq!(source.matches("def_identity(").count(), 3, "{source}");
    assert_eq!(source.matches("\ndef_identity(").count(), 1, "{source}");
    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    assert!(
        apalache
            .artifacts
            .source
            .contains("\\* @type: (a) => a;\ndef_identity"),
        "{}",
        apalache.artifacts.source
    );
}

#[test]
fn generic_list_index_lowers_without_needing_a_concrete_fallback() {
    let checked = check::check(parse_file(
        "tests/fixtures/integration/generic_list_index.tal",
    ))
    .unwrap();
    let ordinary = backend::compile(&checked, "Model").unwrap();
    assert!(ordinary.artifacts.source.contains("def_nth("));
    assert!(
        ordinary
            .artifacts
            .source
            .contains("list index is out of range")
    );
}

#[test]
fn generic_maps_need_no_inhabitant_for_empty_domains_or_lookup_error_branches() {
    let source = r#"
fn empty(keys: Set(k), values: Set(v)) -> Map(k, v) { {:} }
fn lookup(values: Map(k, (v, Int)), key: k) -> (v, Int) { values[key] }
state count: Int
init { count = 0 }
step { next {} }
invariant maps {
  empty({1}, {True}) == {:} &&
  empty({"a"}, {1}) == {:} &&
  lookup({1: (True, 2)}, 1) == (True, 2)
}

spec main {}
"#;
    let checked = check::check(talia::parser::parse("generic-maps.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    assert!(compilation.artifacts.source.contains("def_empty("));
    assert!(
        compilation
            .artifacts
            .source
            .contains("map lookup key is absent")
    );
    let report = talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == talia::trace::Actual::Holds)
    );
}

#[test]
fn derived_constant_generic_calls_preserve_their_type_scope() {
    let checked = check::check(parse_file(
        "tests/tlc-regression/test-model/suite__test64a/model.tal",
    ))
    .unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(!report.jobs.is_empty());
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == talia::trace::Actual::Holds)
    );
    assert!(report.jobs.iter().any(|job| job.states == Some(2)));
}

#[test]
fn nested_generic_operators_lower_once_with_apalache_schemes() {
    let checked = check::check(fixture("valid/generic-functions")).unwrap();
    let ordinary = backend::compile(&checked, "Model").unwrap();
    for name in ["identity", "range", "inverse", "nested"] {
        assert_eq!(
            ordinary
                .artifacts
                .source
                .matches(&format!("\ndef_{name}("))
                .count(),
            1,
            "{}",
            ordinary.artifacts.source
        );
    }
    let apalache = backend::compile_apalache(
        &check::check(fixture("valid/generic-apalache")).unwrap(),
        "Model",
        Some(1),
    )
    .unwrap();
    assert!(
        apalache
            .artifacts
            .source
            .contains("\\* @type: (a -> b) => Set(b);\ndef_range"),
        "{}",
        apalache.artifacts.source
    );
}

#[test]
fn higher_order_operators_emit_operator_parameters_lambdas_and_apalache_types() {
    let checked = check::check(fixture("valid/higher-order-apalache")).unwrap();
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let source = &ordinary.artifacts.source;
    assert!(source.contains("def_apply(local_generated_"), "{source}");
    assert!(source.contains("(_), local_generated_"), "{source}");
    assert!(source.contains("LAMBDA local_generated_"), "{source}");
    assert!(source.contains("def_apply(def_twice, 3)"), "{source}");
    let options = backend::CompileOptions {
        tla_passes: backend::TlaPasses {
            simplify: false,
            ..Default::default()
        },
        ..Default::default()
    };
    let plain = backend::compile_with_options(&checked, "Model", options).unwrap();
    let plain = &plain.artifacts.source;
    assert!(plain.contains("def_forward(def_twice, 3)"), "{plain}");

    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    assert!(
        apalache
            .artifacts
            .source
            .contains("\\* @type: ((a) => b, a) => b;\ndef_apply"),
        "{}",
        apalache.artifacts.source
    );
}

#[test]
fn apalache_list_recursion_uses_the_literal_and_step_derived_bounds() {
    for (path, length) in [
        ("tests/fixtures/contracts/recursion_list_six.tal", 1),
        ("tests/fixtures/contracts/recursion_growing_queue.tal", 6),
    ] {
        let checked = check::check(parse_file(path)).unwrap();
        let compilation = backend::compile_apalache(&checked, "Model", Some(length)).unwrap();
        let source = &compilation.artifacts.source;
        let messages = compilation
            .artifacts
            .runtime_checks
            .iter()
            .map(|check| check.message.as_str())
            .collect::<Vec<_>>();
        assert!(
            matches!(messages.as_slice(), [message]
                if message.ends_with(".tal:2:62: recursive unroll bound was exhausted for 'sum'")),
            "{path}: {messages:#?}"
        );
        assert!(source.contains("def_sum__unroll_5"), "{path}: {source}");
        assert!(!source.contains("def_sum__unroll_6"), "{path}: {source}");
        assert!(!source.contains("RECURSIVE def_sum"), "{path}: {source}");
    }
}

#[test]
fn assumptions_do_not_interrupt_recursive_definition_sections() {
    let checked =
        check::check(parse_file("tests/fixtures/parity/p3-recursive-assume.tal")).unwrap();
    let source = backend::compile(&checked, "Model")
        .unwrap()
        .artifacts
        .source;
    let recursive = source.find("RECURSIVE def_total(_)").unwrap();
    let definition = source.find("\ndef_total(").unwrap();
    let assumption = source.find("ASSUME def_n_positive").unwrap();
    assert!(
        recursive < definition && definition < assumption,
        "{source}"
    );
}

#[test]
fn state_reading_recursion_leaves_assumptions_outside_its_section() {
    let checked = check::check(parse_file(
        "tests/fixtures/parity/p3-recursive-state-assume.tal",
    ))
    .unwrap();
    let source = backend::compile(&checked, "Model")
        .unwrap()
        .artifacts
        .source;
    let assumption = source.find("\ndef_n_positive ==").unwrap();
    let recursive = source.find("RECURSIVE def_count(_)").unwrap();
    assert!(assumption < recursive, "{source}");
}

#[test]
fn recursive_fold_function_domains_are_bound_to_names() {
    for path in [
        "tests/fixtures/parity/p4-list-fold-domain.tal",
        "tests/fixtures/parity/p4-set-fold-domain.tal",
    ] {
        let checked = check::check(parse_file(path)).unwrap();
        let source = backend::compile(&checked, "Model")
            .unwrap()
            .artifacts
            .source;
        for line in source
            .lines()
            .filter(|line| line.contains("TaliaListFold_") || line.contains("TaliaSetFold_"))
        {
            if let Some((_, tail)) = line.split_once(" \\in ")
                && let Some((domain, _)) = tail.split_once(']')
            {
                assert!(!domain.contains("LET "), "{path}: {line}\n{source}");
                assert!(!domain.contains("CASE "), "{path}: {line}\n{source}");
            }
        }
        assert!(
            source.contains(" \\in local_generated_"),
            "{path}: {source}"
        );
    }
}

#[test]
fn fairness_is_restricted_to_the_authored_step_relation() {
    let checked =
        check::check(parse_file("tests/fixtures/parity/p7-guarded-fairness.tal")).unwrap();
    let source = backend::compile(&checked, "Model")
        .unwrap()
        .artifacts
        .source;
    assert!(
        source.contains("WF_vars((action_inc /\\ Next))"),
        "{source}"
    );
}

#[test]
fn tlc_constant_eventually_workaround_is_default_and_can_be_disabled() {
    let source = "param ready: Bool\nstate x: Int\ninit { x = 0 }\nstep { next {} }\ntemporal ready_later { eventually { ready } }\nscenario yes { ready = True }\nspec main { run yes }\n";
    let checked =
        check::check(talia::parser::parse("constant-eventually.tal", source).unwrap()).unwrap();
    let default = backend::compile(&checked, "Model")
        .unwrap()
        .artifacts
        .source;
    let raw = backend::compile_with_options(
        &checked,
        "Model",
        backend::CompileOptions {
            fold_constant_eventually: false,
            ..Default::default()
        },
    )
    .unwrap()
    .artifacts
    .source;
    let default_property = default.split("def_ready_later ==").nth(1).unwrap();
    let raw_property = raw.split("def_ready_later ==").nth(1).unwrap();
    let default_line = default_property
        .lines()
        .find(|line| !line.trim().is_empty())
        .unwrap();
    let raw_line = raw_property
        .lines()
        .find(|line| !line.trim().is_empty())
        .unwrap();
    assert!(!default_line.contains("<>"), "{default}");
    assert!(raw_line.contains("<>"), "{raw}");
}

#[test]
fn recursive_assert_strings_are_sany_safe() {
    for path in [
        "tests/compiler/fixtures/valid/recursion-list.tal",
        "tests/compiler/fixtures/valid/recursion-set.tal",
        "tests/compiler/fixtures/valid/recursion-natural.tal",
        "tests/compiler/fixtures/valid/recursion-decreases.tal",
        "tests/compiler/fixtures/valid/recursion-fixpoint.tal",
        "tests/fixtures/contracts/recursion_sum.tal",
        "tests/fixtures/contracts/recursion_decreases_violation.tal",
        "tests/fixtures/contracts/recursion_requires_violation.tal",
    ] {
        let checked = check::check(parse_file(path)).unwrap();
        let source = backend::compile(&checked, "Model")
            .unwrap()
            .artifacts
            .source;
        assert!(source.contains("Assert("), "{path}: {source}");
        assert!(!source.contains('`'), "{path}: {source}");
    }
}

#[test]
fn printer_backends_share_job_plans_and_global_names() {
    let checked = check::check(simple()).unwrap();
    let old = legacy::emit(&checked, "Model").unwrap();
    let new = backend::emit(&checked, "Model").unwrap();
    assert_eq!(
        old.jobs.iter().map(|j| j.json()).collect::<Vec<_>>(),
        new.jobs.iter().map(|j| j.json()).collect::<Vec<_>>()
    );
    assert_eq!(old.declarations, new.declarations);
}

#[test]
fn structural_printer_emits_apalache_types_from_resolved_interfaces() {
    let checked = check::check(simple()).unwrap();
    let build = backend::emit(&checked, "Model").unwrap();
    for expected in [
        "CONSTANTS\n\\* @type: Int;\nv_worker_count",
        "VARIABLES\n\\* @type: Int -> Bool;\nv_published,",
        "\\* @type: Int -> Str;\nv_phase",
        "\\* @type: <<Int -> Bool, Int -> Bool, Int -> Str>>;\nvars ==",
        "\\* @type: (Int -> Str) => Bool;\ndef_everyone_finished",
    ] {
        assert!(build.source.contains(expected), "missing {expected}");
    }
}

#[test]
fn primed_reads_in_source_value_lowering_are_rejected() {
    let checked = check::check(fixture("valid/swap")).unwrap();
    let source = backend::resolve::resolve(&checked).unwrap();
    let mut target = backend::lower::lower(&source, "Model", &checked).unwrap();
    let (source_id, target_id) = target
        .source_expressions
        .iter()
        .find(|(id, _)| matches!(source.expression(*id).kind, core::ExprKind::Name(_)))
        .copied()
        .unwrap();
    let core::ExprKind::Name(symbol) = source.expression(source_id).kind else {
        unreachable!()
    };
    target.expressions[target_id.0].kind = tla::Kind::Prime(symbol);
    assert!(
        backend::validate::incoming(&target, &target.source_expressions)
            .unwrap_err()
            .message
            .contains("reads primed state")
    );
}

#[test]
fn typed_ir_rejects_a_corrupted_numeric_result() {
    let checked = check::check(
        parse_file("examples/public/drafts/handshake.tal")
            .into_iter()
            .chain(parse_file("examples/public/drafts/handshake-execution.tal"))
            .collect(),
    )
    .unwrap();
    let mut ir = backend::resolve::resolve(&checked).unwrap();
    let e = ir
        .expressions
        .iter_mut()
        .find(|e| matches!(e.kind, core::ExprKind::Binary(core::Binary::Add, ..)))
        .unwrap();
    e.ty = core::ValueType::Bool;
    assert!(
        backend::validate::source(&ir)
            .unwrap_err()
            .message
            .contains("numeric result type")
    );
}

#[test]
fn a_model_without_a_spec_gets_an_implied_main_job() {
    let checked = check::check(
        talia::parser::parse("no-spec.tal", "state x\ninit { x = 0 }\nstep { next {} }\n").unwrap(),
    )
    .unwrap();
    for result in [
        legacy::emit(&checked, "Model"),
        backend::emit(&checked, "Model"),
    ] {
        let build = result.unwrap();
        assert_eq!(build.jobs.len(), 1);
        assert_eq!(build.jobs[0].spec, "main");
        assert!(build.jobs[0].config.starts_with("SPECIFICATION spec_main"));
    }
}

#[test]
fn set_library_lowers_through_structural_nodes() {
    let checked = check::check(parse_file("tests/fixtures/contracts/set_library.tal")).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let source = &compilation.artifacts.source;
    for spelling in [
        "\\cup",
        "\\cap",
        "\\subseteq",
        "Cardinality(def_logs)",
        "SUBSET def_logs",
        "\\in def_logs :",
        ": local_generated_",
    ] {
        assert!(source.contains(spelling), "missing {spelling}: {source}");
    }
    assert!(source.contains("EXTENDS Integers, FiniteSets, TLC"));
    assert!(
        compilation
            .target
            .expressions
            .iter()
            .any(|node| matches!(node.kind, tla::Kind::SetFilter { .. }))
    );
    assert!(
        compilation
            .target
            .expressions
            .iter()
            .any(|node| matches!(node.kind, tla::Kind::SetMap { .. }))
    );

    let without_size = check::check(parse_file(
        "tests/fixtures/contracts/scenario_parameters.tal",
    ))
    .unwrap();
    let without_size = backend::emit(&without_size, "Model").unwrap();
    assert!(without_size.source.contains("EXTENDS Integers, TLC"));
    assert!(!without_size.source.contains("FiniteSets"));
}

#[test]
fn records_lists_and_init_choice_lower_structurally() {
    let records = check::check(parse_file("tests/fixtures/contracts/records.tal")).unwrap();
    let records = backend::compile(&records, "Model").unwrap();
    let source = &records.artifacts.source;
    assert!(source.contains("[process |-> 1, code |->"), "{source}");
    assert!(source.contains("EXCEPT !.code ="), "{source}");
    assert!(source.contains("(v_reply).code"), "{source}");

    let lists = check::check(parse_file("tests/fixtures/contracts/lists.tal")).unwrap();
    let lists = backend::compile(&lists, "Model").unwrap();
    let source = &lists.artifacts.source;
    for spelling in [
        "EXTENDS Integers, Sequences, TLC",
        "Append(def_one, 2)",
        "\\o",
        "Head(def_one)",
        "Tail(v_values)",
        "Len(def_four)",
        "list.first requires a non-empty list",
        "(def_two # <<>>)",
        "Tail(def_two)",
    ] {
        assert!(source.contains(spelling), "missing {spelling}: {source}");
    }
    let checked = check::check(parse_file("tests/fixtures/contracts/lists.tal")).unwrap();
    let options = backend::CompileOptions {
        tla_passes: backend::TlaPasses {
            simplify: false,
            ..Default::default()
        },
        ..Default::default()
    };
    let plain = backend::compile_with_options(&checked, "Model", options).unwrap();
    let plain = &plain.artifacts.source;
    assert!(
        plain.contains("list.rest requires a non-empty list"),
        "{plain}"
    );

    let init = check::check(parse_file("tests/fixtures/contracts/init_choice.tal")).unwrap();
    let init = backend::compile(&init, "Model").unwrap();
    assert_eq!(
        init.artifacts
            .source
            .matches("\\E local_generated_")
            .count(),
        2
    );
    assert!(init.artifacts.source.contains("Init =="));

    let nested = talia::parser::parse(
        "nested-list.tal",
        "type Box {\n  Box(items: List(Int))\n}\nstate box: Box\ninit { box = Box(items: list.empty()) }\nstep { next {} }\nspec main {}\n",
    )
    .unwrap();
    let nested = check::check(nested).unwrap();
    let nested = backend::compile(&nested, "Model").unwrap();
    assert!(
        nested
            .artifacts
            .source
            .contains("EXTENDS Integers, Sequences, TLC")
    );
}

#[test]
fn empty_maps_and_list_slices_keep_apalache_types() {
    let checked = check::check(fixture("valid/apalache-collections")).unwrap();
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let source = &ordinary.artifacts.source;
    assert!(!source.contains("talia_empty_key"), "{source}");
    assert!(source.contains("{0} \\ {0}"), "{source}");
    assert!(
        source.contains("|-> [id |-> 0, values |-> <<>>]"),
        "{source}"
    );
    assert!(source.contains("|-> <<>>]"), "{source}");
    assert!(source.contains("|-> <<FALSE, 0>>]"), "{source}");
    assert_eq!(source.matches("SubSeq(").count(), 4, "{source}");
    let ordinary_type_ok = source
        .split("TaliaTypeOK ==")
        .nth(1)
        .unwrap()
        .split("\n\n")
        .next()
        .unwrap();
    assert_eq!(ordinary_type_ok.trim(), "TRUE");

    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    let source = &apalache.artifacts.source;
    assert!(!source.contains("talia_empty_key"), "{source}");
    assert!(source.contains("{0} \\ {0}"), "{source}");
    assert!(
        source.contains("\\* @type: Seq({ id: Int, values: Seq(Int) });"),
        "{source}"
    );
    assert!(source.contains("TaliaEmptySeq_"), "{source}");
    assert_eq!(source.matches("SubSeq(").count(), 3, "{source}");

    let type_ok = source
        .split("TaliaTypeOK ==")
        .nth(1)
        .unwrap()
        .split("\n\n")
        .next()
        .unwrap();
    assert!(!type_ok.contains("1 .. Len("), "{type_ok}");
    assert_eq!(type_ok.trim(), "TRUE");
}

#[test]
fn message_types_lower_to_tagged_records_and_apalache_variants() {
    let checked = check::check(parse_file("tests/fixtures/contracts/paxos_messages.tal")).unwrap();
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let source = &ordinary.artifacts.source;
    assert!(
        source.contains("[tag |-> \"Prepare\", ballot |-> 1]"),
        "{source}"
    );
    assert!(source.contains("[tag |-> \"Ack\"]"), "{source}");
    assert!(source.contains("(local_generated_"), "{source}");
    assert!(source.contains(".tag"), "{source}");

    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    let source = &apalache.artifacts.source;
    assert!(
        source.contains("EXTENDS Integers, Variants, TLC"),
        "{source}"
    );
    assert!(
        source.contains(
            "\\* @type: (Int) => Ack(Bool) | Prepare({ ballot: Int }) | \
             Promise({ ballot: Int, accepted: Int });\nTaliaVariant_Prepare(local_generated_"
        ),
        "{source}"
    );
    assert!(
        source.contains("== Variant(\"Prepare\", [ballot |-> local_generated_"),
        "{source}"
    );
    assert!(
        source.contains("{TaliaVariant_Prepare(1), TaliaVariant_Promise(2, 0), TaliaVariant_Ack}"),
        "{source}"
    );
    assert!(source.contains("VariantTag("), "{source}");
    assert!(source.contains("VariantGetUnsafe(\"Prepare\""), "{source}");
}

#[test]
fn parameterized_messages_monomorphize_before_both_tla_lowerings() {
    let checked = check::check(parse_file(
        "tests/fixtures/contracts/parameterized_options.tal",
    ))
    .unwrap();
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    for source in [&ordinary.artifacts.source, &apalache.artifacts.source] {
        assert!(source.contains("Some"), "{source}");
        assert!(source.contains("None"), "{source}");
        assert!(!source.contains("Option(a)"), "{source}");
    }
    assert!(ordinary.artifacts.source.contains("__None\"]"));
    assert!(apalache.artifacts.source.contains("__None(Bool)"));
    assert!(apalache.artifacts.source.contains("__Some({ value: Int })"));
}

#[test]
fn pattern_binders_and_shared_fields_lower_through_message_backends() {
    let checked = check::check(fixture("valid/pattern-binders")).unwrap();
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let source = &ordinary.artifacts.source;
    assert!(source.contains("\\E local_generated_"), "{source}");
    assert!(source.contains("\\in def_messages"), "{source}");
    let spaced = source.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(spaced.contains(".tag = \"Accept\""), "{source}");
    assert!(source.contains(".ballot >= 0"), "{source}");

    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    let source = &apalache.artifacts.source;
    assert!(source.contains("VariantTag("), "{source}");
    assert!(source.contains("VariantGetUnsafe(\"Accept\""), "{source}");
    assert_variant_get_tags_are_literals(source);

    let shared = check::check(parse_file(
        "tests/fixtures/contracts/pattern_binders_empty.tal",
    ))
    .unwrap();
    let shared = backend::compile_apalache(&shared, "Model", Some(1)).unwrap();
    let source = &shared.artifacts.source;
    assert!(source.contains("CASE (VariantTag("), "{source}");
    assert!(source.contains("VariantGetUnsafe(\"Accept\""), "{source}");
    assert!(source.contains("VariantGetUnsafe(\"Promise\""), "{source}");
    assert_variant_get_tags_are_literals(source);
}

#[test]
fn block_bodies_and_filtered_images_lower_through_both_tla_modes() {
    let checked = check::check(fixture("valid/block-bodies")).unwrap();
    for (compilation, apalache) in [
        (backend::compile(&checked, "Model").unwrap(), false),
        (
            backend::compile_apalache(&checked, "Model", Some(1)).unwrap(),
            true,
        ),
    ] {
        assert!(compilation.target.expressions.iter().any(|node| {
            let tla::Kind::SetMap { predicate, .. } = node.kind else {
                return false;
            };
            predicate.is_some()
        }));
        assert_eq!(
            compilation.artifacts.source.contains("LET "),
            apalache,
            "{}",
            compilation.artifacts.source
        );
    }
}

#[test]
fn multi_binder_images_flatten_only_independent_tlc_domains() {
    for declarations in [
        fixture("valid/binder-lists"),
        parse_file("tests/fixtures/contracts/binder_lists.tal"),
    ] {
        let checked = check::check(declarations).unwrap();
        for (flat, compilation) in [
            (true, backend::compile(&checked, "Model").unwrap()),
            (
                false,
                backend::compile_apalache(&checked, "Model", Some(1)).unwrap(),
            ),
        ] {
            let definition = |name: &str| {
                let start = compilation
                    .artifacts
                    .source
                    .find(&format!("{name} =="))
                    .unwrap();
                compilation.artifacts.source[start..]
                    .split("\n\n")
                    .next()
                    .unwrap()
            };
            let grouped = definition("def_grouped_image");
            assert_eq!(grouped.contains("UNION {"), !flat, "{grouped}");
            for name in ["def_dependent_image", "def_mixed_image"] {
                assert!(definition(name).contains("UNION {"), "{}", definition(name));
            }
            for name in ["def_dependent_image", "def_mixed_image"] {
                assert!(
                    compilation
                        .artifacts
                        .source
                        .contains(&format!("\\* @type: Set(Int);\n{name} ==")),
                    "missing set type annotation for {name}:\n{}",
                    compilation.artifacts.source
                );
            }
        }
    }
}

#[test]
fn legacy_multi_binder_images_emit_nested_union_images() {
    let declarations = talia::parser::parse(
        "dependent-image.tal",
        "const numbers = {1, 2}\nconst dependent_image = {left * 10 + right for left in numbers, right in 1..left}\nstate selected: Int\ninit { selected = 0 }\nstep { next {} }\nspec main {}\n",
    )
    .unwrap();
    let checked = check::check(declarations).unwrap();
    let source = legacy::emit(&checked, "Model").unwrap().source;
    assert!(
        source.contains("def_dependent_image == UNION {{"),
        "{source}"
    );
}

#[test]
fn range_types_emit_boundary_assertions_and_recursive_type_invariants() {
    let messages = check::check(parse_file(
        "tests/fixtures/contracts/range_message_field_violation.tal",
    ))
    .unwrap();
    let ordinary = backend::compile(&messages, "Model").unwrap();
    let source = &ordinary.artifacts.source;
    for expected in [
        "ballot is outside its declared range",
        "messages is outside its declared range",
        "TaliaTypeOK ==",
        "(local_generated_",
        ").ballot <= 1",
    ] {
        assert!(source.contains(expected), "missing {expected}: {source}");
    }

    let functions = check::check(parse_file(
        "tests/fixtures/contracts/range_function_return_violation.tal",
    ))
    .unwrap();
    let ordinary = backend::compile(&functions, "Model").unwrap();
    assert!(
        ordinary
            .artifacts
            .source
            .contains("bump return value is outside its declared range")
    );

    let apalache = backend::compile_apalache(&messages, "Model", Some(1)).unwrap();
    assert!(apalache.artifacts.source.contains("TaliaTypeOK =="));
    assert!(apalache.artifacts.source.contains(").ballot <= 1"));
    assert!(!apalache.artifacts.source.contains("1 .. Len("));
    for expected in [
        "ballot is outside its declared range",
        "messages is outside its declared range",
    ] {
        assert!(
            apalache
                .artifacts
                .runtime_checks
                .iter()
                .any(|check| check.message.contains(expected)),
            "missing {expected}: {}",
            apalache.artifacts.source
        );
    }

    let error = legacy::emit(&messages, "Model").map(|_| ()).unwrap_err();
    assert_eq!(
        error.message,
        "declared ranges are unsupported in legacy backend"
    );
}

#[test]
fn tuples_lower_to_tla_sequences_with_snowcat_types_and_recursive_type_ok() {
    let checked = check::check(parse_file("tests/fixtures/contracts/tuples.tal")).unwrap();
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let source = &ordinary.artifacts.source;
    for expected in [
        "\\* @type: <<Str, Str>> -> <<Bool, Int>>;",
        "def_flags == [",
        "|-> <<FALSE, 0>>]",
        "def_reverse(",
        ")[2], (",
        "TaliaTypeOK ==",
        "((v_packet).window)[1] <= 3",
    ] {
        assert!(source.contains(expected), "missing {expected}: {source}");
    }

    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    assert!(
        apalache
            .artifacts
            .source
            .contains("\\* @type: <<Str, Str>> -> <<Bool, Int>>;")
    );
}

#[test]
fn resolved_fragments_leave_only_complete_ordinary_actions() {
    let checked =
        check::check(parse_file("tests/fixtures/contracts/fragment_updates.tal")).unwrap();
    let ir = backend::resolve::resolve(&checked).unwrap();
    backend::validate::source(&ir).unwrap();
    assert!(ir.definitions.iter().all(|definition| {
        !["set_pair", "nested", "choose_z", "conditional"]
            .contains(&ir.symbol(definition.symbol).source_name.as_str())
    }));
    for action in &ir.actions {
        if let core::ActionKind::Updates(updates) = &action.kind {
            assert_eq!(updates.writes.len(), ir.states.len());
        }
        if let core::ActionKind::Invoke(symbol, _) = &action.kind {
            assert!(
                !["set_pair", "nested", "choose_z", "conditional"]
                    .contains(&ir.symbol(*symbol).source_name.as_str())
            );
        }
    }
}

#[test]
fn legacy_backend_rejects_update_fragments_explicitly() {
    let checked =
        check::check(parse_file("tests/fixtures/contracts/fragment_updates.tal")).unwrap();
    let error = legacy::emit(&checked, "Model").map(|_| ()).unwrap_err();
    assert!(
        error
            .message
            .contains("updates are unsupported in legacy backend")
    );
}

#[test]
fn value_quantifiers_lower_sets_and_list_ranges_in_both_tla_modes() {
    let checked =
        check::check(parse_file("tests/fixtures/contracts/quantifier_values.tal")).unwrap();
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let source = &ordinary.artifacts.source;
    assert!(source.contains("\\in v_set_flags"), "{source}");
    assert!(source.contains("Len(v_list_flags)"), "{source}");
    let spaced = source.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(spaced.contains("\\in (1 .. Len(v_list_flags))"), "{source}");

    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    let source = &apalache.artifacts.source;
    assert!(source.contains("DOMAIN v_list_flags"), "{source}");
    assert!(source.contains("TaliaEmptySeq_"), "{source}");
    assert!(!source.contains("0 .. Len(v_list_flags)"), "{source}");
}

mod tool_tlc;
mod tool_z3;
