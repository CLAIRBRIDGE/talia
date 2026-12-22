use crate::support;

use std::{collections::BTreeMap, process::Command, time::Duration};
use talia::{
    ast::DeclKind,
    backend::{self, core},
    check, explore, format, modules, parser, symbolic, trace,
    trace::Actual,
};

fn project(
    files: &[(&str, &str)],
    entry: &str,
) -> Result<modules::Project, talia::ast::Diagnostic> {
    let provider = modules::FileMapProvider::new(
        files
            .iter()
            .map(|(name, text)| ((*name).to_string(), (*text).to_string()))
            .collect::<BTreeMap<_, _>>(),
    )
    .unwrap();
    modules::load(&provider, entry)
}

fn fixture_project(root: &std::path::Path, entry: &str) -> modules::Project {
    let files = std::fs::read_dir(root)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "tal"))
        .map(|path| {
            (
                path.file_name().unwrap().to_string_lossy().into_owned(),
                std::fs::read_to_string(path).unwrap(),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let provider = modules::FileMapProvider::new(files).unwrap();
    modules::load(&provider, entry).unwrap()
}

fn refinement_fixture(name: &str) -> modules::Project {
    let root = std::path::Path::new("tests/fixtures/refinement").join(name);
    fixture_project(&root, "concrete.tal")
}

#[test]
fn mapped_instance_keeps_owner_star_imports_available() {
    for case in [
        "001-inst-maps-unknown-const",
        "002-inst-maps-own-types-unknown-const",
        "004-inst-maps-unknown-fn",
        "005-inst-maps-own-types-unknown-fn",
    ] {
        let root = std::path::Path::new("tests/generated/corpus/rewrite_forms_agree")
            .join(case)
            .join("form");
        let loaded = fixture_project(&root, "main.tal");
        let checked = check::check_with_names(loaded.declarations, loaded.names)
            .unwrap_or_else(|error| panic!("{case}: {error}"));
        backend::compile(&checked, "Model").unwrap();
    }
}

#[test]
fn mapped_instance_does_not_qualify_the_owner_spec_or_scenario() {
    for case in [
        "006-inst-maps-spec-qualified-scenario",
        "007-inst-maps-own-types-spec-qualified-scenario",
        "008-inst-maps-spec-qualified-main",
        "009-inst-maps-own-types-spec-qualified-main",
    ] {
        let root = std::path::Path::new("tests/generated/corpus/rewrite_forms_agree")
            .join(case)
            .join("form");
        let loaded = fixture_project(&root, "main.tal");
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        for job in &compilation.artifacts.jobs {
            assert_eq!(checked.names.display(&job.spec), "main", "{case}");
            assert!(
                !checked.names.display(&job.scenario).starts_with("main."),
                "{case}"
            );
        }
    }
}

#[test]
fn imported_constructors_keep_shorthand_field_and_pattern_names() {
    for case in [
        "000-shorthand-in-library-acceptor",
        "001-shorthand-in-library-sender",
        "002-shorthand-pattern-type-module-envelope",
        "003-shorthand-pattern-split-star-envelope",
        "004-shorthand-pattern-type-module-started",
        "005-shorthand-pattern-split-star-started",
    ] {
        let root = std::path::Path::new("tests/generated/corpus/rewrite_repository_models")
            .join(case)
            .join("form");
        let loaded = fixture_project(&root, "main.tal");
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        backend::compile(&checked, "Model").unwrap();
    }
}

#[test]
fn mapped_state_expressions_compile_in_before_and_after_states() {
    let root = std::path::Path::new("tests/fixtures/modules/mapped_state_expressions");
    for entry in ["derived.tal", "call.tal", "pick.tal"] {
        let loaded = fixture_project(root, entry);
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        backend::compile(&checked, "Model").unwrap();
    }
}

#[test]
fn mapped_instance_can_contain_another_mapped_instance() {
    let root = std::path::Path::new("tests/fixtures/modules/nested_mapped_instance");
    let loaded = fixture_project(root, "concrete.tal");
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(report.jobs.iter().all(|job| job.matched), "{report:#?}");
}

#[test]
fn mapping_binders_may_reuse_abstract_binder_names() {
    let root = std::path::Path::new("tests/fixtures/modules/mapped_binder_shadowing");
    let loaded = fixture_project(root, "concrete.tal");
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    backend::compile(&checked, "Model").unwrap();
}

#[test]
fn parses_use_pub_and_formats_braced_star() {
    let parsed = parser::parse_module(
        "spec.tal",
        "use lib/zseq as z { rotate, reverse }\nuse state { * }\npub const n = 1\n",
    )
    .unwrap();
    assert_eq!(parsed.uses.len(), 2);
    assert_eq!(parsed.uses[0].path, "lib/zseq");
    assert_eq!(parsed.uses[0].namespace, "z");
    assert!(parsed.declarations[0].public);
    assert_eq!(
        format::format_checked("spec.tal", "use state { * }\npub const n = 1\n").unwrap(),
        "use state *\npub const n = 1\n"
    );
    assert_eq!(
        format::format_checked("spec.tal", "use node\ninst nodes[n in node]=node(id=n)\n").unwrap(),
        "use node\ninst nodes[n in node] = node(id = n)\n"
    );
    assert_eq!(
        format::format_checked(
            "spec.tal",
            "use node\ninst abstract[n in nodes]=node(id=n) maps {\nvalue=counts[n]\n}\n"
        )
        .unwrap(),
        "use node\ninst abstract[n in nodes] = node(id = n) maps {\n  value = counts[n]\n}\n"
    );
    for source in ["pub init {}\n", "pub step {}\n"] {
        let error = parser::parse("bad.tal", source).unwrap_err();
        assert!(error.message.contains("model-level and has no name"));
    }
    assert!(parser::parse("bad.tal", "use state { *, count }\n").is_err());
    assert!(parser::parse("bad.tal", "use state {}\n").is_err());
}

const REFINEMENT_SURFACE_FIXTURES: [&str; 6] = [
    "update_control",
    "inline_let",
    "init_choice",
    "action_group",
    "indexed_properties",
    "nested_modules",
];

#[test]
fn every_checked_abstract_surface_lowers_through_mapped_refinement() {
    for fixture in REFINEMENT_SURFACE_FIXTURES {
        let loaded = refinement_fixture(fixture);
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        assert!(!compilation.artifacts.modules.is_empty(), "{fixture}");
        let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        let refinement = native
            .jobs
            .iter()
            .find(|job| job.kind == "refinement")
            .unwrap();
        assert_eq!(refinement.actual, Actual::Holds, "{fixture}: {native:#?}");
        backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    }
}

#[test]
fn generated_mapped_after_state_does_not_emit_authored_prime_warnings() {
    let loaded = refinement_fixture("generated_after_state_warning");
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    assert!(check::warnings(&checked).is_empty());
    backend::compile(&checked, "Model").unwrap();
}

#[test]
fn loads_transitively_merges_diamonds_and_rewrites_qualified_names() {
    let loaded = project(
        &[
            (
                "spec.tal",
                "use left *\nuse right as r\nuse shared *\ninit { count = 0 }\nstep { next { count' = r.bump(count) } }\ninvariant safe { count >= 0 }\nspec main {}\n",
            ),
            ("left.tal", "use shared *\nconst two = shared.one + 1\n"),
            ("right.tal", "use shared\nfn bump(value) { value + shared.one }\n"),
            ("shared.tal", "const one = 1\nstate count: Int\n"),
        ],
        "spec.tal",
    )
    .unwrap();
    assert_eq!(
        loaded
            .sources
            .iter()
            .filter(|source| source.name == "shared.tal")
            .count(),
        1
    );
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    assert!(checked.globals.contains_key("shared__count"));
    assert!(checked.globals.contains_key("right__bump"));
}

#[test]
fn used_types_keep_one_identity_in_functions_returns_cases_and_patterns() {
    let root = std::path::Path::new("tests/fixtures/modules/used_type_identity");
    for entry in ["star.tal", "selective.tal"] {
        let loaded = fixture_project(root, entry);
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(
            report.jobs.iter().all(|job| job.matched),
            "{entry}: {report:#?}"
        );
    }
}

#[test]
fn used_record_field_names_do_not_infer_lambda_parameter_types() {
    let entry = "use library *\ntype Entry { Entry(payload: Int) }\nfn apply(read: fn(Entry) -> Int, entry: Entry) -> Int { read(entry) }\nstate entry: Entry\nstate marker_value: Int\ninit { entry = Entry(payload: 1)\nmarker_value = marker }\nstep { next {} }\ninvariant payload { apply(fn(value) { value.payload }, entry) == 1 }\n";
    for library in [
        "pub const marker = 1\n",
        "pub const marker = 1\npub type Other { Other(payload: Bool) }\n",
    ] {
        let loaded = project(&[("spec.tal", entry), ("library.tal", library)], "spec.tal").unwrap();
        check::check_with_names(loaded.declarations, loaded.names).unwrap();
    }
}

#[test]
fn mapped_modules_share_declared_imported_and_parameter_enum_identities() {
    for fixture in [
        "mapped_declared_type",
        "mapped_imported_type",
        "mapped_parameter_type",
        "mapped_parameter_keyed_enum",
    ] {
        let root = std::path::Path::new("tests/fixtures/instances").join(fixture);
        let loaded = fixture_project(&root, "concrete.tal");
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(
            report.jobs.iter().all(|job| job.matched),
            "{fixture}: {report:#?}"
        );
    }
}

#[test]
fn mapped_refinement_preserves_conditional_indexed_write_guards() {
    for case in [
        "015-inst-maps-target-overlap",
        "016-inst-maps-own-types-target-overlap",
    ] {
        let root = std::path::Path::new("tests/generated/corpus/rewrite_forms_agree")
            .join(case)
            .join("form");
        let loaded = fixture_project(&root, "main.tal");
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(
            report.jobs.iter().all(|job| job.matched),
            "{case}: {report:#?}"
        );
    }
}

#[test]
fn core_option_needs_no_import_and_keeps_generated_name_mappings() {
    let loaded = project(
        &[(
            "spec.tal",
            "state value: Int?\ninit { value = None }\nstep { next {} }\ninvariant missing { !option.has_value(value) && option.unwrap_or(value, 3) == 3 }\nspec main {}\n",
        )],
        "spec.tal",
    )
    .unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let generated = checked
        .declarations
        .iter()
        .find(|declaration| checked.names.display(&declaration.name) == "Option(Int)")
        .unwrap();
    let DeclKind::Message(constructors) = &generated.kind else {
        panic!("concrete Option is a message type")
    };
    assert!(constructors.iter().all(|constructor| {
        constructor
            .name
            .starts_with(|character: char| character.is_ascii_uppercase())
    }));
    assert!(
        constructors
            .iter()
            .any(|constructor| { checked.names.display(&constructor.name) == "Some" })
    );
    assert!(
        checked
            .declarations
            .iter()
            .any(|declaration| { declaration.name.starts_with("talia__option__unwrap_or__T") })
    );
    let compilation = backend::compile(&checked, "CoreOption").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(report.jobs.iter().all(|job| job.matched), "{report:#?}");
}

#[test]
fn derived_values_work_through_use_and_indexed_instances() {
    let loaded = project(
        &[
            (
                "spec.tal",
                "use values { doubled }\nuse cell\n\ninst nodes[n in 1..2] = cell(initial = 0)\n\naction sync { next { values.shared' = nodes[1].doubled' } }\nstep { choose {\n  choose n in 1..2 { nodes[n].tick }\n  sync\n  next {}\n} }\ninvariant imported { doubled == values.shared * 2 }\ninvariant lifted { nodes[1].doubled == nodes[1].value * 2 && nodes[1].observed == nodes[1].doubled }\ninvariant indexed_after { all n in 1..2 { nodes[n].value' >= nodes[n].value } }\nspec main {}\n",
            ),
            (
                "values.tal",
                "state shared: Int\nderived doubled = shared * 2\ninit { shared = 1 }\n",
            ),
            (
                "cell.tal",
                "param initial: Int\npub state value: Int\npub state observed: Int\npub derived doubled = value * 2\ninit {\n  value = initial\n  observed = initial * 2\n}\npub action tick {\n  require value < 2\n  next {\n    value' = value + 1\n    observed' = doubled'\n  }\n}\n",
            ),
        ],
        "spec.tal",
    )
    .unwrap();
    assert_eq!(loaded.names.display("values__doubled"), "values.doubled");
    assert_eq!(loaded.names.display("nodes__doubled"), "nodes.doubled");
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    assert_eq!(
        checked.types.show(checked.globals["nodes__doubled"]),
        "Map(Int, Int)"
    );
    let compilation = backend::compile(&checked, "Model").unwrap();
    assert!(
        compilation
            .artifacts
            .source
            .contains("def_nodes__doubled ==")
    );
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report.jobs.iter().all(|job| job.actual == Actual::Holds),
        "{report:#?}"
    );
}

#[test]
fn cycles_clashes_and_singletons_name_both_sides() {
    let cycle = project(&[("a.tal", "use b\n"), ("b.tal", "use a\n")], "a.tal").unwrap_err();
    assert!(cycle.message.contains("a.tal -> b.tal -> a.tal"), "{cycle}");

    let namespace = project(
        &[
            ("spec.tal", "use one/x\nuse two/x\n"),
            ("one/x.tal", "const a = 1\n"),
            ("two/x.tal", "const b = 2\n"),
        ],
        "spec.tal",
    )
    .unwrap_err();
    assert!(namespace.message.contains("namespace x clashes"));

    let imported = project(
        &[
            ("spec.tal", "use a *\nuse b *\n"),
            ("a.tal", "const same = 1\n"),
            ("b.tal", "const same = 2\n"),
        ],
        "spec.tal",
    )
    .unwrap_err();
    assert!(imported.message.contains("imported name same clashes"));

    let init = project(
        &[
            ("spec.tal", "use other\ninit {}\nstep {}\n"),
            ("other.tal", "init {}\n"),
        ],
        "spec.tal",
    )
    .unwrap_err();
    assert!(init.message.contains("second init"));
    assert!(init.message.contains("first init"));

    let step = project(
        &[
            ("spec.tal", "use other\ninit {}\nstep {}\n"),
            ("other.tal", "step {}\n"),
        ],
        "spec.tal",
    )
    .unwrap_err();
    assert!(step.message.contains("second step"));
    assert!(step.message.contains("first step"));
}

#[test]
fn builtins_require_pub_and_cannot_declare_state() {
    let loaded = project(
        &[(
            "spec.tal",
            "use talia:functions { is_injective }\nconst f = {0: 1}\nconst ok = is_injective(f)\nstate done: Bool\ninit { done = ok }\nstep { next {} }\nspec main {}\n",
        )],
        "spec.tal",
    )
    .unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let emitted = backend::emit(&checked, "Model").unwrap();
    assert!(emitted.source.contains("talia__functions__is_injective"));

    let private = project(
        &[("spec.tal", "use talia:functions { private_identity }\n")],
        "spec.tal",
    )
    .unwrap_err();
    assert_eq!(
        private.message,
        "private_identity is not public in talia:functions"
    );

    let intrinsic = project(
        &[("spec.tal", "use talia:functions { intrinsic_fold_set }\n")],
        "spec.tal",
    )
    .unwrap_err();
    assert_eq!(
        intrinsic.message,
        "intrinsic_fold_set is not public in talia:functions"
    );
}

#[test]
fn higher_order_functions_library_resolves_and_runs_through_the_module_loader() {
    let loaded = project(
        &[(
            "spec.tal",
            "use talia:functions { fold_function, sum_by }\n\nfn add(total: Int, value: Int) -> Int { total + value }\nfn twice(value: Int) -> Int { value * 2 }\n\nstate correct: Bool\n\ninit {\n  correct =\n    fold_function({\"one\": 1, \"two\": 2}, add, 0) == 3 &&\n    sum_by({1, 2}, twice) == 6\n}\n\nstep { next {} }\ninvariant library_results { correct }\nspec main {}\n",
        )],
        "spec.tal",
    )
    .unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    assert!(
        compilation
            .artifacts
            .source
            .contains("talia__functions__fold_function")
    );
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report.jobs.iter().all(|job| job.actual == Actual::Holds),
        "{report:#?}"
    );
}

fn fold_fixture(path: &str) -> (check::Checked, backend::Compilation) {
    let source = std::fs::read_to_string(path).unwrap();
    let loaded = project(&[(path, &source)], path).unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

const COMMUNITY_LIBRARY_FIXTURES: [&str; 7] = [
    "tests/fixtures/libraries/engine-agreement.tal",
    "tests/fixtures/libraries/bits-engine-agreement.tal",
    "tests/fixtures/libraries/bags-engine-agreement.tal",
    "tests/fixtures/libraries/dyadic-engine-agreement.tal",
    "tests/fixtures/libraries/dyadic-power-edges.tal",
    "tests/fixtures/libraries/graphs-engine-agreement.tal",
    "tests/fixtures/libraries/relation-engine-agreement.tal",
];

#[test]
fn community_libraries_run_each_function_natively() {
    for path in COMMUNITY_LIBRARY_FIXTURES {
        let (checked, mut compilation) = fold_fixture(path);
        compilation
            .artifacts
            .jobs
            .retain(|job| job.property == "library_results");
        assert!(!compilation.artifacts.source.contains("intrinsic_"));
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(
            report.jobs.iter().all(|job| job.actual == Actual::Holds),
            "{path}: {report:#?}"
        );
    }
}

#[test]
fn tla_community_names_suggest_talia_names_with_import_help() {
    for (tla, talia, library) in [
        ("IsInjective", "functions.is_injective", "functions"),
        (
            "IsStrictlyTotallyOrderedUnder",
            "relation.is_strict_total_order",
            "relation",
        ),
        ("Transpose", "graphs.transpose", "graphs"),
        ("IsDirectedGraph", "graphs.is_directed_graph", "graphs"),
        ("Successors", "graphs.successors", "graphs"),
        ("Children", "graphs.successors", "graphs"),
        ("ReachableFrom", "graphs.reachable", "graphs"),
        ("Descendants", "graphs.reachable", "graphs"),
        ("AreConnectedIn", "graphs.are_connected", "graphs"),
        ("IsTreeWithRoot", "graphs.is_tree_with_root", "graphs"),
        ("IsUndirectedGraph", "graphs.is_undirected_graph", "graphs"),
        ("IsStronglyConnected", "graphs.is_connected", "graphs"),
        ("IsSimpleCycle", "graphs.is_simple_cycle", "graphs"),
    ] {
        let source = format!(
            "const bad = {tla}\nstate done: Bool\ninit {{ done = False }}\nstep {{ next {{}} }}\nspec main {{}}\n"
        );
        let without_import = project(&[("spec.tal", &source)], "spec.tal")
            .and_then(|loaded| check::check_with_names(loaded.declarations, loaded.names))
            .err()
            .unwrap();
        assert_eq!(
            without_import.message,
            format!("{tla} is the TLA+ name; in Talia it is {talia} (use talia:{library})")
        );

        let imported_source = format!("use talia:{library}\n{source}");
        let imported = project(&[("spec.tal", &imported_source)], "spec.tal")
            .and_then(|loaded| check::check_with_names(loaded.declarations, loaded.names))
            .err()
            .unwrap();
        assert_eq!(
            imported.message,
            format!("{tla} is the TLA+ name; in Talia it is {talia}")
        );
    }
}

#[test]
fn sequence_community_names_suggest_core_list_functions_without_use_help() {
    for (tla, talia) in [
        ("IsPrefix", "list.is_prefix"),
        ("IsStrictPrefix", "list.is_strict_prefix"),
        ("RemoveAt", "list.remove_at"),
        ("Remove", "list.remove_all"),
        ("LongestCommonPrefix", "list.longest_common_prefix"),
        ("ToSet", "list.to_set"),
        ("SetToSeqs", "list.permutations"),
        ("BoundedSeq", "list.bounded"),
        ("SeqOf", "list.bounded"),
    ] {
        let source = format!(
            "const bad = {tla}(0)\nstate done: Bool\ninit {{ done = False }}\nstep {{ next {{}} }}\nspec main {{}}\n"
        );
        let error = project(&[("spec.tal", &source)], "spec.tal")
            .and_then(|loaded| check::check_with_names(loaded.declarations, loaded.names))
            .err()
            .unwrap();
        assert_eq!(
            error.message,
            format!("{tla} is the TLA+ name; in Talia it is {talia}")
        );
    }

    for local in ["SeqToSet", "PermSeqs", "Index", "Rotation", "Rotations"] {
        let source = format!(
            "const bad = {local}(0)\nstate done: Bool\ninit {{ done = False }}\nstep {{ next {{}} }}\nspec main {{}}\n"
        );
        let error = project(&[("spec.tal", &source)], "spec.tal")
            .and_then(|loaded| check::check_with_names(loaded.declarations, loaded.names))
            .err()
            .unwrap();
        assert_eq!(error.message, format!("unknown name {local}"));
    }
}

#[test]
fn ordered_community_names_suggest_core_functions_without_use_help() {
    for (tla, talia) in [
        ("SetToSeq", "set.to_list"),
        ("Max", "set.max"),
        ("Min", "set.min"),
    ] {
        let source = format!(
            "const bad = {tla}(0)\nstate done: Bool\ninit {{ done = False }}\nstep {{ next {{}} }}\nspec main {{}}\n"
        );
        let error = project(&[("spec.tal", &source)], "spec.tal")
            .and_then(|loaded| check::check_with_names(loaded.declarations, loaded.names))
            .err()
            .unwrap();
        assert_eq!(
            error.message,
            format!("{tla} is the TLA+ name; in Talia it is {talia}")
        );
    }
}

#[test]
fn fold_library_uses_engine_builtins_and_native_agrees_with_the_fixture() {
    let (checked, compilation) = fold_fixture("tests/fixtures/folds/engine-agreement.tal");
    assert!(
        compilation
            .source
            .function_contracts
            .values()
            .all(|contract| !contract.recursive)
    );
    let folds = compilation
        .source
        .expressions
        .iter()
        .filter(|expression| {
            matches!(
                expression.kind,
                core::ExprKind::Builtin(
                    core::Builtin::FoldSet
                        | core::Builtin::FoldFunctionOn
                        | core::Builtin::FoldFunction
                        | core::Builtin::SumBy
                        | core::Builtin::FoldList,
                    _
                )
            )
        })
        .count();
    assert!(folds >= 5, "resolved {folds} fold expressions");
    assert!(
        compilation
            .artifacts
            .source
            .contains("LET RECURSIVE TaliaSetFold_")
    );
    assert!(compilation.artifacts.source.contains("LET TaliaListFold_"));
    assert!(
        !compilation
            .artifacts
            .source
            .contains("RECURSIVE def_talia__functions__fold")
    );
    assert!(!compilation.artifacts.source.contains("intrinsic_fold"));
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report.jobs.iter().all(|job| job.actual == Actual::Holds),
        "{report:#?}"
    );
}

#[test]
fn recursive_fold_oracle_agrees_with_builtins_on_native() {
    let (checked, compilation) = fold_fixture("tests/fixtures/folds/recursive-oracle.tal");
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report.jobs.iter().all(|job| job.actual == Actual::Holds),
        "{report:#?}"
    );
}

#[test]
fn scenario_can_bind_a_qualified_loaded_parameter() {
    let loaded = project(
        &[
            (
                "spec.tal",
                "use bakery\ninit { bakery.value = 0 }\nstep { next {} }\nscenario small { bakery.n = 3 }\nspec main {}\n",
            ),
            ("bakery.tal", "param n: Int\nstate value: Int\n"),
        ],
        "spec.tal",
    )
    .unwrap();
    let scenario = loaded
        .declarations
        .iter()
        .find(|declaration| matches!(declaration.kind, DeclKind::Scenario { .. }))
        .unwrap();
    let DeclKind::Scenario { values, .. } = &scenario.kind else {
        unreachable!()
    };
    assert_eq!(values[0].0, "bakery__n");
    check::check_with_names(loaded.declarations, loaded.names).unwrap();
}

#[test]
fn stateful_builtin_instances_substitute_types_and_keep_authored_names() {
    let loaded = project(
        &[(
            "spec.tal",
            "use talia:channel\n\ntype Request { Get }\ntype Reply { Ok }\n\ninst requests = channel(msg = Request, cap = 2)\ninst replies = channel(msg = Reply, cap = 1)\n\nstep {\n  choose {\n    requests.send(Get)\n    replies.send(Ok)\n    next {}\n  }\n}\n\ninvariant bounded { requests.buffer.size <= 2 && replies.buffer.size <= 1 }\nspec main {}\n",
        )],
        "spec.tal",
    )
    .unwrap();
    assert_eq!(loaded.names.display("requests__buffer"), "requests.buffer");
    assert_eq!(loaded.names.display("replies__buffer"), "replies.buffer");
    assert!(
        !loaded
            .declarations
            .iter()
            .any(|declaration| declaration.name == "talia__channel__buffer")
    );
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    assert_eq!(
        checked.types.show(checked.globals["requests__buffer"]),
        "List(Request)"
    );
    assert_eq!(
        checked.types.show(checked.globals["replies__buffer"]),
        "List(Reply)"
    );
}

#[test]
fn indexed_instances_lift_state_actions_and_fairness() {
    let loaded = project(
        &[(
            "spec.tal",
            "use talia:channel\n\ntype Message { Ping }\nparam node: Set(Int)\n\ninst nodes[n in node] = channel(msg = Message, cap = 1)\n\nstep { choose n in node { nodes[n].send(Ping) } }\ntemporal eventually_full { eventually { any n in node { nodes[n].buffer.size == 1 } } }\nspec main {\n  fair nodes[n].send\n  run one, two\n}\nscenario one { node = set.of(0) }\nscenario two { node = set.of(0, 1) }\n",
        )],
        "spec.tal",
    )
    .unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    assert_eq!(
        checked.types.show(checked.globals["nodes__buffer"]),
        "Map(Int, List(Message))"
    );
    let emitted = backend::emit(&checked, "Model").unwrap();
    assert!(emitted.source.contains("nodes__send"));
}

#[test]
fn mapped_instances_add_derived_state_and_action_predicates_without_state() {
    let loaded = project(
        &[
            (
                "concrete.tal",
                "use abstract\nstate concrete_count: 0..2\ninit { concrete_count = 0 }\naction add { require concrete_count < 2\nnext { concrete_count' = concrete_count + 1 } }\ninst sequential = abstract() maps {\n  count = concrete_count\n}\nstep { choose { add\nnext {} } }\ninvariant action_matches { add => sequential.inc }\ninvariant abstract_property { sequential.nonnegative }\nspec main { refines sequential }\n",
            ),
            (
                "abstract.tal",
                "state count: 0..2\ninit { count = 0 }\nupdate bump() { count' = count + 1 }\naction inc { require count < 2\nnext { bump() } }\nstep { inc }\ninvariant nonnegative { count >= 0 }\nspec behavior {}\n",
            ),
        ],
        "concrete.tal",
    )
    .unwrap();
    assert_eq!(
        loaded
            .declarations
            .iter()
            .filter(|declaration| matches!(declaration.kind, DeclKind::State { .. }))
            .count(),
        1
    );
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    assert!(checked.globals.contains_key("sequential__count"));
    assert!(checked.globals.contains_key("sequential__inc"));
    let compilation = backend::compile(&checked, "Model").unwrap();
    let jobs = talia::plan::jobs(&checked).unwrap();
    let refinement = jobs
        .iter()
        .find(|job| job.kind == "refinement")
        .expect("refinement job");
    assert_eq!(refinement.property, "sequential");
    assert!(
        refinement
            .config
            .contains("PROPERTIES TaliaRefinementSafety_")
    );
    assert!(
        compilation
            .artifacts
            .source
            .contains("sequential == INSTANCE")
    );
    assert!(
        compilation
            .artifacts
            .source
            .contains("v_count <- def_sequential__count")
    );
    assert_eq!(
        jobs.iter()
            .filter(|job| job.property.contains("refinement_"))
            .count(),
        0
    );
    let report = talia::explore::check(&compilation.source, &checked, &jobs);
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.kind == "refinement")
            .unwrap()
            .actual,
        talia::trace::Actual::Holds
    );
}

#[test]
fn broken_refinement_reports_concrete_and_mapped_state() {
    let loaded = project(
        &[
            (
                "concrete.tal",
                "use abstract\nstate count: 0..4\ninit { count = 0 }\naction add_two { require count < 3\nnext { count' = count + 2 } }\ninst sequential = abstract() maps {}\nstep { choose { add_two\nnext {} } }\nspec main { refines sequential }\n",
            ),
            (
                "abstract.tal",
                "state count: 0..4\ninit { count = 0 }\naction inc { require count < 4\nnext { count' = count + 1 } }\nstep { inc }\nspec behavior {}\n",
            ),
        ],
        "concrete.tal",
    )
    .unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let jobs = talia::plan::jobs(&checked).unwrap();
    let report = talia::explore::check(&compilation.source, &checked, &jobs);
    let refinement = report
        .jobs
        .iter()
        .find(|job| job.kind == "refinement")
        .unwrap();
    assert_eq!(refinement.actual, talia::trace::Actual::Counterexample);
    let trace = refinement.trace.as_ref().unwrap();
    assert!(
        trace
            .steps
            .last()
            .unwrap()
            .mapped
            .as_ref()
            .unwrap()
            .contains_key("sequential")
    );
    assert!(report.json().contains("\"mapped\""));
}

#[test]
fn refinement_checks_the_mapped_initial_state() {
    let loaded = project(
        &[
            (
                "concrete.tal",
                "use abstract\nstate count: Int\ninit { count = 1 }\ninst target = abstract() maps {}\nstep { next {} }\nspec main { refines target }\n",
            ),
            (
                "abstract.tal",
                "state count: Int\ninit { count = 0 }\nstep { next {} }\nspec behavior {}\n",
            ),
        ],
        "concrete.tal",
    )
    .unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let refinement = report
        .jobs
        .iter()
        .find(|job| job.kind == "refinement")
        .unwrap();
    assert_eq!(refinement.actual, Actual::Counterexample);
    assert!(refinement.trace.as_ref().unwrap().steps[0].initial);
}

#[test]
fn indexed_mapped_instances_quantify_refinement_and_action_predicates() {
    let loaded = project(
        &[
            (
                "concrete.tal",
                "use abstract\nparam nodes: Set(Int)\nstate counts[nodes]: 0..2\ninit { counts |-> 0 }\naction inc(n: Int) { require n in nodes && counts[n] < 2\nnext { counts'[n] = counts[n] + 1 } }\ninst sequential[n in nodes] = abstract() maps {\n  abstract_count = counts[n]\n}\nstep { choose {\naction { choose n in nodes { inc(n) } }\nnext {}\n} }\ninvariant matching { all n in nodes { inc(n) => sequential[n].inc } }\nscenario pair { nodes = {1, 2} }\nspec main { refines sequential\nrun pair }\n",
            ),
            (
                "abstract.tal",
                "state abstract_count: 0..2\ninit { abstract_count = 0 }\naction inc { require abstract_count < 2\nnext { abstract_count' = abstract_count + 1 } }\nstep { inc }\nspec behavior {}\n",
            ),
        ],
        "concrete.tal",
    )
    .unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let outer = compilation
        .artifacts
        .source
        .split("sequential(talia_refinement_index) == INSTANCE")
        .next()
        .unwrap();
    assert!(!outer.contains("v_abstract_count"), "{outer}");
    let nested = compilation
        .artifacts
        .modules
        .iter()
        .find(|(name, _)| name == "TaliaRefinementModule_sequential")
        .map(|(_, source)| source)
        .unwrap();
    assert!(nested.contains("v_abstract_count"), "{nested}");
    assert!(!nested.contains("v_counts"), "{nested}");
    let jobs = talia::plan::jobs(&checked).unwrap();
    let report = talia::explore::check(&compilation.source, &checked, &jobs);
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.kind == "refinement")
            .unwrap()
            .actual,
        talia::trace::Actual::Holds
    );
}

#[test]
fn refinement_requires_an_authored_spec_name_when_ambiguous() {
    let error = project(
        &[
            (
                "concrete.tal",
                "use abstract\nstate count: Int\ninit { count = 0 }\ninst target = abstract() maps {}\nstep { next {} }\nspec main { refines target }\n",
            ),
            (
                "abstract.tal",
                "state count: Int\ninit { count = 0 }\nstep { next {} }\nspec first {}\nspec second {}\n",
            ),
        ],
        "concrete.tal",
    )
    .unwrap_err();
    assert_eq!(
        error.message,
        "abstract has several specs: first, second; write refines target.<spec_name>"
    );
}

#[test]
fn generated_two_state_refinement_relations_do_not_warn_about_precedence() {
    let loaded = project(
        &[
            (
                "concrete.tal",
                "use abstract\nstate a: Bool\nstate b: Bool\ninit { a = False\nb = False }\naction raise { next { a' = True } }\ninst target = abstract() maps {\n  abstract_a = a\n  abstract_b = b\n}\nstep { raise }\nspec main { refines target }\n",
            ),
            (
                "abstract.tal",
                "state abstract_a: Bool\nstate abstract_b: Bool\ninit { abstract_a = False\nabstract_b = False }\naction raise { next { abstract_a' = True } }\nstep { raise }\nspec behavior {}\n",
            ),
        ],
        "concrete.tal",
    )
    .unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    assert!(
        check::warnings(&checked)
            .into_iter()
            .all(|warning| warning.kind != check::CheckWarningKind::NonCanonicalPrecedence)
    );
}

#[test]
fn indexed_instance_domain_must_have_a_declared_finite_shape() {
    let error = project(
        &[(
            "spec.tal",
            "use talia:channel\ntype Message { Ping }\nconst nodes = set.of(0, 1)\ninst cells[n in nodes] = channel(msg = Message, cap = 1)\n",
        )],
        "spec.tal",
    )
    .unwrap_err();
    assert_eq!(
        error.message,
        "indexed instance domain must be a finite param set, enum, or range"
    );
}

#[test]
fn indexed_instances_lift_existing_fixed_maps_to_nested_maps() {
    let loaded = project(
        &[
            (
                "spec.tal",
                "use bucket\nparam node: Set(Int)\nparam key_set: Set(Int)\ninst buckets[n in node] = bucket(keys = key_set)\nstep { choose n in node, key in key_set { buckets[n].mark(key) } }\ninvariant valid { all n in node, key in key_set { buckets[n].seen[key] || !buckets[n].seen[key] } }\nspec main { run small }\nscenario small {\n  node = set.of(0, 1)\n  key_set = set.of(2, 3)\n}\n",
            ),
            (
                "bucket.tal",
                "param keys: Set(Int)\npub state seen[keys]: Bool\ninit { seen |-> False }\npub action mark(key: Int) { next { seen'[key] = True } }\n",
            ),
        ],
        "spec.tal",
    )
    .unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    assert_eq!(
        checked.types.show(checked.globals["buckets__seen"]),
        "Map(Int, Map(Int, Bool))"
    );
    backend::emit(&checked, "Model").unwrap();
}

#[test]
fn stateful_builtins_require_instances_and_guard_public_state() {
    let direct = project(
        &[("spec.tal", "use talia:channel\nconst bad = channel.send\n")],
        "spec.tal",
    )
    .unwrap_err();
    assert_eq!(
        direct.message,
        "channel declares state, so channel.send needs an instance; declare one with\n  inst <name> = channel(cap = ..., msg = ...) and call <name>.send"
    );

    let star = project(&[("spec.tal", "use talia:channel *\n")], "spec.tal").unwrap_err();
    assert_eq!(
        star.message,
        "channel declares state, so channel needs an instance; declare one with\n  inst <name> = channel(cap = ..., msg = ...) and call <name>.<action>"
    );

    let guarded = project(
        &[(
            "spec.tal",
            "use talia:channel\ntype Message { Ping }\ninst queue = channel(msg = Message, cap = 1)\ninit { queue.buffer = [] }\n",
        )],
        "spec.tal",
    )
    .unwrap_err();
    assert_eq!(
        guarded.message,
        "instance queue keeps its own init; give it a different start through a module parameter"
    );

    let fixed = project(
        &[(
            "spec.tal",
            "use talia:channel\ntype Message { Ping }\ninst queue = channel(msg = Message, cap = 1)\nscenario bad { queue.cap = 2 }\n",
        )],
        "spec.tal",
    )
    .unwrap_err();
    assert_eq!(
        fixed.message,
        "instance parameter cap is fixed and cannot be changed by a scenario"
    );
}

#[test]
fn package_entry_cannot_write_nested_instance_state() {
    let manifest = "[project]\nname = \"site\"\nminimum-talia-version = \"0.1.0\"\n\n[dependencies]\npipes = { git = \"https://invalid.example/pipes.git\", version = \"v1.0.0\" }\n";
    let dependency_manifest = "[project]\nname = \"pipes\"\nminimum-talia-version = \"0.1.0\"\n";
    let entry = "use pipes/queue as queue_module\n\ninst fifo = queue_module()\n\nstep {\n  next { fifo.in_chan.val' = 1 - fifo.in_chan.val }\n}\n\nspec main {}\n";
    let error = project(
        &[
            ("talia.toml", manifest),
            ("model.tal", entry),
            ("@deps/pipes/talia.toml", dependency_manifest),
            (
                "@deps/pipes/channel.tal",
                "pub state val: 0..1\ninit { val = 0 }\n",
            ),
            (
                "@deps/pipes/queue.tal",
                "use pipes/channel\ninst in_chan = channel()\n",
            ),
        ],
        "model.tal",
    )
    .unwrap_err();
    assert_eq!(
        error.message,
        "only instance fifo's own actions may write fifo.in_chan.val"
    );
    assert_eq!(error.span.file, "model.tal");
    assert_eq!((error.span.line, error.span.column), (6, 10));
}

#[test]
fn instance_function_and_update_method_forms_name_the_functional_spelling() {
    let module = "pub state count: Int\ninit { count = 0 }\npub fn plus(amount: Int) -> Int { count + amount }\npub update add(amount: Int) { count' = count + amount }\n";
    for (entry, expected) in [
        (
            "use counter\ninst c = counter()\nstep { next {} }\ninvariant bad { c.plus(1) > 0 }\n",
            "call plus(c, 1): the instance is the first argument",
        ),
        (
            "use counter\ninst c = counter()\naction bad { next { c.add(1) } }\nstep { bad }\n",
            "call add(c, 1): the instance is the first argument",
        ),
    ] {
        let error = project(
            &[("model.tal", entry), ("counter.tal", module)],
            "model.tal",
        )
        .unwrap_err();
        assert_eq!(error.message, expected);
    }
}

#[test]
fn instance_init_and_mapped_update_calls_have_exact_guidance() {
    let ordinary = project(
        &[
            (
                "model.tal",
                "use counter\ninst c = counter()\ninit { c.count = 5 }\nstep { next {} }\n",
            ),
            ("counter.tal", "pub state count: Int\ninit { count = 0 }\n"),
        ],
        "model.tal",
    )
    .unwrap_err();
    assert_eq!(
        ordinary.message,
        "instance c keeps its own init; give it a different start through a module parameter"
    );

    let mapped = project(
        &[
            (
                "model.tal",
                "use abstract\nstate count: Int\ninit { count = 0 }\ninst c = abstract() maps {}\naction bad { next { add(c, 1) } }\nstep { bad }\n",
            ),
            (
                "abstract.tal",
                "pub state count: Int\ninit { count = 0 }\npub update add(amount: Int) { count' = count + amount }\npub action inc { next { add(1) } }\nstep { inc }\nspec main {}\n",
            ),
        ],
        "model.tal",
    )
    .unwrap_err();
    assert_eq!(
        mapped.message,
        "update add cannot be called through mapped instance c; mapped instances own no state"
    );
}

#[test]
fn project_state_module_is_a_template_when_instantiated() {
    let loaded = project(
        &[
            (
                "spec.tal",
                "use cell\ninst left = cell(initial = False)\ninst right = cell(initial = True)\nstep {\n  choose {\n    left.flip\n    right.flip\n    next {}\n  }\n}\ninvariant valid { left.value || !left.value }\nspec main {}\n",
            ),
            (
                "cell.tal",
                "param initial: Bool\npub state value: Bool\ninit { value = initial }\npub action flip { next { value' = !value } }\n",
            ),
        ],
        "spec.tal",
    )
    .unwrap();
    assert!(
        !loaded
            .declarations
            .iter()
            .any(|declaration| matches!(declaration.kind, DeclKind::Param(_)))
    );
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    talia::plan::jobs(&checked).unwrap();
}

#[test]
fn generated_prefixes_are_sanitized_distinct_and_table_driven() {
    let loaded = project(
        &[
            (
                "spec.tal",
                "use functions as project_functions\nuse talia:functions as builtin_functions\nuse a__b as ab *\nstate ok: Bool\ninit { ok = ab.max_value == 1 }\nstep { next {} }\nspec main {}\n",
            ),
            (
                "functions.tal",
                "fn range(f: Map(Int, Int)) -> Set(Int) { { f[key] for key in map.keys(f) } }\n",
            ),
            ("a__b.tal", "type Mode { Idle }\nconst max_value = 1\n"),
        ],
        "spec.tal",
    )
    .unwrap();
    assert_eq!(loaded.names.display("functions__range"), "functions.range");
    assert_eq!(
        loaded.names.display("talia__functions__range"),
        "talia.functions.range"
    );
    assert_eq!(loaded.names.display("a__b__max_value"), "max_value");
    assert_eq!(loaded.names.qualified("a__b__max_value"), "a__b.max_value");
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    assert!(checked.globals.contains_key("functions__range"));
    assert!(checked.globals.contains_key("talia__functions__range"));
    assert!(checked.constructors.contains_key("A__b__Idle"));

    let collision = project(
        &[
            (
                "spec.tal",
                "use lib/zseq as nested\nuse lib__zseq as flat\n",
            ),
            ("lib/zseq.tal", "const left = 1\n"),
            ("lib__zseq.tal", "const right = 2\n"),
        ],
        "spec.tal",
    )
    .unwrap_err();
    assert!(collision.message.contains("lib/zseq.tal"), "{collision}");
    assert!(collision.message.contains("lib__zseq.tal"), "{collision}");
    assert!(collision.message.contains("lib__zseq"), "{collision}");

    let sanitized_collision = project(
        &[
            ("spec.tal", "use a-b as dashed\nuse a_b as underscored\n"),
            ("a-b.tal", "const left = 1\n"),
            ("a_b.tal", "const right = 2\n"),
        ],
        "spec.tal",
    )
    .unwrap_err();
    assert!(sanitized_collision.message.contains("a-b.tal"));
    assert!(sanitized_collision.message.contains("a_b.tal"));

    let reserved = project(&[("spec.tal", "const bad__name = 1\n")], "spec.tal").unwrap_err();
    assert!(reserved.message.contains("cannot contain `__`"));
}

#[test]
fn hyphenated_modules_require_aliases_and_selection_uses_qualified_authored_names() {
    let error = project(
        &[
            ("spec.tal", "use simple-read-first\n"),
            ("simple-read-first.tal", "const value = 1\n"),
        ],
        "spec.tal",
    )
    .unwrap_err();
    assert!(error.message.contains("add `as <name>`"), "{error}");

    let loaded = project(
        &[
            (
                "spec.tal",
                "use left\nuse right\nstate value: Int\ninit { value = 0 }\nstep { next {} }\nscenario small {}\nspec main {}\n",
            ),
            ("left.tal", "invariant safe { True }\n"),
            ("right.tal", "invariant safe { True }\n"),
        ],
        "spec.tal",
    )
    .unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let jobs = talia::plan::jobs(&checked).unwrap();
    let ambiguous = talia::plan::select_jobs(
        &checked,
        &jobs,
        &talia::plan::SelectionRequest {
            scenario: vec![],
            property: vec!["safe".into()],
        },
    )
    .err()
    .expect("ambiguous short property is rejected");
    assert!(ambiguous.contains("left.safe"), "{ambiguous}");
    assert!(ambiguous.contains("right.safe"), "{ambiguous}");
    let selected = talia::plan::select_jobs(
        &checked,
        &jobs,
        &talia::plan::SelectionRequest {
            scenario: vec![],
            property: vec!["left.safe".into()],
        },
    )
    .unwrap();
    assert!(
        selected
            .selected
            .iter()
            .all(|job| job.property == "left__safe")
    );
    assert!(
        selected.selected[0]
            .json()
            .contains("\"property\":\"left.safe\"")
    );
}

mod tool_apalache;
mod tool_tlc;
mod tool_z3;

fn verdict_fixture(name: &str) -> (check::Checked, backend::Compilation) {
    let loaded = fixture_project(
        std::path::Path::new("tests/fixtures/correctness"),
        &format!("{name}.tal"),
    );
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

#[test]
fn mapped_scalar_and_indexed_primes_fail_when_the_state_increases() {
    for name in ["c28-scalar", "c28", "c28-mapped-parenthesized"] {
        let (checked, compilation) = verdict_fixture(name);
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert_eq!(
            report
                .jobs
                .iter()
                .find(|job| job.property == "abstract_step")
                .unwrap()
                .actual,
            Actual::Counterexample,
            "{name}: {report:#?}"
        );
    }
}

const FIXED_PARAMETER: &str = "param ids: Set(Int)
state open: Set(Int)
init { open = {} }
action enter(t: Int) {
  require t notin open
  next { open' = open union {t} }
}
step { choose t in ids { enter(t) } }
spec main {}
";

fn owner_of_fixed_parameter(prefix: &str, argument: &str, maps: &str) -> String {
    format!(
        "use fixed_parameter
state cur: Set(Int)
state o: Set(Int)
{prefix}init {{
  cur = {{1}}
  o = {{}}
}}
inst a = fixed_parameter(ids = {argument}){maps}
step {{ next {{}} }}
spec main {{}}
"
    )
}

#[test]
fn an_instance_argument_that_reads_state_is_an_error() {
    let mapped = " maps {\n  open = o\n}";
    for (prefix, argument, maps, detail) in [
        ("", "cur", mapped, "cur is state"),
        ("", "cur union {2}", mapped, "cur is state"),
        ("derived live = cur\n", "live", mapped, "live reads state"),
        ("", "cur", "", "cur is state"),
    ] {
        let source = owner_of_fixed_parameter(prefix, argument, maps);
        let loaded = project(
            &[
                ("main.tal", &source),
                ("fixed_parameter.tal", FIXED_PARAMETER),
            ],
            "main.tal",
        )
        .unwrap();
        let Err(error) = check::check_with_names(loaded.declarations, loaded.names) else {
            panic!("an argument that reads state was accepted: {source}");
        };
        assert_eq!(
            error.message,
            format!("instance arguments must be constant expressions; {detail}"),
            "{source}"
        );
        assert_eq!(
            &source[error.span.start..error.span.end],
            argument,
            "{source}"
        );
    }
}

#[test]
fn an_instance_argument_from_constants_compiles() {
    let mapped = " maps {\n  open = o\n}";
    for (prefix, argument, maps) in [
        ("", "{1, 2}", mapped),
        (
            "const base = {1}\nconst wider = base union {2}\n",
            "wider",
            mapped,
        ),
        (
            "fn widen(s: Set(Int)) -> Set(Int) { s union {2} }\n",
            "widen({1})",
            "",
        ),
    ] {
        let source = owner_of_fixed_parameter(prefix, argument, maps);
        let loaded = project(
            &[
                ("main.tal", &source),
                ("fixed_parameter.tal", FIXED_PARAMETER),
            ],
            "main.tal",
        )
        .unwrap();
        let checked = check::check_with_names(loaded.declarations, loaded.names)
            .unwrap_or_else(|error| panic!("{source}: {error}"));
        backend::compile(&checked, "Model").unwrap();
    }
}
