use super::*;
use crate::{backend, check, modules, parser};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
struct RecordingSolver {
    commands: Vec<String>,
}

impl RecordingSolver {
    fn record(&mut self, command: String) -> Result<(), String> {
        self.commands.push(command);
        Ok(())
    }
}

impl Solver for RecordingSolver {
    fn raw(&mut self, command: &str) -> Result<(), String> {
        self.record(command.into())
    }

    fn declare_sort(&mut self, name: &str, arity: usize) -> Result<(), String> {
        self.record(format!("(declare-sort {name} {arity})"))
    }

    fn declare_const(&mut self, name: &str, sort: &str) -> Result<(), String> {
        self.record(format!("(declare-const {name} {sort})"))
    }

    fn declare_fun(&mut self, name: &str, arguments: &[&str], result: &str) -> Result<(), String> {
        self.record(format!(
            "(declare-fun {name} ({}) {result})",
            arguments.join(" ")
        ))
    }

    fn assert(&mut self, term: &str) -> Result<(), String> {
        self.record(format!("(assert {term})"))
    }

    fn check_sat(&mut self) -> Result<Sat, String> {
        Err("recording solver cannot check satisfiability".into())
    }

    fn get_model(&mut self) -> Result<String, String> {
        Err("recording solver has no model".into())
    }

    fn get_values(&mut self, _: &[String]) -> Result<Vec<(String, String)>, String> {
        Err("recording solver has no values".into())
    }

    fn push(&mut self) -> Result<(), String> {
        self.record("(push 1)".into())
    }

    fn pop(&mut self) -> Result<(), String> {
        self.record("(pop 1)".into())
    }
}

pub(super) fn compile(source: &str) -> (Checked, backend::Compilation) {
    let checked = check::check(parser::parse("encoder.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn compile_module(path: &str, source: &str) -> (Checked, backend::Compilation) {
    let provider =
        modules::FileMapProvider::new(BTreeMap::from([(path.to_string(), source.to_string())]))
            .unwrap();
    let loaded = modules::load(&provider, path).unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn collect_atoms(expression: &SExpr, output: &mut BTreeSet<String>) {
    match expression {
        SExpr::Atom(value) => {
            output.insert(value.clone());
        }
        SExpr::List(values) => {
            for value in values {
                collect_atoms(value, output);
            }
        }
    }
}

fn atom(value: &SExpr) -> Option<&str> {
    let SExpr::Atom(value) = value else {
        return None;
    };
    Some(value)
}

fn audit_term(expression: &SExpr, globals: &BTreeSet<String>, bound: &BTreeSet<String>) {
    const BUILTINS: &[&str] = &[
        "true", "false", "Int", "Bool", "Array", "and", "or", "not", "=>", "=", "distinct", "ite",
        "+", "-", "*", "div", "mod", "<", "<=", ">", ">=", "select", "store", "as", "const", "_",
        "is",
    ];
    match expression {
        SExpr::Atom(value) => {
            let literal =
                value.parse::<i128>().is_ok() || value.starts_with('"') || value.starts_with('#');
            assert!(
                literal
                    || BUILTINS.contains(&value.as_str())
                    || globals.contains(value)
                    || bound.contains(value),
                "undeclared SMT symbol {value}"
            );
        }
        SExpr::List(values) if values.is_empty() => {}
        SExpr::List(values) if values.first().and_then(atom) == Some("let") => {
            let SExpr::List(bindings) = &values[1] else {
                panic!("malformed SMT let bindings")
            };
            let mut inner = bound.clone();
            for binding in bindings {
                let SExpr::List(binding) = binding else {
                    panic!("malformed SMT let binding")
                };
                let name = atom(&binding[0]).expect("SMT let binding name");
                audit_term(&binding[1], globals, bound);
                inner.insert(name.into());
            }
            audit_term(&values[2], globals, &inner);
        }
        SExpr::List(values)
            if matches!(values.first().and_then(atom), Some("forall" | "exists")) =>
        {
            let SExpr::List(bindings) = &values[1] else {
                panic!("malformed SMT quantifier bindings")
            };
            let mut inner = bound.clone();
            for binding in bindings {
                let SExpr::List(binding) = binding else {
                    panic!("malformed SMT quantifier binding")
                };
                inner.insert(atom(&binding[0]).expect("SMT binder name").into());
            }
            audit_term(&values[2], globals, &inner);
        }
        SExpr::List(values) => {
            for value in values {
                audit_term(value, globals, bound);
            }
        }
    }
}

fn audit_commands(commands: &[String]) {
    let parsed = commands
        .iter()
        .map(|command| SExpr::parse(command).unwrap())
        .collect::<Vec<_>>();
    let mut globals = BTreeSet::new();
    for command in &parsed {
        let SExpr::List(values) = command else {
            continue;
        };
        match values.first().and_then(atom) {
            Some("declare-sort" | "declare-const" | "declare-fun" | "define-fun") => {
                globals.insert(atom(&values[1]).expect("SMT declaration name").into());
            }
            Some("declare-datatypes") => collect_atoms(command, &mut globals),
            _ => {}
        }
    }
    for command in &parsed {
        let SExpr::List(values) = command else {
            continue;
        };
        if values.first().and_then(atom) == Some("assert") {
            audit_term(&values[1], &globals, &BTreeSet::new());
        } else if values.first().and_then(atom) == Some("define-fun") {
            let SExpr::List(parameters) = &values[2] else {
                panic!("malformed SMT helper parameters")
            };
            let bound = parameters
                .iter()
                .map(|parameter| {
                    let SExpr::List(pair) = parameter else {
                        panic!("malformed SMT helper parameter")
                    };
                    atom(&pair[0]).unwrap().to_owned()
                })
                .collect();
            audit_term(&values[4], &globals, &bound);
        }
    }
}

fn record_encoding(checked: &Checked, compilation: &backend::Compilation) -> (usize, usize) {
    let mut total_bytes = 0usize;
    let mut largest_command = 0usize;
    let list_bounds = crate::backend::list_bounds::analyze(&compilation.source, Some(1))
        .expect("test model list bounds");
    for job in &compilation.artifacts.jobs {
        let mut encoder =
            Encoder::new(&compilation.source, checked, &job.scenario, &list_bounds).unwrap();
        let mut solver = RecordingSolver::default();
        encoder.declare_prelude(&mut solver).unwrap();
        let base_errors = encoder.encode_base(&mut solver).unwrap();
        for error in base_errors {
            solver.assert(&error.condition).unwrap();
        }
        for observation in &encoder.observations {
            solver.assert(&observation.condition).unwrap();
            solver
                .assert(&format!("(= {} {})", observation.term, observation.term))
                .unwrap();
        }
        let step_errors = encoder.encode_step(&mut solver, 0).unwrap();
        for error in step_errors {
            solver.assert(&error.condition).unwrap();
        }
        let error_start = encoder.errors.len();
        let property = encoder.property_term(job, 0).unwrap();
        encoder.declare_pending(&mut solver).unwrap();
        solver.assert(&property).unwrap();
        for error in &encoder.errors[error_start..] {
            solver.assert(&error.condition).unwrap();
        }
        for observation in &encoder.observations {
            solver.assert(&observation.condition).unwrap();
            solver
                .assert(&format!("(= {} {})", observation.term, observation.term))
                .unwrap();
        }
        audit_commands(&solver.commands);
        for command in solver.commands {
            largest_command = largest_command.max(command.len());
            total_bytes += command.len();
        }
    }
    (largest_command, total_bytes)
}

#[test]
fn preview_contains_incremental_state_and_stuttering() {
    if crate::test_tools::skip_without(
        "Z3",
        super::super::solver::discover().is_ok(),
        "preview_contains_incremental_state_and_stuttering",
    ) {
        return;
    }
    let (checked, compilation) = compile(
        "state n: 0..2\ninit { n = 0 }\naction inc {\n  require n < 2\n  next { n' = n + 1 }\n}\nstep {\n  choose {\n    inc\n    action { next {} }\n  }\n}\ninvariant safe { n <= 2 }\nspec main {}\n",
    );
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "safe")
        .unwrap();
    let text = encode_preview(&compilation.source, &checked, job, 2).unwrap();
    assert!(text.contains("(declare-const s_0@2 Int)"));
    assert!(text.contains("(= action@0 0)"));
    assert!(!text.contains("214748364"));
    assert!(!text.contains("(push 1)"));
}

#[test]
fn five_item_list_uses_the_model_derived_capacity() {
    if crate::test_tools::skip_without(
        "Z3",
        super::super::solver::discover().is_ok(),
        "five_item_list_uses_the_model_derived_capacity",
    ) {
        return;
    }
    let (checked, compilation) = compile(
        "state xs\ninit { xs = list.of(1, 2, 3, 4, 5) }\nstep { next {} }\ninvariant safe { list.length(xs) == 5 }\nspec main {}\n",
    );
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "safe")
        .unwrap();
    let preview = encode_preview(&compilation.source, &checked, job, 1).unwrap();
    assert!(
        preview.contains("(declare-const s_0@0 List_I)"),
        "{preview}"
    );
    assert!(preview.contains(" 4 5) 5)"), "{preview}");
    assert!(!preview.contains("symbolic bound of 4"), "{preview}");
}

#[test]
fn collection_fixtures_encode_to_small_well_scoped_smt_without_z3() {
    let list = compile(include_str!(
        "../../../tests/fixtures/contracts/list_comprehensions.tal"
    ));
    let list_functions = compile(include_str!(
        "../../../tests/fixtures/contracts/list_functions.tal"
    ));
    let ordered_collections = compile(include_str!(
        "../../../tests/fixtures/contracts/ordered_collections.tal"
    ));
    let ordered_composites = compile(include_str!(
        "../../../tests/fixtures/contracts/ordered_composites.tal"
    ));
    let ordered_nested = compile(include_str!(
        "../../../tests/fixtures/contracts/ordered_nested.tal"
    ));
    let ordered_tuples = compile(include_str!(
        "../../../tests/fixtures/contracts/ordered_tuples.tal"
    ));
    let bounded_lists = compile(include_str!(
        "../../../tests/fixtures/contracts/bounded_lists.tal"
    ));
    let fold_path = "tests/fixtures/folds/engine-agreement.tal";
    let folds = compile_module(
        fold_path,
        include_str!("../../../tests/fixtures/folds/engine-agreement.tal"),
    );
    for (name, (checked, compilation)) in [
        ("list comprehensions", list),
        ("list functions", list_functions),
        ("ordered collections", ordered_collections),
        ("ordered composites", ordered_composites),
        ("ordered nested values", ordered_nested),
        ("ordered tuples", ordered_tuples),
        ("bounded lists", bounded_lists),
        ("folds", folds),
    ] {
        let (largest_command, total_bytes) = record_encoding(&checked, &compilation);
        assert!(
            largest_command < 8 * 1024 * 1024,
            "{name} produced a {largest_command}-byte SMT command"
        );
        assert!(
            total_bytes < 64 * 1024 * 1024,
            "{name} produced {total_bytes} bytes of SMT"
        );
    }
}
