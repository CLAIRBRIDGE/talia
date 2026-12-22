use super::compare::{Class, Outcome, canon, classify, literal};
use super::generate::Generator;
use super::types::{PRELUDE, TAIL, Ty};
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use talia::{backend, check, explore, parser, symbolic};

pub struct Case {
    pub name: String,
    pub ty: Ty,
    pub text: String,
    pub forms: Vec<&'static str>,
}

pub struct Row {
    pub case: Case,
    pub native: Outcome,
    pub native_value: Option<talia::trace::Value>,
    pub compile: Outcome,
    pub symbolic: Outcome,
}

#[derive(Default)]
pub struct Tally {
    pub rows: usize,
    pub dropped: Vec<(String, String)>,
    pub rejected: Vec<(String, bool)>,
    pub repeated_runtime: usize,
    pub repeated_unevaluated: usize,
    pub repeated_other: usize,
    pub compile: BTreeMap<Class, usize>,
    pub symbolic: BTreeMap<Class, usize>,
    pub faults: Vec<String>,
    pub refusals: BTreeMap<String, usize>,
}

pub fn model(cases: &[Case], invariants: &[String]) -> String {
    model_with(cases, invariants, "")
}

pub fn model_with(cases: &[Case], invariants: &[String], extra: &str) -> String {
    let mut text = PRELUDE.to_string();
    text.push_str(extra);
    for case in cases {
        text.push_str(&format!(
            "const {}: {} = {}\n\n",
            case.name,
            case.ty.syntax(),
            case.text
        ));
    }
    text.push_str(TAIL);
    for invariant in invariants {
        text.push_str(invariant);
        text.push('\n');
    }
    text
}

fn checks(source: &str) -> Result<check::Checked, String> {
    let declarations = parser::parse("consteval.tal", source).map_err(|e| e.to_string())?;
    check::check(declarations).map_err(|e| e.to_string())
}

pub const REPEATED: &str = "map literal repeats a key; first key at consteval.tal:";

pub fn generate(
    generator: &mut Generator,
    count: usize,
    batch: usize,
) -> (Vec<Vec<Case>>, Vec<(String, String)>, Vec<(String, bool)>) {
    let mut batches = Vec::new();
    let mut dropped = Vec::new();
    let mut rejected = Vec::new();
    let mut made = 0;
    while made < count {
        let size = batch.min(count - made);
        let mut cases = (0..size)
            .map(|index| {
                let (ty, expression, forms) = generator.constant();
                Case {
                    name: format!("c{}", made + index),
                    ty,
                    text: expression.text,
                    forms,
                }
            })
            .collect::<Vec<_>>();
        made += size;
        if checks(&model(&cases, &[])).is_err() {
            cases.retain(
                |case| match checks(&model(std::slice::from_ref(case), &[])) {
                    Ok(_) => true,
                    Err(error) => {
                        if error.contains(REPEATED) {
                            rejected.push((case.text.clone(), case.forms.contains(&"map.lit_dup")));
                        } else {
                            dropped.push((case.text.clone(), error));
                        }
                        false
                    }
                },
            );
        }
        batches.push(cases);
    }
    (batches, dropped, rejected)
}

fn guarded<T>(run: impl FnOnce() -> T) -> Result<T, String> {
    catch_unwind(AssertUnwindSafe(run)).map_err(|panic| {
        panic
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| panic.downcast_ref::<&str>().map(|text| text.to_string()))
            .unwrap_or_else(|| "panic".into())
    })
}

pub fn evaluate(cases: Vec<Case>) -> Result<Vec<Row>, String> {
    evaluate_with(cases, "")
}

pub fn evaluate_with(cases: Vec<Case>, extra: &str) -> Result<Vec<Row>, String> {
    let checked = checks(&model_with(&cases, &[], extra))?;
    let compilation = match guarded(|| backend::compile(&checked, "Model")) {
        Ok(compilation) => compilation.map_err(|e| e.to_string())?,
        Err(_) if cases.len() > 1 => {
            let mut rows = Vec::new();
            for case in cases {
                rows.extend(evaluate_with(vec![case], extra)?);
            }
            return Ok(rows);
        }
        Err(panic) => {
            let panic = Outcome::Panic(format!("backend::compile: {panic}"));
            return Ok(cases
                .into_iter()
                .map(|case| Row {
                    case,
                    native: panic.clone(),
                    native_value: None,
                    compile: panic.clone(),
                    symbolic: panic.clone(),
                })
                .collect());
        }
    };
    let scenario = compilation
        .artifacts
        .jobs
        .first()
        .map(|job| job.scenario.clone())
        .unwrap_or_default();
    let mut rows = Vec::new();
    for case in cases {
        let name = case.name.as_str();
        let native =
            guarded(|| explore::evaluate_constant(&compilation.source, &checked, &scenario, name));
        let (native, native_value) = match native {
            Ok(Ok(value)) => (Outcome::Value(canon(&value.value)), Some(value.value)),
            Ok(Err(error)) => (Outcome::Error(error.message), None),
            Err(panic) => (Outcome::Panic(panic), None),
        };
        let compile =
            match guarded(|| check::compile_time_constant(&checked, Some(&scenario), name)) {
                Ok(Ok(value)) => Outcome::Value(canon(&value)),
                Ok(Err(reason)) => Outcome::Refused(reason),
                Err(panic) => Outcome::Panic(panic),
            };
        let symbolic = match guarded(|| {
            symbolic::evaluate_constant(&compilation.source, &checked, &scenario, name)
        }) {
            Ok(Ok(value)) => Outcome::Value(canon(&value)),
            Ok(Err(message)) if refusal(&message) => Outcome::Refused(message),
            Ok(Err(message)) => Outcome::Error(message),
            Err(panic) => Outcome::Panic(panic),
        };
        rows.push(Row {
            case,
            native,
            native_value,
            compile,
            symbolic,
        });
    }
    Ok(rows)
}

fn refusal(message: &str) -> bool {
    message.contains("not supported") || message.contains("not a constant")
}

impl Tally {
    pub fn add(&mut self, rows: &[Row]) {
        for row in rows {
            self.rows += 1;
            if row.case.forms.contains(&"map.lit_dup") {
                self.faults.push(format!(
                    "a repeated constant key passed the checker: {}",
                    row.case.text
                ));
            }
            if row.case.forms.contains(&"map.lit_dup_computed") {
                match &row.native {
                    Outcome::Error(error) if error.contains(REPEATED) => self.repeated_runtime += 1,
                    Outcome::Value(_) => self.repeated_unevaluated += 1,
                    _ => self.repeated_other += 1,
                }
            }
            for (evaluator, outcome, counts) in [
                ("compile-time", &row.compile, &mut self.compile),
                ("z3-fold", &row.symbolic, &mut self.symbolic),
            ] {
                let class = classify(&row.native, outcome);
                *counts.entry(class).or_default() += 1;
                if class == Class::Refused {
                    for form in &row.case.forms {
                        *self
                            .refusals
                            .entry(format!("{evaluator} {form}"))
                            .or_default() += 1;
                    }
                }
                if class.fault() {
                    self.faults.push(format!(
                        "{class:?} [{evaluator}] {}: {} = {}\n  native: {}\n  {evaluator}: {}\n  forms: {:?}",
                        row.case.name,
                        row.case.ty.syntax(),
                        row.case.text,
                        row.native.short(),
                        outcome.short(),
                        row.case.forms,
                    ));
                }
            }
        }
    }
}

pub fn invariants(rows: &[&Row]) -> Vec<String> {
    rows.iter()
        .filter_map(|row| {
            let value = row.native_value.as_ref()?;
            Some(format!(
                "invariant v{} {{ {} == {} }}",
                &row.case.name[1..],
                row.case.name,
                literal(value, &row.case.ty)
            ))
        })
        .collect()
}
