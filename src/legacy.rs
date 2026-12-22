mod expressions;
mod statements;

use crate::ast::*;
use crate::check::{Checked, Ty, Type, call_name, validate_spec};
use std::collections::BTreeMap;

pub use crate::artifact::{Build, Job, quote, span_json};
use crate::artifact::{diagnostic_text, tla_plain_text};
use crate::plan::{self, scenario_override};
type Env = BTreeMap<String, String>;
struct Emitter<'a> {
    model: &'a Checked,
    names: BTreeMap<String, String>,
    indices: BTreeMap<String, usize>,
    serial: usize,
}

pub fn emit(model: &Checked, module: &str) -> Result<Build> {
    emit_inner(model, module).map_err(|mut error| {
        error.message = model.names.translate_text(&error.message);
        error
    })
}

fn emit_inner(model: &Checked, module: &str) -> Result<Build> {
    fn first_range(annotation: &TypeSyntax) -> Option<&TypeSyntax> {
        if annotation.range.is_some() {
            return Some(annotation);
        }
        annotation.args.iter().find_map(first_range)
    }
    fn parameter_range(parameters: &[Param]) -> Option<&TypeSyntax> {
        parameters
            .iter()
            .filter_map(|parameter| parameter.annotation.as_ref())
            .find_map(first_range)
    }
    fn declaration_range(declaration: &Decl) -> Option<&TypeSyntax> {
        match &declaration.kind {
            DeclKind::Record { fields, .. } => parameter_range(fields),
            DeclKind::Message(constructors) => constructors
                .iter()
                .find_map(|constructor| parameter_range(&constructor.fields)),
            DeclKind::State { annotation, .. } | DeclKind::Param(annotation) => {
                annotation.as_ref().and_then(first_range)
            }
            DeclKind::Fn(function) => parameter_range(&function.parameters)
                .or_else(|| function.result.as_ref().and_then(first_range)),
            DeclKind::Action(arguments, _)
            | DeclKind::Update(arguments, _)
            | DeclKind::Branch(arguments, _) => parameter_range(arguments),
            _ => None,
        }
    }
    if let Some(fragment) = model
        .declarations
        .iter()
        .find(|declaration| matches!(declaration.kind, DeclKind::Update(..)))
    {
        return Err(fragment
            .span
            .error("updates are unsupported in legacy backend"));
    }
    if let Some(range) = model.declarations.iter().find_map(declaration_range) {
        return Err(range
            .span
            .error("declared ranges are unsupported in legacy backend"));
    }
    if !module
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic())
        || !module
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(model.declarations[0]
            .span
            .error("invalid generated module name"));
    }
    let mut e = Emitter {
        model,
        names: BTreeMap::new(),
        indices: BTreeMap::new(),
        serial: 0,
    };
    for (i, d) in model.declarations.iter().enumerate() {
        let prefix = match d.kind {
            DeclKind::State { .. } | DeclKind::Param(_) => "v_",
            DeclKind::Action(..) => "action_",
            DeclKind::Update(..) => "update_",
            DeclKind::Branch(..) => "branch_",
            DeclKind::Spec { .. } => "spec_",
            _ => "def_",
        };
        let name = match d.kind {
            DeclKind::Init(_) => "Init".into(),
            DeclKind::Step(_) => "Next".into(),
            _ => format!("{prefix}{}", d.name),
        };
        e.names.insert(d.name.clone(), name);
        e.indices.insert(d.name.clone(), i);
    }
    let mut lines = vec![
        format!("---------------- MODULE {module} ----------------"),
        "EXTENDS Integers, FiniteSets, TLC".into(),
        String::new(),
    ];
    let params: Vec<_> = model
        .declarations
        .iter()
        .filter(|d| matches!(d.kind, DeclKind::Param(_)))
        .collect();
    let states: Vec<_> = model
        .declarations
        .iter()
        .filter(|d| matches!(d.kind, DeclKind::State { .. }))
        .collect();
    if !params.is_empty() {
        lines.push(format!(
            "CONSTANTS {}",
            params
                .iter()
                .map(|d| e.names[&d.name].clone())
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    lines.push(format!(
        "VARIABLES {}",
        states
            .iter()
            .map(|d| e.names[&d.name].clone())
            .collect::<Vec<_>>()
            .join(", ")
    ));
    lines.push(format!(
        "vars == <<{}>>",
        states
            .iter()
            .map(|d| e.names[&d.name].clone())
            .collect::<Vec<_>>()
            .join(", ")
    ));
    lines.push(String::new());
    let mut mappings = vec![];
    let mut validated_inferred_fairness = false;
    for i in &model.order {
        let d = &model.declarations[*i];
        let name = e.names[&d.name].clone();
        let definition = match &d.kind {
            DeclKind::Enum(cases) => format!(
                "{name} == {{{}}}",
                cases
                    .iter()
                    .map(|c| quote(&format!("{}.{}", d.name, c)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            DeclKind::Record { .. } | DeclKind::Message(_) => {
                return Err(d.span.error("records are unsupported in legacy backend"));
            }
            DeclKind::Const(value, _) | DeclKind::Derived(value) => {
                format!("{name} == {}", e.expr(value, &Env::new())?)
            }
            DeclKind::Fn(function) => {
                if let Some(parameter) = function.parameters.iter().find(|parameter| {
                    parameter
                        .annotation
                        .as_ref()
                        .is_some_and(|ty| ty.name == "fn")
                }) {
                    return Err(parameter
                        .span
                        .error("higher-order functions are unsupported in legacy backend"));
                }
                let (env, parameters) = e.locals(&function.parameters);
                format!(
                    "{} ==\n  {}",
                    e.signature(&name, &parameters),
                    e.block(&function.body, &env)?
                )
            }
            DeclKind::Action(args, body) | DeclKind::Branch(args, body) => {
                let (env, parameters) = e.locals(args);
                format!(
                    "{} ==\n  {}",
                    e.signature(&name, &parameters),
                    e.body(body, &env)?
                )
            }
            DeclKind::Step(body) => format!("Next ==\n  {}", e.body(body, &Env::new())?),
            DeclKind::Init(body) => {
                let updates = body
                    .iter()
                    .map(|statement| match &statement.kind {
                        StmtKind::Init(update) => Ok(update.clone()),
                        _ => Err(statement
                            .span
                            .error("choice in init is unsupported in legacy backend")),
                    })
                    .collect::<Result<Vec<_>>>()?;
                format!("Init ==\n  {}", e.updates(&updates, &Env::new(), true)?)
            }
            DeclKind::Assume(body) => {
                format!("{name} == {}\nASSUME {name}", e.block(body, &Env::new())?)
            }
            DeclKind::Property(kind, body) => {
                let value = e.block(body, &Env::new())?;
                if kind == "reach" {
                    format!("{name} ==\n  {value}\nnot_{name} == ~({name})")
                } else {
                    format!("{name} ==\n  {value}")
                }
            }
            DeclKind::Spec {
                alias,
                body,
                fairness,
                ..
            } => {
                let clauses = validate_spec(body.as_ref(), alias.as_deref(), fairness)?;
                if !validated_inferred_fairness
                    && clauses.iter().any(|clause| {
                        let ExprKind::Name(target) = &clause.target.unparenthesized().kind else {
                            return false;
                        };
                        e.indices.get(target).is_some_and(|&index| {
                            matches!(&model.declarations[index].kind,
                                DeclKind::Action(params, _) | DeclKind::Branch(params, _)
                                    if !params.is_empty())
                        })
                    })
                {
                    crate::backend::resolve::resolve(model)?;
                    validated_inferred_fairness = true;
                }
                format!("{name} == Init /\\ [][Next]_vars")
            }
            DeclKind::Param(_)
            | DeclKind::State { .. }
            | DeclKind::Update(..)
            | DeclKind::Scenario { .. } => continue,
        };
        lines.push(format!(
            "\\* {}:{}:{}",
            diagnostic_text(&d.span.file),
            d.span.line,
            d.span.column
        ));
        mappings.push((lines.len() + 1, d.name.clone(), d.span.clone()));
        lines.extend(definition.lines().map(String::from));
        lines.push(String::new());
    }
    for d in &model.declarations {
        if let DeclKind::Scenario { values, .. } = &d.kind {
            for (name, value) in values {
                if scenario_override(value) {
                    lines.push(format!(
                        "{} == {}",
                        e.input_name(&d.name, name),
                        e.expr(value, &Env::new())?
                    ));
                }
            }
        }
    }
    let mut checks = vec![];
    for state in &states {
        let name = e.names[&state.name].clone();
        if let DeclKind::State {
            domain: Some(domain),
            ..
        } = &state.kind
        {
            checks.push(format!(
                "DOMAIN {name} = ({})",
                e.expr(domain, &Env::new())?
            ));
        }
        checks.push(e.type_predicate(model.globals[&state.name], &name)?);
    }
    lines.push(format!("TaliaTypeOK == {}", conjoin(checks)));
    lines.push("=================================================".into());
    let jobs = plan::jobs(model)?;
    if jobs.is_empty() {
        return Err(model.declarations[0].span.error(
            "no configured spec runs; declare a spec and scenarios for its required parameters",
        ));
    }
    let declarations = model
        .declarations
        .iter()
        .map(|d| (d.name.clone(), e.names[&d.name].clone(), d.span.clone()))
        .collect();
    Ok(Build {
        module: module.into(),
        source: lines.join("\n") + "\n",
        modules: Vec::new(),
        mappings,
        jobs,
        declarations,
        names: model.names.clone(),
        runtime_checks: vec![],
        ranges: vec![],
        unforced: vec![],
        tlc_property_sites: Default::default(),
    })
}
fn conjoin(parts: Vec<String>) -> String {
    if parts.is_empty() {
        "TRUE".into()
    } else {
        parts
            .into_iter()
            .map(|x| format!("({x})"))
            .collect::<Vec<_>>()
            .join(" /\\ ")
    }
}
impl Emitter<'_> {
    fn input_name(&self, scenario: &str, parameter: &str) -> String {
        plan::input_name(self.model, scenario, parameter)
    }
    fn fresh(&mut self) -> String {
        self.serial += 1;
        format!("local_generated_{}", self.serial)
    }
    fn locals(&mut self, args: &[Param]) -> (Env, Vec<String>) {
        let mut env = Env::new();
        let parameters = args
            .iter()
            .map(|arg| {
                let name = self.fresh();
                if arg.name != "_" {
                    env.insert(arg.name.clone(), name.clone());
                }
                name
            })
            .collect();
        (env, parameters)
    }
    fn signature(&self, name: &str, parameters: &[String]) -> String {
        if parameters.is_empty() {
            name.into()
        } else {
            format!("{name}({})", parameters.join(", "))
        }
    }
    fn guard_error(&self, condition: &str, span: &Span, message: &str) -> String {
        format!(
            "Assert(({condition}), {})",
            quote(&tla_plain_text(&format!(
                "Talia {}:{}:{}: {message}",
                diagnostic_text(&span.file),
                span.line,
                span.column
            )))
        )
    }
}

#[cfg(test)]
mod fairness_tests;
#[cfg(test)]
mod share_tests;
