use super::*;
use crate::artifact::OperatorSite;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::RangeInclusive;

pub fn render(module: &Module, checked: &crate::check::Checked) -> ast::Result<Build> {
    let jobs =
        plan::jobs_with_tlc_symmetry(checked, !module.apalache, module.name_order.is_some())?;
    render_with_jobs(module, checked, jobs)
}

pub(crate) fn render_nested(
    module: &Module,
    checked: &crate::check::Checked,
) -> ast::Result<Build> {
    render_with_jobs(module, checked, Vec::new())
}

pub(super) fn render_with_jobs(
    module: &Module,
    checked: &crate::check::Checked,
    mut jobs: Vec<Job>,
) -> ast::Result<Build> {
    if !module.runtime_checks.is_empty() {
        for job in &mut jobs {
            let invariants = module
                .runtime_checks
                .iter()
                .filter(|check| {
                    (check.properties.is_empty()
                        || check.properties.iter().any(|property| {
                            property == &job.property || property == job.checked_property()
                        }))
                        && (check.specs.is_empty() || check.specs.contains(&job.spec))
                })
                .map(|check| check.invariant.as_str())
                .collect::<Vec<_>>()
                .join(" ");
            if invariants.is_empty() {
                continue;
            }
            let marker = "INVARIANTS TaliaTypeOK";
            if let Some(position) = job.config.find(marker) {
                let rest = &job.config[position + marker.len()..];
                let line_end = rest.find('\n').unwrap_or(rest.len());
                let authored = rest[..line_end].trim();
                let replacement = if authored.is_empty() {
                    format!("{marker} {invariants}")
                } else {
                    format!("{marker} {invariants}\nINVARIANTS {authored}")
                };
                job.config
                    .replace_range(position..position + marker.len() + line_end, &replacement);
            } else {
                job.config.push_str(&format!("INVARIANTS {invariants}\n"));
            }
        }
    }
    for job in &mut jobs {
        if let Some(read) = module
            .state_reads
            .iter()
            .find(|read| read.property == job.checked_operator)
        {
            job.config
                .push_str(&format!("INVARIANTS {}\n", read.operator));
        }
    }
    let p = Printer {
        module,
        recursive: Default::default(),
    };
    let finite_sets = module
        .expressions
        .iter()
        .any(|node| matches!(node.kind, Kind::Builtin(Builtin::Cardinality)));
    let sequences = module.uses_sequences;
    let mut modules = vec!["Integers"];
    if finite_sets {
        modules.push("FiniteSets");
    }
    if sequences {
        modules.push("Sequences");
    }
    if module.uses_variants {
        modules.push("Variants");
    }
    if module.uses_apalache {
        modules.push("Apalache");
    }
    if module
        .expressions
        .iter()
        .any(|node| matches!(node.kind, Kind::Builtin(Builtin::FoldFunctionOnSet)))
    {
        modules.push("Functions");
    }
    modules.push("TLC");
    let extends = format!("EXTENDS {}", modules.join(", "));
    let mut lines = vec![
        format!("---------------- MODULE {} ----------------", module.name),
        extends,
        String::new(),
    ];
    lines.extend(name_order::lines(module)?);
    if !module.constants.is_empty() {
        lines.push("CONSTANTS".into());
        for (index, constant) in module.constants.iter().enumerate() {
            lines.push(p.type_annotation(*constant).expect("constant type"));
            lines.push(format!(
                "{}{}",
                module.name(*constant),
                if index + 1 == module.constants.len() {
                    ""
                } else {
                    ","
                }
            ));
        }
    }
    lines.push("VARIABLES".into());
    for (index, variable) in module.variables.iter().enumerate() {
        lines.push(p.type_annotation(*variable).expect("variable type"));
        lines.push(format!(
            "{}{}",
            module.name(*variable),
            if index + 1 == module.variables.len() {
                ""
            } else {
                ","
            }
        ));
    }
    let mut recursive_declarations = module
        .definitions
        .iter()
        .map(|definition| &definition.name)
        .filter(|symbol| module.recursive.contains(symbol))
        .map(|symbol| {
            let arity = module.symbols[symbol.0]
                .signature
                .as_ref()
                .map_or(0, |signature| signature.parameters.len());
            let placeholders = std::iter::repeat_n("_", arity)
                .collect::<Vec<_>>()
                .join(", ");
            if arity == 0 {
                format!("RECURSIVE {}", module.name(*symbol))
            } else {
                format!("RECURSIVE {}({placeholders})", module.name(*symbol))
            }
        })
        .collect::<Vec<_>>();
    let mut mappings = vec![];
    let mut assumptions = vec![];
    let mut definitions = HashMap::new();
    let record_sites =
        module.name == "Model" && !module.apalache && jobs.iter().any(|job| job.kind == "temporal");
    for d in &module.definitions {
        crate::backend::text_stop::stop_point(checked)?;
        if module.recursive.contains(&d.name) && !recursive_declarations.is_empty() {
            lines.append(&mut recursive_declarations);
            lines.push(String::new());
        }
        let symbol = &module.symbols[d.name.0];
        if d.authored {
            lines.push(format!(
                "\\* {}:{}:{}",
                diagnostic_text(&symbol.origin.file),
                symbol.origin.line,
                symbol.origin.column
            ));
            mappings.push((
                lines.len() + 1,
                symbol.source_name.clone(),
                symbol.origin.clone(),
            ));
        }
        if let Some(annotation) = p.type_annotation(d.name) {
            lines.push(annotation);
        }
        let signature = if d.parameters.is_empty() {
            p.symbol(d.name)
        } else {
            p.symbol(d.name)
                .append("(")
                .append(intersperse_balanced(
                    d.parameters.iter().map(|id| {
                        if let Some(ValueType::Function(arguments, _)) = &module.symbols[id.0].ty {
                            p.symbol(*id)
                                .append("(")
                                .append(intersperse_balanced(
                                    arguments.iter().map(|_| text("_")),
                                    text(", "),
                                ))
                                .append(")")
                        } else {
                            p.symbol(*id)
                        }
                    }),
                    text(", "),
                ))
                .append(")")
        };
        let definition = p.render(
            signature
                .append(" ==")
                .append(RcDoc::line())
                .append(p.expr(d.value))
                .nest(2)
                .group(),
        );
        let first = lines.len() + 1;
        lines.extend(definition.lines().map(str::to_string));
        if record_sites {
            definitions.insert(d.name, (d.value, first..=lines.len()));
        }
        if d.assume {
            assumptions.push(d.name);
        }
        lines.push(String::new());
    }
    for assumption in assumptions {
        lines.push(format!("ASSUME {}", module.name(assumption)));
    }
    if module
        .definitions
        .iter()
        .any(|definition| definition.assume)
    {
        lines.push(String::new());
    }
    let mut additional_modules = Vec::new();
    let mut unforced = module.ledger.unforced.clone();
    if module
        .expressions
        .iter()
        .any(|node| matches!(node.kind, Kind::Builtin(Builtin::FoldFunctionOnSet)))
    {
        additional_modules.push((
            "Functions".into(),
            include_str!("../../../libraries/tla/TaliaFunctions.tla").replacen(
                "MODULE TaliaFunctions",
                "MODULE Functions",
                1,
            ),
        ));
    }
    if !module.apalache {
        let symmetric_values = super::lower::symmetry_value_names(checked);
        let mut nested_modules = std::collections::HashMap::<String, String>::new();
        let mut declarations = std::collections::HashMap::new();
        for declaration in &checked.declarations {
            declarations
                .entry(declaration.name.as_str())
                .or_insert(declaration);
        }
        let global_name = |name: &str| {
            declarations
                .get(name)
                .copied()
                .map(plan::global_name)
                .expect("mapped refinement declaration")
        };
        for job in jobs.iter().filter(|job| job.kind == "refinement") {
            let refinement = job.refinement.as_ref().expect("refinement safety metadata");
            let safe_instance = refinement.instance.replace('.', "__");
            let module_name = format!("TaliaRefinementModule_{safe_instance}");
            let mapped = checked
                .names
                .mapped_instances()
                .find(|(name, _)| *name == refinement.instance)
                .map(|(_, mapped)| mapped)
                .expect("mapped instance metadata");
            let first = !nested_modules.contains_key(&refinement.instance);
            let nested = if let Some(nested) = nested_modules.get(&refinement.instance) {
                nested.clone()
            } else {
                let build = super::compile_nested(
                    super::nested_asserts::without_asserts(mapped.tla_declarations.materialize()?),
                    mapped.tla_names.clone(),
                    &module_name,
                    &symmetric_values,
                    module.ledger.mode,
                    module.ledger.strict_tla,
                    name_order::written(module)?,
                )?;
                unforced.extend(build.unforced);
                for (name, source) in build.modules {
                    if !additional_modules
                        .iter()
                        .any(|(existing, _)| existing == &name)
                    {
                        additional_modules.push((name, source));
                    }
                }
                let mut nested = build.source;
                let delimiter = "=================================================";
                let at = nested
                    .rfind(delimiter)
                    .expect("rendered nested module delimiter");
                nested.insert_str(at, "TaliaSafety == Init /\\ [][Next]_vars\n\n");
                nested_modules.insert(refinement.instance.clone(), nested.clone());
                nested
            };
            if first {
                additional_modules.push((module_name.clone(), nested));
            }

            let index = refinement
                .index_domain
                .as_ref()
                .map(|_| "talia_refinement_index");
            let signature = index.map_or_else(
                || safe_instance.clone(),
                |index| format!("{safe_instance}({index})"),
            );
            let mut substitutions = mapped
                .states
                .iter()
                .map(|(_, state, generated)| {
                    let value = global_name(generated);
                    format!(
                        "v_{state} <- {}",
                        index.map_or(value.clone(), |index| format!("{value}[{index}]"))
                    )
                })
                .collect::<Vec<_>>();
            substitutions.extend(mapped.parameters.iter().map(|(_, parameter, generated)| {
                let value = global_name(generated);
                format!(
                    "v_{parameter} <- {}",
                    index.map_or(value.clone(), |index| format!("{value}[{index}]"))
                )
            }));
            if first {
                lines.push(format!("{signature} == INSTANCE {module_name} WITH"));
                for (position, substitution) in substitutions.iter().enumerate() {
                    lines.push(format!(
                        "  {substitution}{}",
                        if position + 1 == substitutions.len() {
                            ""
                        } else {
                            ","
                        }
                    ));
                }
                lines.push(String::new());
            }
            let domain = refinement
                .index_domain
                .as_ref()
                .map(|domain| global_name(domain));
            lines.push(if let Some(domain) = &domain {
                format!(
                    "TaliaRefinementSafety_{} == (\\A talia_refinement_index \\in {domain} : {}(talia_refinement_index)!Init) /\\ [][\\A talia_refinement_index \\in {domain} : [{}(talia_refinement_index)!Next]_({}(talia_refinement_index)!vars)]_vars",
                    job.name, safe_instance, safe_instance, safe_instance
                )
            } else {
                format!(
                    "TaliaRefinementSafety_{} == {}!TaliaSafety",
                    job.name, safe_instance
                )
            });
            lines.push(String::new());
            if let Some(fairness) = jobs.iter().find(|candidate| {
                candidate.kind == "refinement_fairness"
                    && candidate.spec == job.spec
                    && candidate.scenario == job.scenario
                    && candidate
                        .refinement
                        .as_ref()
                        .is_some_and(|candidate| candidate.instance == refinement.instance)
            }) {
                lines.push(if let Some(domain) = &domain {
                    format!(
                        "{} == \\A talia_refinement_index \\in {domain} : {}(talia_refinement_index)!TaliaFairness_{}",
                        fairness.checked_operator, safe_instance, refinement.tlc_spec
                    )
                } else {
                    format!(
                        "{} == {}!TaliaFairness_{}",
                        fairness.checked_operator, safe_instance, refinement.tlc_spec
                    )
                });
                lines.push(String::new());
            }
        }
    }
    let mut symmetry_definitions = std::collections::BTreeMap::new();
    for job in &jobs {
        let Some(symmetry) = &job.symmetry else {
            continue;
        };
        let Some(operator) = &symmetry.operator else {
            continue;
        };
        symmetry_definitions
            .entry(operator.clone())
            .or_insert_with(|| {
                symmetry
                    .sets
                    .iter()
                    .filter(|set| set.constructors.len() >= 2)
                    .map(|set| {
                        format!(
                            "Permutations({})",
                            plan::global_name(
                                checked
                                    .declarations
                                    .iter()
                                    .find(|declaration| declaration.name == set.name)
                                    .expect("checked symmetric set")
                            )
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(" \\cup ")
            });
    }
    for (operator, value) in symmetry_definitions {
        lines.push(format!("{operator} == {value}"));
        lines.push(String::new());
    }
    lines.push("=================================================".into());
    let tlc_property_sites = if record_sites {
        property_sites(module, &jobs, &definitions)
    } else {
        BTreeMap::new()
    };
    p.refuse_recursive_annotation()?;
    Ok(Build {
        module: module.name.clone(),
        source: lines.join("\n") + "\n",
        modules: additional_modules,
        mappings,
        jobs,
        declarations: checked
            .declarations
            .iter()
            .map(|d| (d.name.clone(), plan::global_name(d), d.span.clone()))
            .collect(),
        names: checked.names.clone(),
        runtime_checks: module.runtime_checks.clone(),
        ranges: p.ranges(),
        unforced,
        tlc_property_sites,
    })
}

fn property_sites(
    module: &Module,
    jobs: &[Job],
    definitions: &HashMap<SymbolId, (Id, RangeInclusive<usize>)>,
) -> BTreeMap<String, Vec<OperatorSite>> {
    let symbols: HashMap<_, _> = definitions
        .keys()
        .map(|&id| (module.name(id), id))
        .collect();
    let mut properties = BTreeMap::new();
    for job in jobs.iter().filter(|job| job.kind == "temporal") {
        let Some(&root) = symbols.get(job.checked_operator.as_str()) else {
            continue;
        };
        properties
            .entry(job.checked_operator.clone())
            .or_insert_with(|| {
                let mut sites = vec![];
                let mut pending = vec![root];
                let mut seen = HashSet::new();
                let mut visited = HashSet::new();
                while let Some(symbol) = pending.pop() {
                    if !seen.insert(symbol) {
                        continue;
                    }
                    let Some((value, lines)) = definitions.get(&symbol) else {
                        continue;
                    };
                    sites.push(OperatorSite {
                        name: module.name(symbol).into(),
                        lines: lines.clone(),
                    });
                    let mut expressions = vec![*value];
                    while let Some(id) = expressions.pop() {
                        if !visited.insert(id.0) {
                            continue;
                        }
                        let kind = &module.expressions[id.0].kind;
                        if let Kind::Name(name) = kind {
                            pending.push(*name);
                        }
                        lower::children_of(&mut kind.clone(), |child| expressions.push(*child));
                    }
                }
                sites
            });
    }
    properties
}
