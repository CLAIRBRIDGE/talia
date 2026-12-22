mod types;
use types::{
    contains_parameterized, function_instance, function_substitutions, instantiate_type,
    parameterized_keys,
};
mod functions;
use functions::function_values;
mod type_syntax;
use type_syntax::{apply_field_types, concrete_annotation, type_syntax};
mod keys;
use keys::{constructor_prefix, substituted_type_key, syntax_key, type_key, written_type};
mod declarations;
use declarations::{rewrite_declaration, rewrite_optional_type, rewrite_parameters};
mod statements;
use statements::{rewrite_block, rewrite_statements};
mod expressions;
use expressions::{collection_element, rewrite_expr, rewrite_pattern};

use super::{Checked, Ty, Type, Types};

use crate::{ast::*, modules::NameTable};

use std::collections::{BTreeMap, BTreeSet};

type TypeNames = BTreeMap<String, String>;

mod constructor_names;
use constructor_names::ConstructorNames;

pub(super) fn run(
    declarations: Vec<Decl>,
    checked: &Checked,
    mut names: NameTable,
) -> Result<(Vec<Decl>, NameTable)> {
    let mut types = checked.types.clone();
    let generic = declarations
        .iter()
        .filter(|declaration| !declaration.type_parameters.is_empty())
        .map(|declaration| (declaration.name.clone(), declaration.clone()))
        .collect::<BTreeMap<_, _>>();
    let mut instances = BTreeMap::<String, (String, Vec<Ty>, String)>::new();
    for id in 0..checked.types.nodes.len() {
        let Type::Parameterized(owner, arguments) = checked.types.get(id) else {
            continue;
        };
        if !generic.contains_key(owner) || !types.complete(id) || types.contains_generic(id) {
            continue;
        }
        let key = type_key(id, &types);
        instances
            .entry(key)
            .or_insert_with(|| (owner.clone(), arguments.clone(), written_type(id, checked)));
    }
    let mut ordered = instances.iter().collect::<Vec<_>>();
    ordered.sort_by(|left, right| left.1.2.cmp(&right.1.2).then_with(|| left.0.cmp(right.0)));
    let mut counters = BTreeMap::<String, usize>::new();
    let mut type_names = TypeNames::new();
    for (key, (owner, _, display)) in ordered {
        let counter = counters.entry(owner.clone()).or_default();
        let generated = format!("{owner}__T{counter}");
        *counter += 1;
        names.insert_generated(generated.clone(), display.clone());
        type_names.insert(key.clone(), generated);
    }

    let mut constructor_names = ConstructorNames::new();
    let mut concrete = BTreeMap::<String, Vec<Decl>>::new();
    for (key, (owner, arguments, _)) in &instances {
        let generated = &type_names[key];
        let template = &generic[owner];
        let substitutions = template
            .type_parameters
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| (parameter.name.clone(), *argument))
            .collect::<BTreeMap<_, _>>();
        let mut declaration = template.clone();
        declaration.name = generated.clone();
        declaration.type_parameters.clear();
        declaration.synthetic_eval = true;
        match &mut declaration.kind {
            DeclKind::Record {
                constructor,
                fields,
            } => {
                let authored = constructor.clone();
                let generated_constructor =
                    format!("{}__{authored}", constructor_prefix(generated));
                names.insert_generated_alias(
                    generated_constructor.clone(),
                    checked.names.short(&authored).to_string(),
                );
                constructor_names.insert(
                    (key.clone(), authored.clone()),
                    generated_constructor.clone(),
                );
                *constructor = generated_constructor;
                apply_field_types(
                    fields,
                    &checked.records[owner].constructors[&authored],
                    &substitutions,
                    checked,
                    &type_names,
                );
            }
            DeclKind::Message(constructors) => {
                for constructor in constructors {
                    let authored = constructor.name.clone();
                    let generated_constructor =
                        format!("{}__{authored}", constructor_prefix(generated));
                    names.insert_generated_alias(
                        generated_constructor.clone(),
                        checked.names.short(&authored).to_string(),
                    );
                    constructor_names.insert(
                        (key.clone(), authored.clone()),
                        generated_constructor.clone(),
                    );
                    constructor.name = generated_constructor;
                    apply_field_types(
                        &mut constructor.fields,
                        &checked.records[owner].constructors[&authored],
                        &substitutions,
                        checked,
                        &type_names,
                    );
                }
            }
            DeclKind::Enum(_) => unreachable!("a used type parameter needs a field"),
            _ => unreachable!("type parameters belong to type declarations"),
        }
        concrete.entry(owner.clone()).or_default().push(declaration);
    }

    let mut specialized_functions = BTreeMap::<String, Vec<Decl>>::new();
    let mut specialization_types = BTreeMap::<String, BTreeSet<String>>::new();
    let function_templates = declarations
        .iter()
        .filter_map(|declaration| {
            let DeclKind::Fn(_) = &declaration.kind else {
                return None;
            };
            let scheme = checked.globals[&declaration.name];
            contains_parameterized(scheme, &types)
                .then(|| (declaration.name.clone(), declaration.clone()))
        })
        .collect::<BTreeMap<_, _>>();
    let mut function_instances = function_templates
        .keys()
        .map(|name| (name.clone(), BTreeMap::<String, Ty>::new()))
        .collect::<BTreeMap<_, _>>();
    let mut pending = BTreeSet::<(String, String)>::new();
    let mut function_value_aliases =
        BTreeMap::<(String, String), Vec<(String, String, String)>>::new();

    for declaration in &declarations {
        for (name, actual, _) in function_values(
            declaration,
            &BTreeMap::new(),
            &function_templates,
            checked,
            &mut types,
        ) {
            let key = type_key(actual, &types);
            if function_instances
                .get_mut(&name)
                .unwrap()
                .insert(key.clone(), actual)
                .is_none()
            {
                pending.insert((name, key));
            }
        }
    }
    for implicit in &checked.implicit_calls {
        let Some(matches) = function_instances.get_mut(&implicit.name) else {
            continue;
        };
        let actual = implicit.function_type;
        if types.complete(actual)
            && !types.contains_generic(actual)
            && function_instance(checked.globals[&implicit.name], actual, &types)
        {
            let key = type_key(actual, &types);
            if matches.insert(key.clone(), actual).is_none() {
                pending.insert((implicit.name.clone(), key));
            }
        }
    }

    while let Some((name, key)) = pending.pop_first() {
        let actual = function_instances[&name][&key];
        let scheme = checked.globals[&name];
        let substitutions = function_substitutions(scheme, actual, &types)
            .expect("worklist entries are concrete instances of their function scheme");
        for (target, target_actual, source_key) in function_values(
            &function_templates[&name],
            &substitutions,
            &function_templates,
            checked,
            &mut types,
        ) {
            let target_key = type_key(target_actual, &types);
            function_value_aliases
                .entry((name.clone(), key.clone()))
                .or_default()
                .push((source_key, target.clone(), target_key.clone()));
            if function_instances
                .get_mut(&target)
                .unwrap()
                .insert(target_key.clone(), target_actual)
                .is_none()
            {
                pending.insert((target, target_key));
            }
        }
    }

    let mut specialization_origins = BTreeMap::<String, (String, String)>::new();
    for declaration in &declarations {
        let DeclKind::Fn(function) = &declaration.kind else {
            continue;
        };
        let Some(matches) = function_instances.remove(&declaration.name) else {
            continue;
        };
        specialized_functions
            .entry(declaration.name.clone())
            .or_default();
        for (counter, (key, actual)) in matches.into_iter().enumerate() {
            let generated = format!("{}__T{counter}", declaration.name);
            let display = if declaration.name.starts_with("talia__option__") {
                checked.names.qualified(&declaration.name)
            } else {
                checked.names.short(&declaration.name)
            };
            names.insert_generated_alias(generated.clone(), display.to_string());
            constructor_names.insert((key.clone(), declaration.name.clone()), generated.clone());
            specialization_origins
                .insert(generated.clone(), (declaration.name.clone(), key.clone()));
            let mut specialized = declaration.clone();
            specialized.name = generated.clone();
            specialized.synthetic_eval = true;
            let Type::Function(arguments, result) = types.get(actual) else {
                unreachable!()
            };
            let DeclKind::Fn(specialized_function) = &mut specialized.kind else {
                unreachable!()
            };
            let substitutions =
                function_substitutions(checked.globals[&declaration.name], actual, &types)
                    .expect("each instance fits the scheme of its function");
            for (parameter, argument) in specialized_function.parameters.iter_mut().zip(arguments) {
                parameter.annotation = Some(match &parameter.annotation {
                    Some(annotation) => concrete_annotation(annotation, &substitutions, &types),
                    None => type_syntax(
                        *argument,
                        &BTreeMap::new(),
                        &types,
                        &type_names,
                        &parameter.span,
                    ),
                });
            }
            specialized_function.result = Some(match &specialized_function.result {
                Some(annotation) => concrete_annotation(annotation, &substitutions, &types),
                None => type_syntax(
                    *result,
                    &BTreeMap::new(),
                    &types,
                    &type_names,
                    &function.body.span,
                ),
            });
            specialized_functions
                .entry(declaration.name.clone())
                .or_default()
                .push(specialized);
            specialization_types.insert(generated, parameterized_keys(actual, &types));
        }
    }

    let mut output = Vec::new();
    for declaration in declarations {
        if generic.contains_key(&declaration.name) {
            output.extend(concrete.remove(&declaration.name).unwrap_or_default());
        } else if specialized_functions.contains_key(&declaration.name) {
            output.extend(
                specialized_functions
                    .remove(&declaration.name)
                    .unwrap_or_default(),
            );
        } else {
            output.push(declaration);
        }
    }
    for declaration in &mut output {
        let mut filtered: ConstructorNames;
        let generated_names = if let Some(preferred) = specialization_types.get(&declaration.name) {
            filtered = constructor_names.filtered(preferred);
            if let Some(origin) = specialization_origins.get(&declaration.name)
                && let Some(aliases) = function_value_aliases.get(origin)
            {
                for (source_key, target, target_key) in aliases {
                    let generated = constructor_names
                        .get(&(target_key.clone(), target.clone()))
                        .expect("a reachable function value has a specialization");
                    filtered.insert((source_key.clone(), target.clone()), generated.clone());
                }
            }
            &filtered
        } else {
            &constructor_names
        };
        rewrite_declaration(declaration, checked, &generic, &type_names, generated_names)?;
        if specialization_origins.contains_key(&declaration.name) {
            let instance = declaration.name.clone();
            crate::modules::source_spans::declarations(
                std::slice::from_mut(declaration),
                &mut |span| *span = span.generated(&instance),
            );
        }
    }
    Ok((output, names))
}
