use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn declare_prelude(&mut self, solver: &mut dyn Solver) -> Result<(), String> {
        if let Some(commands) = self.prelude.get() {
            for command in commands {
                solver.raw(command)?;
            }
            return Ok(());
        }
        let mut recording = prelude_record::Recording {
            solver,
            commands: Vec::new(),
        };
        self.declare_prelude_uncached(&mut recording)?;
        let _ = self.prelude.set(recording.commands);
        Ok(())
    }

    fn declare_prelude_uncached(&mut self, solver: &mut dyn Solver) -> Result<(), String> {
        solver.raw("(set-logic ALL)")?;
        for definition in &self.model.definitions {
            if let DefinitionKind::Enum(variants) = &definition.kind {
                let constructors = variants
                    .iter()
                    .map(|variant| enum_value(definition.symbol, variant))
                    .collect::<Vec<_>>()
                    .join(" ");
                solver.raw(&format!(
                    "(declare-datatypes () (({} {})))",
                    enum_sort(definition.symbol),
                    constructors
                ))?;
            }
        }
        let composites = datatype_types(self.model);
        let mut pending = BTreeMap::<String, (String, BTreeSet<String>)>::new();
        for (owner, record) in &self.model.records {
            if record.constructors.values().flatten().any(|(_, ty)| {
                ty.any(|part| {
                    matches!(part, ValueType::Set(element) if self.model.reaches_record(element, *owner))
                })
            }) {
                return Err(recursive_collection(self.model));
            }
            if self
                .model
                .value_constructor(*owner, &mut Vec::new())
                .is_none()
            {
                return Err(located(
                    &self.model.symbol(*owner).origin,
                    &format!(
                        "not supported on the symbolic engine (Z3) yet: the record {} has no finite value",
                        self.model.symbol(*owner).source_name
                    ),
                ));
            }
            let constructors = record
                .constructors
                .iter()
                .map(|(constructor, fields)| {
                    let selectors = fields
                        .iter()
                        .map(|(field, ty)| {
                            Ok(format!(
                                "({} {})",
                                record_selector(*owner, constructor, field),
                                self.cached_sort(ty)?
                            ))
                        })
                        .collect::<Result<Vec<_>, String>>()?
                        .join(" ");
                    Ok(if selectors.is_empty() {
                        record_constructor(*owner, constructor)
                    } else {
                        format!("({} {selectors})", record_constructor(*owner, constructor))
                    })
                })
                .collect::<Result<Vec<_>, String>>()?
                .join(" ");
            let dependencies = record
                .constructors
                .values()
                .flatten()
                .flat_map(|(_, ty)| datatype_dependencies(ty))
                .filter(|dependency| dependency != &record_sort(*owner))
                .collect();
            pending.insert(record_sort(*owner), (constructors, dependencies));
        }
        for composite in composites.values() {
            let (name, constructor, dependencies) = match composite {
                ValueType::Tuple(elements) => {
                    let fields = elements
                        .iter()
                        .enumerate()
                        .map(|(position, element)| {
                            Ok(format!(
                                "({} {})",
                                tuple_selector(composite, position),
                                self.cached_sort(element)?
                            ))
                        })
                        .collect::<Result<Vec<_>, String>>()?
                        .join(" ");
                    (
                        tuple_sort(composite),
                        format!("({} {fields})", tuple_constructor(composite)),
                        datatype_dependencies_for(elements),
                    )
                }
                ValueType::Map(key, value) => (
                    map_sort(key, value),
                    format!(
                        "({} ({} (Array {} {})) ({} (Array {} Bool)) ({} Int))",
                        map_constructor(key, value),
                        map_values_selector(key, value),
                        self.cached_sort(key)?,
                        self.cached_sort(value)?,
                        map_domain_selector(key, value),
                        self.cached_sort(key)?,
                        map_size_selector(key, value),
                    ),
                    datatype_dependencies_for(&[(**key).clone(), (**value).clone()]),
                ),
                ValueType::List(element) => (
                    list_sort(element),
                    format!(
                        "({} ({} (Array Int {})) ({} Int))",
                        list_constructor(element),
                        list_values_selector(element),
                        self.cached_sort(element)?,
                        list_length_selector(element),
                    ),
                    datatype_dependencies(element),
                ),
                _ => unreachable!(),
            };
            let dependencies = dependencies
                .into_iter()
                .filter(|dependency| dependency != &name)
                .collect();
            pending.insert(name, (constructor, dependencies));
        }
        let declared = self
            .model
            .definitions
            .iter()
            .filter(|&definition| matches!(definition.kind, DefinitionKind::Enum(_)))
            .map(|definition| enum_sort(definition.symbol))
            .collect::<BTreeSet<_>>();
        let mut waiting = BTreeMap::<String, usize>::new();
        let mut dependents = BTreeMap::<String, Vec<String>>::new();
        let mut ready_names = BTreeSet::new();
        for (name, (_, dependencies)) in &pending {
            let missing = dependencies
                .iter()
                .filter(|dependency| !declared.contains(*dependency));
            let mut count = 0;
            for dependency in missing {
                count += 1;
                dependents
                    .entry(dependency.clone())
                    .or_default()
                    .push(name.clone());
            }
            if count == 0 {
                ready_names.insert(name.clone());
            }
            waiting.insert(name.clone(), count);
        }
        while !pending.is_empty() {
            let ready = ready_names
                .pop_first()
                .ok_or_else(|| recursive_collection(self.model))?;
            let (constructor, _) = pending.remove(&ready).unwrap();
            solver.raw(&format!("(declare-datatypes () (({ready} {constructor})))"))?;
            for dependent in dependents.remove(&ready).unwrap_or_default() {
                let count = waiting.get_mut(&dependent).unwrap();
                *count -= 1;
                if *count == 0 {
                    ready_names.insert(dependent);
                }
            }
        }
        for parameter in &self.model.parameters {
            let symbol = self.model.symbol(*parameter);
            let ty = symbol.ty.as_ref().expect("parameter type");
            if !smt_value_type(ty) {
                return Err(located(
                    &symbol.origin,
                    "not supported on --engine symbolic yet: non-scalar parameter",
                ));
            }
            let value = self.scenario[parameter.0]
                .as_ref()
                .ok_or_else(|| located(&symbol.origin, "scenario parameter has no value"))?;
            solver.raw(&format!(
                "(define-fun {} () {} {})",
                parameter_name(*parameter),
                self.cached_sort(ty)?,
                constant_term(value, self.model)?
            ))?;
        }
        Ok(())
    }
}

fn recursive_collection(model: &core::Model) -> String {
    located(
        &model
            .symbols
            .first()
            .expect("checked model has symbols")
            .origin,
        "not supported on --engine symbolic yet: recursive collection datatype",
    )
}
