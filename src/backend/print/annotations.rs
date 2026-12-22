use super::*;

#[derive(Default)]
struct TypeWalk {
    names: std::collections::BTreeMap<ValueType, String>,
    path: Vec<SymbolId>,
    recursive: Option<SymbolId>,
}

impl Printer<'_> {
    pub(super) fn refuse_recursive_annotation(&self) -> ast::Result<()> {
        match self.recursive.get() {
            Some((symbol, record)) if self.module.apalache => {
                Err(self.module.symbols[symbol.0].origin.error(format!(
                    "the type {} contains itself; a recursive type is not supported on the Apalache engine yet",
                    self.module.symbols[record.0].source_name
                )))
            }
            _ => Ok(()),
        }
    }

    fn type_name_with_variables(
        &self,
        symbol: SymbolId,
        ty: &ValueType,
        variables: &mut std::collections::BTreeMap<usize, String>,
    ) -> String {
        let mut walk = TypeWalk::default();
        let name = self.type_name_with_variables_memo(ty, variables, &mut walk);
        if let Some(record) = walk.recursive
            && self.recursive.get().is_none()
        {
            self.recursive.set(Some((symbol, record)));
        }
        name
    }

    fn type_name_with_variables_memo(
        &self,
        ty: &ValueType,
        variables: &mut std::collections::BTreeMap<usize, String>,
        memo: &mut TypeWalk,
    ) -> String {
        let key = ty.clone();
        if let Some(value) = memo.names.get(&key) {
            return value.clone();
        }
        if let ValueType::Record(owner) = ty
            && memo.path.contains(owner)
        {
            memo.recursive.get_or_insert(*owner);
            return self.module.symbols[owner.0].source_name.clone();
        }
        let result = match ty {
            ValueType::Variable(id) => {
                let next = variables.len();
                variables
                    .entry(*id)
                    .or_insert_with(|| {
                        if next < 26 {
                            ((b'a' + next as u8) as char).to_string()
                        } else {
                            format!("a{}", next - 26)
                        }
                    })
                    .clone()
            }
            ValueType::Int => "Int".into(),
            ValueType::Bool => "Bool".into(),
            ValueType::String | ValueType::Enum(_) => "Str".into(),
            ValueType::Set(element) => {
                format!(
                    "Set({})",
                    self.type_name_with_variables_memo(element, variables, memo)
                )
            }
            ValueType::Map(key, value) => {
                format!(
                    "{} -> {}",
                    self.type_name_with_variables_memo(key, variables, memo),
                    self.type_name_with_variables_memo(value, variables, memo)
                )
            }
            ValueType::Record(owner) => {
                memo.path.push(*owner);
                let constructors = &self.module.record_constructors[owner];
                let name = if constructors.len() > 1 {
                    constructors
                        .iter()
                        .map(|(constructor, fields)| {
                            if fields.is_empty() {
                                return format!("{constructor}(Bool)");
                            }
                            format!(
                                "{constructor}({{ {} }})",
                                fields
                                    .iter()
                                    .map(|(field, value)| {
                                        format!(
                                            "{field}: {}",
                                            self.type_name_with_variables_memo(
                                                value, variables, memo
                                            )
                                        )
                                    })
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            )
                        })
                        .collect::<Vec<_>>()
                        .join(" | ")
                } else {
                    format!(
                        "{{ {} }}",
                        self.module.records[owner]
                            .iter()
                            .map(|(field, value)| {
                                format!(
                                    "{field}: {}",
                                    self.type_name_with_variables_memo(value, variables, memo)
                                )
                            })
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                };
                memo.path.pop();
                name
            }
            ValueType::List(element) => {
                format!(
                    "Seq({})",
                    self.type_name_with_variables_memo(element, variables, memo)
                )
            }
            ValueType::Tuple(values) => format!(
                "<<{}>>",
                values
                    .iter()
                    .map(|value| self.type_name_with_variables_memo(value, variables, memo))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ValueType::Function(arguments, result) => format!(
                "({}) => {}",
                arguments
                    .iter()
                    .map(|argument| self.type_name_with_variables_memo(argument, variables, memo))
                    .collect::<Vec<_>>()
                    .join(", "),
                self.type_name_with_variables_memo(result, variables, memo)
            ),
        };
        memo.names.insert(key, result.clone());
        result
    }

    pub(super) fn type_annotation(&self, id: SymbolId) -> Option<String> {
        let symbol = &self.module.symbols[id.0];
        let mut variables = std::collections::BTreeMap::new();
        let ty = if let Some(signature) = &symbol.signature
            && !signature.parameters.is_empty()
        {
            let parameters = signature
                .parameters
                .iter()
                .map(|parameter| {
                    self.type_name_with_variables(
                        id,
                        self.module.symbols[parameter.0]
                            .ty
                            .as_ref()
                            .expect("resolved operator parameter type"),
                        &mut variables,
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "({parameters}) => {}",
                self.type_name_with_variables(id, &signature.result, &mut variables)
            )
        } else {
            self.type_name_with_variables(id, symbol.ty.as_ref()?, &mut variables)
        };
        Some(format!("\\* @type: {ty};"))
    }
}
