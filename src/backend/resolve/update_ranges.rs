use super::*;

impl Resolver<'_> {
    pub(super) fn update_argument(
        &mut self,
        update: SymbolId,
        parameter: SymbolId,
        argument: ExprId,
    ) -> ExprId {
        if !self.output.refinements.contains_key(&parameter) {
            return argument;
        }
        let function = self.range_function(update, parameter);
        let ty = self
            .output
            .symbol(parameter)
            .ty
            .clone()
            .expect("typed parameter");
        let effect = self.output.expression(argument).effect.clone();
        let origin = self.output.expression(argument).origin.clone();
        self.add_at(
            &origin,
            ExprKind::Call(function, vec![argument]),
            ty,
            effect,
        )
    }

    pub(super) fn update_call(
        &mut self,
        update: SymbolId,
        arguments: &[ExprId],
        body: ActionId,
        origin: &ast::Span,
    ) -> ActionId {
        let (parameters, written) = self.fragments[update.0]
            .clone()
            .expect("resolved update fragment");
        let (parameters, arguments): (Vec<_>, Vec<_>) = parameters
            .into_iter()
            .zip(arguments.iter().copied())
            .filter(|(parameter, _)| {
                !matches!(
                    self.output.symbol(*parameter).ty,
                    Some(ValueType::Function(..))
                )
            })
            .unzip();
        let needed = parameters
            .iter()
            .zip(&arguments)
            .any(|(parameter, argument)| {
                (self.output.refinements.get(parameter)).is_some_and(|range| !range.is_none())
                    || !self.output.total(*argument)
            });
        if !needed {
            return body;
        }
        let function = self.arguments_function(update, parameters, written);
        let effect = arguments
            .iter()
            .fold(Effect::at(Level::Constant), |effect, argument| {
                effect.join(&self.output.expression(*argument).effect)
            });
        let condition = self.add_at(
            origin,
            ExprKind::Call(function, arguments),
            ValueType::Bool,
            effect,
        );
        self.add_action(ActionKind::Guard { condition, body }, origin)
    }

    fn arguments_function(
        &mut self,
        update: SymbolId,
        parameters: Vec<SymbolId>,
        written: ActionId,
    ) -> SymbolId {
        let generated_name = format!("{}__arguments", self.output.symbol(update).generated_name);
        if let Some(found) = (self.output.update_arguments.keys())
            .find(|function| self.output.symbol(**function).generated_name == generated_name)
        {
            return *found;
        }
        let read = (parameters.iter().copied())
            .filter(|parameter| {
                crate::backend::lower::action_reads(&self.output, written, *parameter)
            })
            .collect();
        let update = self.output.symbol(update).clone();
        let id = SymbolId(self.output.symbols.len());
        self.output.symbols.push(Symbol {
            source_name: format!("{}__arguments", update.source_name),
            generated_name,
            kind: SymbolKind::Function,
            ty: None,
            signature: Some(Signature {
                parameters: parameters.clone(),
                result: ValueType::Bool,
                effect: Effect {
                    base: Level::Constant,
                    parameters: parameters.iter().copied().collect(),
                },
                type_parameters: Vec::new(),
            }),
            effect: Effect::at(Level::Constant),
            origin: update.origin.clone(),
        });
        let body = self.add_at(
            &update.origin,
            ExprKind::Literal(Literal::Bool(true)),
            ValueType::Bool,
            Effect::at(Level::Constant),
        );
        self.output.function_contracts.insert(
            id,
            FunctionContract {
                requires: None,
                decreases: None,
                recursive: false,
                declaration: update.origin.clone(),
            },
        );
        self.output.definitions.push(Definition {
            symbol: id,
            kind: DefinitionKind::Function { parameters, body },
        });
        self.output.update_arguments.insert(id, read);
        id
    }

    fn range_function(&mut self, update: SymbolId, parameter: SymbolId) -> SymbolId {
        if let Some(found) = self.output.definitions.iter().find_map(|definition| {
            (matches!(&definition.kind, DefinitionKind::Function { parameters, .. }
                if parameters.as_slice() == [parameter])
                && !self
                    .output
                    .update_arguments
                    .contains_key(&definition.symbol))
            .then_some(definition.symbol)
        }) {
            return found;
        }
        let declared = self.output.symbol(parameter).clone();
        let ty = declared.ty.clone().expect("typed parameter");
        let update = self.output.symbol(update).clone();
        let label = declared
            .source_name
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect::<String>();
        let id = SymbolId(self.output.symbols.len());
        self.output.symbols.push(Symbol {
            source_name: update.source_name.clone(),
            generated_name: format!("{}__range_{label}", update.generated_name),
            kind: SymbolKind::Function,
            ty: None,
            signature: Some(Signature {
                parameters: vec![parameter],
                result: ty,
                effect: Effect::parameter(parameter),
                type_parameters: Vec::new(),
            }),
            effect: Effect::at(Level::Constant),
            origin: declared.origin.clone(),
        });
        let body = self.name_expression(parameter, &declared.origin);
        self.output.function_contracts.insert(
            id,
            FunctionContract {
                requires: None,
                decreases: None,
                recursive: false,
                declaration: declared.origin.clone(),
            },
        );
        self.output.definitions.push(Definition {
            symbol: id,
            kind: DefinitionKind::Function {
                parameters: vec![parameter],
                body,
            },
        });
        id
    }
}
