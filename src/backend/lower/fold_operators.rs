use super::*;

type CallLambda = (SymbolId, Vec<SymbolId>, TlaId);

impl Lowering<'_> {
    pub(super) fn fold_symbol(&self, builtin: source::Builtin) -> SymbolId {
        self.optional_fold_symbol(builtin)
            .expect("fold builtin has its public library wrapper")
    }

    pub(super) fn optional_fold_symbol(&self, builtin: source::Builtin) -> Option<SymbolId> {
        self.fold_symbols.get(&builtin).copied()
    }

    pub(super) fn is_fold_definition_body(&self, id: CoreExprId, builtin: source::Builtin) -> bool {
        let Some(symbol) = self.optional_fold_symbol(builtin) else {
            return false;
        };
        self.fold_bodies.contains(&(symbol, id))
    }

    pub(super) fn call_node(&mut self, function: TlaId, arguments: Vec<TlaId>) -> TlaId {
        if let tla::Kind::Lambda { parameters, body } =
            self.module.expressions[function.0].kind.clone()
        {
            let substitutions = parameters.into_iter().zip(arguments).collect();
            return self.substitute_tla(
                body,
                &substitutions,
                &mut std::collections::HashMap::new(),
            );
        }
        self.node(tla::Kind::Call(function, arguments))
    }

    pub(super) fn annotate_local_operator(
        &mut self,
        name: SymbolId,
        parameters: &[SymbolId],
        result: ValueType,
    ) {
        self.module.symbols[name.0].signature = Some(source::Signature {
            parameters: parameters.to_vec(),
            result,
            effect: source::Effect::at(source::Level::Constant),
            type_parameters: vec![],
        });
    }

    pub(super) fn apalache_fold(
        &mut self,
        builtin: tla::Builtin,
        op: TlaId,
        base: TlaId,
        values: TlaId,
        accumulator_type: ValueType,
    ) -> TlaId {
        let function = self.node(tla::Kind::Builtin(builtin));
        if let tla::Kind::Lambda { parameters, body } = self.module.expressions[op.0].kind.clone() {
            let name = self.special(&format!("TaliaFoldOp_{}", self.module.symbols.len()), None);
            self.annotate_local_operator(name, &parameters, accumulator_type);
            let op = self.name(name);
            let value = self.call_node(function, vec![op, base, values]);
            self.node(tla::Kind::LetOperator {
                name,
                parameters,
                body,
                value,
            })
        } else {
            self.call_node(function, vec![op, base, values])
        }
    }

    pub(super) fn lambda_free_operator(
        &mut self,
        operator: TlaId,
        result_type: ValueType,
        build: impl FnOnce(&mut Self, TlaId) -> TlaId,
    ) -> TlaId {
        if let tla::Kind::Lambda { parameters, body } =
            self.module.expressions[operator.0].kind.clone()
        {
            let name = self.special(&format!("TaliaListOp_{}", self.module.symbols.len()), None);
            if self.apalache {
                self.annotate_local_operator(name, &parameters, result_type);
            }
            let operator = self.name(name);
            let value = build(self, operator);
            self.node(tla::Kind::LetOperator {
                name,
                parameters,
                body,
                value,
            })
        } else {
            build(self, operator)
        }
    }

    pub(super) fn name_nested_call_lambdas(
        &mut self,
        arguments: &[CoreExprId],
        values: &mut [TlaId],
    ) -> Vec<CallLambda> {
        if !self.apalache {
            return Vec::new();
        }
        let mut named = Vec::new();
        for (argument, value) in arguments.iter().zip(values) {
            let tla::Kind::Lambda { parameters, body } =
                self.module.expressions[value.0].kind.clone()
            else {
                continue;
            };
            if !self.contains_lambda(body) {
                continue;
            }
            let ValueType::Function(_, result) = &self.source.expression(*argument).ty else {
                continue;
            };
            let result = result.as_ref().clone();
            let name = self.special(
                &format!("TaliaLambdaOp_{}", self.module.symbols.len()),
                None,
            );
            self.annotate_local_operator(name, &parameters, result);
            named.push((name, parameters, body));
            *value = self.name(name);
        }
        named
    }

    pub(super) fn bind_call_lambdas(&mut self, named: Vec<CallLambda>, value: TlaId) -> TlaId {
        named
            .into_iter()
            .rev()
            .fold(value, |value, (name, parameters, body)| {
                self.node(tla::Kind::LetOperator {
                    name,
                    parameters,
                    body,
                    value,
                })
            })
    }

    fn contains_lambda(&self, value: TlaId) -> bool {
        let mut pending = vec![value];
        let mut seen = std::collections::BTreeSet::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id.0) {
                continue;
            }
            let mut kind = self.module.expressions[id.0].kind.clone();
            if matches!(kind, tla::Kind::Lambda { .. }) {
                return true;
            }
            super::sharing::children(&mut kind, |child| pending.push(*child));
        }
        false
    }

    pub(super) fn map_fold_operator(
        &mut self,
        map: TlaId,
        op: TlaId,
        key_type: ValueType,
        accumulator_type: ValueType,
    ) -> TlaId {
        let accumulator = self.fresh(accumulator_type);
        let key = self.fresh(key_type);
        let accumulator_value = self.name(accumulator);
        let key_value = self.name(key);
        let value = self.index(map, key_value);
        let body = self.call_node(op, vec![accumulator_value, value]);
        self.node(tla::Kind::Lambda {
            parameters: vec![accumulator, key],
            body,
        })
    }

    pub(super) fn sum_by_operator(&mut self, project: TlaId, value_type: ValueType) -> TlaId {
        let total = self.fresh(ValueType::Int);
        let value = self.fresh(value_type);
        let total_value = self.name(total);
        let value_value = self.name(value);
        let projected = self.call_node(project, vec![value_value]);
        let body = self.add(total_value, projected);
        self.node(tla::Kind::Lambda {
            parameters: vec![total, value],
            body,
        })
    }

    pub(super) fn list_map_operator(
        &mut self,
        project: TlaId,
        element_type: ValueType,
        result_type: ValueType,
    ) -> TlaId {
        let accumulator = self.fresh(result_type);
        let element = self.fresh(element_type);
        let accumulator_value = self.name(accumulator);
        let element_value = self.name(element);
        let projected = self.call_node(project, vec![element_value]);
        let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
        let body = self.call_node(append, vec![accumulator_value, projected]);
        self.node(tla::Kind::Lambda {
            parameters: vec![accumulator, element],
            body,
        })
    }
}
