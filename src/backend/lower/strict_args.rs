use super::*;

pub(super) fn pattern_reads_value(pattern: &source::Pattern) -> bool {
    matches!(
        pattern,
        source::Pattern::Bool(_)
            | source::Pattern::Enum { .. }
            | source::Pattern::Record { tagged: true, .. }
    )
}

fn reads(model: &source::Model, id: CoreExprId, parameter: SymbolId) -> bool {
    use source::{Binary as B, ExprKind as E};
    let any = |values: &[CoreExprId]| values.iter().any(|value| reads(model, *value, parameter));
    match &model.expression(id).kind {
        E::Name(symbol) => *symbol == parameter,
        E::Unary(_, value) | E::Field(value, _) | E::Position(value, _) => {
            reads(model, *value, parameter)
        }
        E::Binary(B::And | B::Or | B::Implies, left, _) => reads(model, *left, parameter),
        E::Binary(_, left, right) | E::Index(left, right) => any(&[*left, *right]),
        E::Builtin(_, values) | E::Tuple(values) => any(values),
        E::Record(fields) | E::Message { fields, .. } => fields
            .iter()
            .any(|(_, value)| reads(model, *value, parameter)),
        E::Quant { domain, .. } => reads(model, *domain, parameter),
        E::Case { value, arms } => {
            (arms
                .first()
                .is_some_and(|(pattern, _)| pattern_reads_value(pattern))
                && reads(model, *value, parameter))
                || (!arms.is_empty() && arms.iter().all(|(_, body)| reads(model, *body, parameter)))
        }
        _ => false,
    }
}

pub(in crate::backend) fn action_reads(
    model: &source::Model,
    id: source::ActionId,
    parameter: SymbolId,
) -> bool {
    use source::{ActionKind as A, Write as W};
    match &model.actions[id.0].kind {
        A::Guard { condition, body } if model.update_call(*condition).is_some() => {
            action_reads(model, *body, parameter)
        }
        A::Guard { condition, .. } | A::Assert { condition, .. } => {
            reads(model, *condition, parameter)
        }
        A::Choice(choices) => {
            !choices.is_empty()
                && choices
                    .iter()
                    .all(|choice| action_reads(model, *choice, parameter))
        }
        A::Bound { domain, .. } => reads(model, *domain, parameter),
        A::Updates(updates) => updates.writes.iter().any(|write| match write {
            W::Set { value, .. } => reads(model, *value, parameter),
            _ => false,
        }),
        A::Invoke(..) => false,
    }
}

impl Lowering<'_> {
    pub(super) fn strict_call(
        &mut self,
        parameters: &[SymbolId],
        arguments: &[CoreExprId],
        values: &[TlaId],
        call: TlaId,
        read: impl Fn(&source::Model, SymbolId) -> bool,
    ) -> TlaId {
        if self.apalache {
            return call;
        }
        let mut forced = Vec::new();
        let source = self.source;
        for ((parameter, argument), value) in parameters.iter().zip(arguments).zip(values) {
            let ty = source.symbol(*parameter).ty.as_ref();
            let ranged = self
                .source
                .refinements
                .get(parameter)
                .is_some_and(|refinement| !refinement.is_none());
            if matches!(ty, Some(ValueType::Function(..))) || read(self.source, *parameter) {
                continue;
            }
            let total = !ranged && self.source.total(*argument);
            let refinement = self
                .source
                .refinements
                .get(parameter)
                .cloned()
                .unwrap_or_default();
            if !self.strict_tla {
                if !total
                    && !ty.is_some_and(|ty| self.argument_cannot_fail(*argument, ty, &refinement))
                {
                    let origin = source.expression(*argument).origin.clone();
                    let kind = crate::artifact::Unforced::UnreadArgument;
                    self.module.ledger.unforced.push((kind, origin));
                }
                continue;
            }
            if total && self.proofs_on() {
                self.record("strict-args", tla::FactClass::Static, None);
                continue;
            }
            if let Some(ty) = ty
                && self.proved_argument(*argument, ty, &refinement)
            {
                self.module.text_moved = true;
                if !self.removed("range-force", tla::FactClass::State) {
                    continue;
                }
            }
            forced.push(self.force(ty, *value, *argument));
        }
        self.forced_call(forced, call)
    }

    pub(super) fn update_call(&mut self, condition: CoreExprId, body: CoreActionId) -> TlaId {
        let lowered = self.action(body);
        let source = self.source;
        let (read, arguments) = source.update_call(condition).expect("update call");
        let source::ExprKind::Call(function, _) = source.expression(condition).kind else {
            unreachable!("an update call is a call")
        };
        let parameters = (source.symbol(function).signature.as_ref())
            .map(|signature| signature.parameters.clone())
            .unwrap_or_default();
        let mut values = Vec::with_capacity(arguments.len());
        for (argument, parameter) in arguments.iter().zip(&parameters) {
            if !self.strict_tla || read.contains(parameter) {
                values.push(lowered);
                continue;
            }
            let value = self.expression(*argument);
            let ty = source.symbol(*parameter).ty.clone();
            let ty = ty.expect("typed parameter");
            let refinement = source.refinements.get(parameter).cloned();
            let label = source.symbol(*parameter).source_name.clone();
            let refinement = refinement.unwrap_or_default();
            values.push(self.checked_expression(*argument, &ty, &refinement, value, &label));
        }
        let truth = self.truth();
        let read = |_: &source::Model, parameter| read.contains(&parameter);
        let forced = self.strict_call(&parameters, arguments, &values, truth, read);
        if forced == truth {
            return lowered;
        }
        self.node(tla::Kind::And(vec![forced, lowered]))
    }

    pub(super) fn strict_operator(
        &mut self,
        function: SymbolId,
        values: &[TlaId],
        call: TlaId,
        place: CoreExprId,
    ) -> TlaId {
        if self.apalache {
            return call;
        }
        let parameters = (self.source.symbol(function).signature.as_ref())
            .map(|signature| signature.parameters.clone())
            .unwrap_or_default();
        let mut forced = Vec::new();
        for (parameter, value) in parameters.iter().zip(values) {
            let Some(ty) = self.source.symbol(*parameter).ty.clone() else {
                continue;
            };
            let refinement = self.source.refinements.get(parameter);
            let refinement = refinement.cloned().unwrap_or_default();
            if matches!(ty, ValueType::Function(..))
                || !self.has_ranges(&ty, &refinement, &mut Default::default())
                || Self::function_reads(self.source, function, *parameter)
            {
                continue;
            }
            if !self.strict_tla {
                let origin = self.source.expression(place).origin.clone();
                let kind = crate::artifact::Unforced::UnreadArgument;
                self.module.ledger.unforced.push((kind, origin));
                continue;
            }
            forced.push(self.force(Some(&ty), *value, place));
        }
        self.forced_call(forced, call)
    }

    fn force(&mut self, ty: Option<&ValueType>, value: TlaId, place: CoreExprId) -> TlaId {
        if self.fully_evaluated(ty) {
            let one = self.node(tla::Kind::Set(vec![value]));
            let none = self.node(tla::Kind::Set(vec![]));
            let force = self.not_equal(one, none);
            self.note_lowering("force-once", Some(place), force);
            force
        } else {
            self.equal(value, value)
        }
    }

    fn forced_call(&mut self, mut forced: Vec<TlaId>, call: TlaId) -> TlaId {
        let Some(first) = forced.pop() else {
            return call;
        };
        let condition = forced.into_iter().rev().fold(first, |rest, one| {
            self.node(tla::Kind::And(vec![one, rest]))
        });
        self.if_then_else(condition, call, call)
    }

    fn fully_evaluated(&self, ty: Option<&ValueType>) -> bool {
        fn walk(lowering: &Lowering<'_>, ty: &ValueType, seen: &mut Vec<SymbolId>) -> bool {
            match ty {
                ValueType::Int | ValueType::Bool | ValueType::String | ValueType::Enum(_) => true,
                ValueType::Tuple(values) => values.iter().all(|value| walk(lowering, value, seen)),
                ValueType::Record(owner) => {
                    if seen.contains(owner) {
                        return true;
                    }
                    seen.push(*owner);
                    lowering.source.records.get(owner).is_some_and(|record| {
                        record
                            .constructors
                            .values()
                            .flatten()
                            .chain(&record.fields)
                            .all(|(_, value)| walk(lowering, value, seen))
                    })
                }
                _ => false,
            }
        }
        ty.is_some_and(|ty| walk(self, ty, &mut vec![]))
    }

    pub(super) fn expression_reads(
        model: &source::Model,
        id: CoreExprId,
        parameter: SymbolId,
    ) -> bool {
        reads(model, id, parameter)
    }

    pub(super) fn function_reads(
        model: &source::Model,
        function: SymbolId,
        parameter: SymbolId,
    ) -> bool {
        model.definitions.iter().any(|definition| {
            definition.symbol == function
                && matches!(
                    &definition.kind,
                    source::DefinitionKind::Function { body, .. }
                        if reads(model, *body, parameter)
                )
        })
    }

    pub(super) fn action_definition_reads(
        model: &source::Model,
        action: SymbolId,
        parameter: SymbolId,
    ) -> bool {
        model.definitions.iter().any(|definition| {
            definition.symbol == action
                && matches!(
                    &definition.kind,
                    source::DefinitionKind::Action { body, .. }
                        if action_reads(model, *body, parameter)
                )
        })
    }
}
