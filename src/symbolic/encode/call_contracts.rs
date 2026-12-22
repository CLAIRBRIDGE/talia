use self::core::StructuralKind;
use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn recursive_caller(
        &mut self,
        call: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Option<Term>, String> {
        let Some(recursive) = self.model.recursive_calls.get(&call).cloned() else {
            return Ok(None);
        };
        if let Some(measure) = self.measure(recursive.function) {
            return self
                .expr_scoped(measure, depth, environment, active)
                .map(Some);
        }
        Ok(match (recursive.kind, recursive.parameter) {
            (Some(StructuralKind::Natural), Some(parameter)) => environment[parameter.0].clone(),
            _ => None,
        })
    }

    pub(super) fn recursive_call_checks(
        &mut self,
        symbol: SymbolId,
        call: ExprId,
        caller: Option<Term>,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(), String> {
        let Some(recursive) = self.model.recursive_calls.get(&call).cloned() else {
            return Ok(());
        };
        let Some(contract) = self.model.function_contracts.get(&symbol).cloned() else {
            return Ok(());
        };
        let name = &self.model.symbol(symbol).source_name;
        let mut sites = Vec::new();
        if let Some(requires) = contract.requires {
            let holds = self.expr_scoped(requires, depth, environment, active)?;
            sites.push((
                format!("(not {})", holds.text),
                format!("recursive call to '{name}' violates requires"),
            ));
        }
        if let Some(measure) = contract.decreases {
            let callee = self.expr_scoped(measure, depth, environment, active)?.text;
            let Some(caller) = caller else {
                return self.unsupported(call, "the measure of the caller is not known");
            };
            sites.push((
                format!("(< {callee} 0)"),
                format!("recursive call to '{name}' has a negative decreases measure"),
            ));
            sites.push((
                format!("(and (>= {callee} 0) (>= {callee} {}))", caller.text),
                format!("recursive call to '{name}' does not decrease"),
            ));
        } else if let (Some(StructuralKind::Natural), Some(parameter)) =
            (recursive.kind, recursive.parameter)
        {
            let (Some(caller), Some(callee)) = (caller, environment[parameter.0].clone()) else {
                return self.unsupported(call, "the shrinking argument is not known");
            };
            let parameter = &self.model.symbol(parameter).source_name;
            sites.push((
                format!(
                    "(not (and (>= {} 0) (< {} {})))",
                    callee.text, callee.text, caller.text
                ),
                format!(
                    "recursive call to '{name}' does not structurally shrink parameter '{parameter}'"
                ),
            ));
        }
        let span = &self.model.expression(call).origin;
        for (condition, message) in sites {
            self.errors.push(ErrorSite {
                condition: and(&[active.into(), condition]),
                span: span.clone(),
                message,
            });
        }
        Ok(())
    }

    pub(super) fn constant_caller(
        &self,
        call: ExprId,
        locals: &mut HashMap<SymbolId, Constant>,
    ) -> Result<Option<i128>, String> {
        let Some(recursive) = self.model.recursive_calls.get(&call) else {
            return Ok(None);
        };
        if let Some(measure) = self.measure(recursive.function) {
            return self.constant_integer(measure, locals).map(Some);
        }
        match (recursive.kind, recursive.parameter) {
            (Some(StructuralKind::Natural), Some(parameter)) => {
                let value = locals.get(&parameter).cloned();
                self.integer_value(call, value).map(Some)
            }
            _ => Ok(None),
        }
    }

    pub(super) fn constant_call_checks(
        &self,
        symbol: SymbolId,
        call: ExprId,
        caller: Option<i128>,
        locals: &mut HashMap<SymbolId, Constant>,
    ) -> Result<(), String> {
        let Some(contract) = self.model.function_contracts.get(&symbol) else {
            return Ok(());
        };
        let name = &self.model.symbol(symbol).source_name;
        let origin = &self.model.expression(call).origin;
        let recursive = self.model.recursive_calls.get(&call);
        let call_kind = if recursive.is_some() {
            "recursive call"
        } else {
            "call"
        };
        if let Some(requires) = contract.requires
            && self.constant(requires, locals)? == Constant::Bool(false)
        {
            return Err(located(
                origin,
                &format!(
                    "{call_kind} to '{}' violates requires",
                    self.model.names.written(name)
                ),
            ));
        }
        let (Some(recursive), Some(caller)) = (recursive, caller) else {
            return Ok(());
        };
        let failure = if let Some(measure) = contract.decreases {
            let callee = self.constant_integer(measure, locals)?;
            if callee < 0 {
                Some("has a negative decreases measure".to_owned())
            } else {
                (callee >= caller).then(|| "does not decrease".to_owned())
            }
        } else if let Some(parameter) = recursive.parameter {
            let callee = self.integer_value(call, locals.get(&parameter).cloned())?;
            let parameter = &self.model.symbol(parameter).source_name;
            (callee < 0 || callee >= caller)
                .then(|| format!("does not structurally shrink parameter '{parameter}'"))
        } else {
            None
        };
        match failure {
            Some(failure) => Err(located(
                origin,
                &format!("recursive call to '{name}' {failure}"),
            )),
            None => Ok(()),
        }
    }

    fn measure(&self, function: SymbolId) -> Option<ExprId> {
        self.model
            .function_contracts
            .get(&function)
            .and_then(|contract| contract.decreases)
    }

    fn constant_integer(
        &self,
        id: ExprId,
        locals: &mut HashMap<SymbolId, Constant>,
    ) -> Result<i128, String> {
        let value = self.constant(id, locals)?;
        self.integer_value(id, Some(value))
    }

    fn integer_value(&self, id: ExprId, value: Option<Constant>) -> Result<i128, String> {
        match value {
            Some(Constant::Int(value)) => value.parse::<i128>().ok(),
            _ => None,
        }
        .ok_or_else(|| {
            located(
                &self.model.expression(id).origin,
                "not supported on --engine symbolic yet: non-constant finite domain",
            )
        })
    }
}
