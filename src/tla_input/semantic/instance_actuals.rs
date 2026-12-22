use super::{
    bind::BinderPass, calls::ArgumentPosition, graph::*, instance_syntax, labels::LabelState,
    language, source::ModuleId,
};
use crate::tla_input::{ast::Kind, raw::*};

impl BinderPass<'_> {
    pub(super) fn instance_actuals(
        &mut self,
        owner: ModuleId,
        site: ScopeId,
        expr: &RawExpr,
        span: &SourceSpan,
        target_scope: ScopeId,
    ) -> Vec<Actual> {
        let declarations: Vec<_> = self
            .out
            .context(target_scope)
            .entries
            .iter()
            .map(|(_, id)| *id)
            .filter(|id| {
                matches!(
                    self.out.symbol(*id).kind,
                    SymbolKind::Constant | SymbolKind::Variable
                )
            })
            .collect();
        let mut actuals = Vec::new();
        for declaration in &declarations {
            let d = self.out.symbol(*declaration).clone();
            if let Some(callee) = self
                .out
                .lookup(site, &d.name)
                .map(ResolvedCallee::Source)
                .or_else(|| language::lookup(&d.name).map(|(id, _)| ResolvedCallee::Language(id)))
            {
                let actual_arity = match callee {
                    ResolvedCallee::Source(s) => self.out.symbol(s).arity,
                    ResolvedCallee::Language(s) => language::arity(s),
                };
                let value = if d.arity > 0 {
                    ActualValue::Operator(callee)
                } else {
                    self.default_expression(owner, site, &d.name, callee, span)
                };
                actuals.push(Actual {
                    declaration: *declaration,
                    origin: ActualOrigin::Default,
                    value,
                    declared_arity: d.arity,
                    actual_arity: Some(if d.arity > 0 { actual_arity } else { 0 }),
                    arity: if d.arity > 0 && d.arity != actual_arity {
                        ActualArity::DeferredArity
                    } else {
                        ActualArity::ExactArity
                    },
                    scope: site,
                    span: span.clone(),
                    coverage: self.context_coverage(site),
                });
            }
        }
        let raw = &self.source.module(owner).raw;
        for (lhs, rhs) in instance_syntax::substitutions(raw, expr) {
            let declaration = declarations
                .iter()
                .find(|id| {
                    super::syntax::canonical(&self.out.symbol(**id).name)
                        == super::syntax::canonical(&lhs.text)
                })
                .copied();
            let Some(declaration) = declaration else {
                if !self.pending(target_scope).is_empty() {
                    self.gap(ScopeRule::S10, &lhs.span,
                        "Explicit target awaits retained instance exports; raw WITH syntax retained.");
                    continue;
                }
                self.error(ScopeRule::S10, format!(
                    "Identifier '{}' is not a legal target of a substitution. \nA legal target must be a declared CONSTANT or VARIABLE in the module being instantiated. \n(Also, check for warnings about multiple declarations of this same identifier.)",
                    lhs.text), &lhs.span);
                continue;
            };
            let actual = self.explicit_actual(owner, declaration, site, &rhs);
            if let Some(old) = actuals.iter_mut().find(|a| a.declaration == declaration) {
                if old.origin == ActualOrigin::Explicit {
                    self.error(
                        ScopeRule::S10,
                        format!(
                            "Multiple substitutions for symbol '{}' in substitution.",
                            lhs.text
                        ),
                        &rhs.span,
                    );
                } else {
                    *old = actual;
                }
            } else {
                actuals.push(actual);
            }
        }
        for declaration in declarations {
            if actuals.iter().any(|a| a.declaration == declaration) {
                continue;
            }
            let d = self.out.symbol(declaration).clone();
            let incomplete = !self.pending(site).is_empty();
            if !incomplete {
                self.error(ScopeRule::S10, format!(
                    "Substitution missing for symbol {} declared at {} \nand instantiated in module {}.",
                    d.name, self.binding_location(declaration), self.source.module(owner).name), span);
            }
            let coverage = self.gap(
                ScopeRule::S10,
                span,
                if incomplete {
                    "Actual awaits the site's retained instance exports."
                } else {
                    "Required actual is missing."
                },
            );
            actuals.push(Actual {
                declaration,
                origin: ActualOrigin::Default,
                value: ActualValue::Unresolved(coverage),
                declared_arity: d.arity,
                actual_arity: None,
                arity: ActualArity::ExactArity,
                scope: site,
                span: span.clone(),
                coverage,
            });
        }
        actuals.sort_by_key(|a| {
            self.out
                .context(target_scope)
                .entries
                .iter()
                .position(|(_, id)| *id == a.declaration)
        });
        actuals
    }
    fn explicit_actual(
        &mut self,
        owner: ModuleId,
        declaration: SymbolId,
        site: ScopeId,
        rhs: &RawExpr,
    ) -> Actual {
        let d = self.out.symbol(declaration).clone();
        let raw = &self.source.module(owner).raw;
        let parsed = instance_syntax::actual_expression(raw, rhs);
        let mut coverage;
        let mut invalid_shape = false;
        let mut actual_arity = None;
        let value = if let Some(expr) = parsed {
            let position = if d.arity == 0 {
                ArgumentPosition::Expression
            } else {
                ArgumentPosition::Operator(d.arity)
            };
            let mut labels = LabelState::new(rhs.labels.clone(), false, self.label_set());
            actual_arity = if d.arity == 0 {
                Some(0)
            } else {
                self.operator_arity(site, &expr)
            };
            if let Kind::Through(path, args) = &expr.kind
                && d.arity > 0
                && args.is_empty()
            {
                actual_arity = self
                    .out
                    .lookup(site, &crate::tla_input::inst_param::plain_path(path))
                    .map(|id| self.out.symbol(id).arity);
            }
            let shape = matches!(&expr.kind,
                Kind::Name(_, args) | Kind::Through(_, args) if args.is_empty())
                || matches!(expr.kind, Kind::OpArg(_) | Kind::Bool(_) | Kind::Lambda(..));
            invalid_shape = d.arity > 0 && !shape;
            let id = self.walk(owner, site, &expr, &mut labels, position);
            self.out.expressions[id.0].span = rhs.span.clone();
            coverage = self.out.expressions[id.0].coverage;
            if d.arity == 0 {
                ActualValue::Expression(id)
            } else if matches!(expr.kind, Kind::Lambda(..)) {
                ActualValue::Lambda(id)
            } else if let Some(OccurrenceBinding::Bound(callee)) =
                self.out.expressions[id.0].occurrence
            {
                if invalid_shape {
                    self.operator_expression_error(&d, &rhs.span);
                    coverage =
                        self.gap(ScopeRule::S10, &rhs.span, "Invalid operator actual shape.");
                    ActualValue::Unresolved(coverage)
                } else {
                    ActualValue::Operator(callee)
                }
            } else {
                if !matches!(
                    self.out.expressions[id.0].occurrence,
                    Some(
                        OccurrenceBinding::Missing
                            | OccurrenceBinding::PendingInstances(_)
                            | OccurrenceBinding::RetainedSelector { .. }
                    )
                ) {
                    self.operator_expression_error(&d, &rhs.span);
                }
                if coverage == Coverage::Exact {
                    coverage = self.gap(
                        ScopeRule::S10,
                        &rhs.span,
                        "Operator actual has no resolved identity.",
                    );
                }
                ActualValue::Unresolved(coverage)
            }
        } else {
            let id = self.unparsed(owner, site, rhs, "WITH actual syntax has no binding view.");
            coverage = self.out.expressions[id.0].coverage;
            ActualValue::Unresolved(coverage)
        };
        if d.arity > 0 && (invalid_shape || actual_arity.is_some_and(|a| a != d.arity)) {
            if !invalid_shape && matches!(parsed_shape(raw, rhs), Some("general")) {
                let supplied = actual_arity.unwrap();
                let supplied = if supplied == usize::MAX {
                    "-1".into()
                } else {
                    supplied.to_string()
                };
                self.error(
                    ScopeRule::S10,
                    format!(
                        "Expected arity {} but found operator of arity {supplied}.",
                        d.arity
                    ),
                    &rhs.span,
                );
            }
            self.error(
                ScopeRule::S10,
                format!(
                    "An operator must be substituted for symbol '{}', and it must have arity {}.",
                    d.name, d.arity
                ),
                &rhs.span,
            );
        }
        Actual {
            declaration,
            origin: ActualOrigin::Explicit,
            value,
            declared_arity: d.arity,
            actual_arity,
            arity: ActualArity::ExactArity,
            scope: site,
            span: rhs.span.clone(),
            coverage,
        }
    }
    fn operator_expression_error(&mut self, d: &SymbolRecord, span: &SourceSpan) {
        self.error(ScopeRule::S10, format!(
            "Arity {} operator (not an expression) is expected \nto substitute for CONSTANT '{}'.",
            d.arity, d.name), span);
    }
}

fn parsed_shape(raw: &RawSource, rhs: &RawExpr) -> Option<&'static str> {
    let token = raw.tokens[rhs.tokens.clone()]
        .iter()
        .find(|t| t.token.comment().is_none())?;
    match &token.token.tok {
        crate::tla_input::lexer::Tok::Word(name) if name != "LAMBDA" => Some("general"),
        _ => None,
    }
}
