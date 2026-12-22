use super::*;
use std::sync::Arc;

impl Resolver<'_> {
    pub(super) fn value_type(&self, id: usize, span: &ast::Span) -> ast::Result<ValueType> {
        let id = self.checked.types.root(id);
        if let Some(value) = self.value_types.borrow().get(&id) {
            return Ok(value.clone());
        }
        let value = match self.checked.types.get(id) {
            Type::Var => ValueType::Variable(self.checked.types.root(id)),
            Type::Generic(_) => ValueType::Variable(self.checked.types.root(id)),
            Type::Int => ValueType::Int,
            Type::Bool => ValueType::Bool,
            Type::String => ValueType::String,
            Type::Enum(name) => ValueType::Enum(self.globals[name]),
            Type::Record(name) => ValueType::Record(self.globals[name]),
            Type::Parameterized(name, _) => {
                return Err(span.error(format!(
                    "internal error: parameterized type {name} was not monomorphized"
                )));
            }
            Type::Set(v) => ValueType::Set(Arc::new(self.value_type(*v, span)?)),
            Type::List(v) => ValueType::List(Arc::new(self.value_type(*v, span)?)),
            Type::Map(k, v) => ValueType::Map(
                Arc::new(self.value_type(*k, span)?),
                Arc::new(self.value_type(*v, span)?),
            ),
            Type::Tuple(values) => ValueType::tuple(
                values
                    .iter()
                    .map(|value| self.value_type(*value, span))
                    .collect::<ast::Result<_>>()?,
            ),
            Type::Function(arguments, result) => ValueType::function(
                arguments
                    .iter()
                    .map(|argument| self.value_type(*argument, span))
                    .collect::<ast::Result<_>>()?,
                Arc::new(self.value_type(*result, span)?),
            ),
            Type::Link(_) => {
                return Err(span.error("unresolved value types are unsupported in this backend"));
            }
        };
        self.value_types.borrow_mut().insert(id, value.clone());
        Ok(value)
    }

    pub(super) fn local(
        &mut self,
        name: &str,
        ty: ValueType,
        formal: bool,
        span: &ast::Span,
    ) -> SymbolId {
        let id = SymbolId(self.output.symbols.len());
        self.output.symbols.push(Symbol {
            source_name: self.checked.binding_name(name).into(),
            generated_name: format!("local_generated_{}", id.0),
            kind: SymbolKind::Local,
            ty: Some(ty),
            signature: None,
            effect: if formal {
                Effect::parameter(id)
            } else {
                Effect::at(Level::Constant)
            },
            origin: span.clone(),
        });
        id
    }

    pub(super) fn parameters(
        &mut self,
        d: &ast::Decl,
        args: &[ast::Param],
    ) -> ast::Result<(Vec<SymbolId>, Scope, ValueType)> {
        let Type::Function(types, result) = self
            .checked
            .types
            .get(self.checked.globals[&d.name])
            .clone()
        else {
            return Err(d.span.error("expected checked function signature"));
        };
        let result = self.value_type(result, &d.span)?;
        let mut ids = vec![];
        let mut scope = Scope::new();
        for (arg, ty) in args.iter().zip(types) {
            let ty = self.value_type(ty, &arg.span)?;
            let id = self.local(&arg.name, ty, true, &arg.span);
            let refinement = self.refinement(arg.annotation.as_ref())?;
            if !refinement.is_none() {
                self.output.refinements.insert(id, refinement);
            }
            scope.insert(arg.name.clone(), id);
            ids.push(id);
        }
        Ok((ids, scope, result))
    }

    pub(super) fn declaration(&mut self, id: SymbolId) -> ast::Result<()> {
        if self.marks[id.0] == 2 {
            if !self.guard_template_requests.contains(&id)
                && let Some(definition) = self.deferred_guards.remove(&id)
            {
                self.output.definitions.push(definition);
            }
            return Ok(());
        }
        let d = self.checked.declarations[id.0].clone();
        if self.marks[id.0] == 1 && self.output.symbol(id).signature.is_none() {
            return Err(d.span.error("recursive definitions are unsupported"));
        } else if self.marks[id.0] == 1 {
            return Ok(());
        }
        self.marks[id.0] = 1;
        let previous_declaration = self.current_declaration.replace(id);
        let empty = Scope::new();
        let kind = match &d.kind {
            ast::DeclKind::Const(e, annotation) => {
                let value = self.expr(e, &empty)?;
                let refinement = self.refinement(annotation.as_ref())?;
                if !refinement.is_none() {
                    self.output.refinements.insert(id, refinement);
                }
                Some(DefinitionKind::Value(value))
            }
            ast::DeclKind::Derived(e) => Some(DefinitionKind::Value(self.expr(e, &empty)?)),
            ast::DeclKind::Assume(b) => Some(DefinitionKind::Assume(self.block(b, &empty)?)),
            ast::DeclKind::Property(kind, b) => {
                let body = self.block(b, &empty)?;
                Some(if kind == "reach" {
                    DefinitionKind::Reach(body)
                } else {
                    DefinitionKind::Value(body)
                })
            }
            ast::DeclKind::Fn(function) => {
                let (parameters, scope, result) = self.parameters(&d, &function.parameters)?;
                let mut type_parameters = Vec::new();
                for parameter in &parameters {
                    collect_type_variables(
                        self.output.symbol(*parameter).ty.as_ref().unwrap(),
                        &mut type_parameters,
                    );
                }
                collect_type_variables(&result, &mut type_parameters);
                self.output.symbols[id.0].signature = Some(Signature {
                    parameters: parameters.clone(),
                    result: result.clone(),
                    effect: parameters
                        .iter()
                        .fold(Effect::at(Level::Constant), |effect, id| {
                            effect.join(&Effect::parameter(*id))
                        }),
                    type_parameters,
                });
                let requires = function
                    .requires
                    .as_ref()
                    .map(|expression| self.expr(expression, &scope))
                    .transpose()?;
                let decreases = function
                    .decreases
                    .as_ref()
                    .map(|expression| self.expr(expression, &scope))
                    .transpose()?;
                self.output.function_contracts.insert(
                    id,
                    FunctionContract {
                        requires,
                        decreases,
                        recursive: false,
                        declaration: d.span.clone(),
                    },
                );
                let body = self.block(&function.body, &scope)?;
                let refinement = self.refinement(function.result.as_ref())?;
                if function.result.is_some() {
                    self.output.result_refinements.insert(id, refinement);
                }
                let effect = self.output.expression(body).effect.clone();
                self.output.symbols[id.0].signature.as_mut().unwrap().effect = effect;
                self.output
                    .function_contracts
                    .get_mut(&id)
                    .unwrap()
                    .recursive = self
                    .output
                    .recursive_calls
                    .values()
                    .any(|call| call.function == id);
                Some(DefinitionKind::Function { parameters, body })
            }
            ast::DeclKind::Action(args, b) | ast::DeclKind::Branch(args, b) => {
                let (parameters, scope, result) = self.parameters(&d, args)?;
                let body = self.action(b, &scope, &d.span)?;
                self.output.symbols[id.0].signature = Some(Signature {
                    parameters: parameters.clone(),
                    result,
                    effect: Effect::at(Level::Action),
                    type_parameters: Vec::new(),
                });
                Some(DefinitionKind::Action { parameters, body })
            }
            ast::DeclKind::Update(args, b) => {
                let (parameters, scope, result) = self.parameters(&d, args)?;
                self.output.symbols[id.0].signature = Some(Signature {
                    parameters: parameters.clone(),
                    result,
                    effect: Effect::at(Level::Action),
                    type_parameters: Vec::new(),
                });
                let body = self.fragment_action(b, &scope, &d.span)?;
                self.fragments[id.0] = Some((parameters, body));
                None
            }
            ast::DeclKind::Step(b) => Some(DefinitionKind::Action {
                parameters: vec![],
                body: self.action(b, &empty, &d.span)?,
            }),
            ast::DeclKind::Init(body) => Some(DefinitionKind::Init(self.init_action(
                body,
                &empty,
                vec![],
                &d.span,
            )?)),
            ast::DeclKind::Enum(cases) => Some(DefinitionKind::Enum(cases.clone())),
            ast::DeclKind::Record { .. } | ast::DeclKind::Message(_) => None,
            ast::DeclKind::Spec {
                alias,
                body,
                fairness: clauses,
                constraints,
                action_constraints,
                view,
                ..
            } => {
                let declarations = validate_spec(body.as_ref(), alias.as_deref(), clauses)?;
                let (init, step) = (self.globals["init"], self.globals["step"]);
                self.declaration(init)?;
                self.declaration(step)?;
                let mut fairness = Vec::new();
                for declaration in declarations {
                    fairness.extend(self.fairness(declaration)?);
                }
                let constraints = constraints
                    .iter()
                    .map(|clause| self.globals[&clause.target.name])
                    .collect::<Vec<_>>();
                for constraint in &constraints {
                    self.declaration(*constraint)?;
                }
                let action_constraints = action_constraints
                    .iter()
                    .map(|clause| self.expr(&clause.value, &empty))
                    .collect::<ast::Result<Vec<_>>>()?;
                let view = view
                    .as_ref()
                    .map(|clause| self.globals[&clause.target.name]);
                if let Some(view) = view {
                    self.declaration(view)?;
                }
                Some(DefinitionKind::Spec {
                    init,
                    step,
                    fairness,
                    constraints,
                    action_constraints,
                    view,
                })
            }
            ast::DeclKind::State { domain, annotation } => {
                if let Some(e) = domain {
                    let domain = self.expr(e, &empty)?;
                    self.output.fixed_domains.push((id, domain));
                }
                self.range(id, annotation.as_ref())?;
                let mut refinement = self.refinement(annotation.as_ref())?;
                if domain.is_some() && !refinement.is_none() {
                    refinement = Refinement::Map(Box::new(Refinement::None), Box::new(refinement));
                }
                if !refinement.is_none() {
                    self.output.refinements.insert(id, refinement);
                }
                None
            }
            ast::DeclKind::Param(annotation) => {
                self.range(id, annotation.as_ref())?;
                let refinement = self.refinement(annotation.as_ref())?;
                if !refinement.is_none() {
                    self.output.refinements.insert(id, refinement);
                }
                None
            }
            _ => None,
        };
        if let Some(kind) = kind {
            if let DefinitionKind::Function { parameters, body } = &kind
                && d.name.starts_with("$enabled$")
            {
                self.guard_templates.insert(id, (parameters.clone(), *body));
            }
            if let DefinitionKind::Value(body) = &kind {
                self.derived.bodies.insert(id, *body);
            }
            let effect = match &kind {
                DefinitionKind::Value(body)
                | DefinitionKind::Assume(body)
                | DefinitionKind::Reach(body) => self.output.expression(*body).effect.clone(),
                DefinitionKind::Spec { .. } => Effect::at(Level::Temporal),
                _ => self.output.symbols[id.0].effect.clone(),
            };
            self.output.symbols[id.0].effect = effect;
            let definition = Definition { symbol: id, kind };
            if self.guard_template_requests.contains(&id) {
                self.deferred_guards.insert(id, definition);
            } else {
                self.output.definitions.push(definition);
            }
        }
        self.current_declaration = previous_declaration;
        self.marks[id.0] = 2;
        Ok(())
    }

    pub(super) fn range(
        &mut self,
        symbol: SymbolId,
        annotation: Option<&ast::TypeSyntax>,
    ) -> ast::Result<()> {
        if let Some(annotation) = annotation
            && let Some(bounds) = &annotation.range
        {
            let low = self.expr(&bounds.0, &Scope::new())?;
            let high = self.expr(&bounds.1, &Scope::new())?;
            self.output.ranges.push(Range {
                symbol,
                low,
                high,
                origin: annotation.span.clone(),
            });
        }
        Ok(())
    }

    pub(super) fn refinement(
        &mut self,
        annotation: Option<&ast::TypeSyntax>,
    ) -> ast::Result<Refinement> {
        let Some(annotation) = annotation else {
            return Ok(Refinement::None);
        };
        if let Some(bounds) = &annotation.range {
            return Ok(Refinement::Range {
                low: self.expr(&bounds.0, &Scope::new())?,
                high: self.expr(&bounds.1, &Scope::new())?,
                origin: annotation.span.clone(),
            });
        }
        let refinement = match (annotation.name.as_str(), annotation.args.as_slice()) {
            ("Set", [value]) => Refinement::Set(Box::new(self.refinement(Some(value))?)),
            ("List", [value]) => Refinement::List(Box::new(self.refinement(Some(value))?)),
            ("Map", [key, value]) => Refinement::Map(
                Box::new(self.refinement(Some(key))?),
                Box::new(self.refinement(Some(value))?),
            ),
            ("$Tuple", values) => Refinement::Tuple(
                values
                    .iter()
                    .map(|value| self.refinement(Some(value)))
                    .collect::<ast::Result<_>>()?,
            ),
            (name, fields) if !fields.is_empty() && self.checked.records.contains_key(name) => {
                let checked = self.checked;
                let mut fields = fields.iter();
                let mut constructors = std::collections::BTreeMap::new();
                for (constructor, declared) in &checked.records[name].constructors {
                    let refinements = declared
                        .iter()
                        .map(|_| self.refinement(fields.next()))
                        .collect::<ast::Result<Vec<_>>>()?;
                    constructors.insert(constructor.clone(), refinements);
                }
                Refinement::Constructors(constructors)
            }
            _ => Refinement::None,
        };
        Ok(match &refinement {
            Refinement::Constructors(values)
                if values.values().flatten().all(Refinement::is_none) =>
            {
                Refinement::None
            }
            Refinement::Set(value) | Refinement::List(value) if value.is_none() => Refinement::None,
            Refinement::Map(key, value) if key.is_none() && value.is_none() => Refinement::None,
            Refinement::Tuple(values) if values.iter().all(Refinement::is_none) => Refinement::None,
            _ => refinement,
        })
    }

    pub(super) fn structural_parameter(
        &self,
        function: SymbolId,
        arguments: &[ExprId],
    ) -> Option<(SymbolId, StructuralKind)> {
        let parameters = &self.output.symbol(function).signature.as_ref()?.parameters;
        for (position, argument) in arguments.iter().enumerate() {
            let (candidate, kind) = match &self.output.expression(*argument).kind {
                ExprKind::Builtin(Builtin::ListRest, values) if values.len() == 1 => {
                    (values[0], StructuralKind::List)
                }
                ExprKind::Builtin(Builtin::SetDifference, values) if values.len() == 2 => {
                    (values[0], StructuralKind::Set)
                }
                ExprKind::Binary(Binary::Sub, left, right)
                    if matches!(&self.output.expression(*right).kind,
                        ExprKind::Literal(Literal::Int(value))
                            if value.parse::<u128>().is_ok_and(|value| value > 0)) =>
                {
                    (*left, StructuralKind::Natural)
                }
                _ => continue,
            };
            let ExprKind::Name(parameter) = self.output.expression(candidate).kind else {
                continue;
            };
            if parameters.get(position) == Some(&parameter) {
                return Some((parameter, kind));
            }
        }
        None
    }
}
