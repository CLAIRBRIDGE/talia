use super::{
    graph::*,
    source::{DependencyKind, EdgeResolution, ModuleId, SourceGraph},
    syntax,
};
use crate::tla_input::raw::*;
use std::collections::BTreeSet;

pub(super) struct BinderPass<'a> {
    pub source: &'a SourceGraph,
    pub out: ScopeGraph,
    pub active: Vec<ModuleId>,
    complete: BTreeSet<ModuleId>,
    pub bind_instances: bool,
    pub except_depth: usize,
    pub next_label_set: usize,
    pub(super) recursive_index: super::recursive_scope::RecursiveIndex,
}
impl ScopeGraph {
    pub fn produce(source: &SourceGraph) -> Self {
        Self::produce_stage(source, false)
    }
    pub fn produce_instances(source: &SourceGraph) -> Self {
        Self::produce_stage(source, true)
    }
    fn produce_stage(source: &SourceGraph, bind_instances: bool) -> Self {
        let mut pass = BinderPass {
            source,
            bind_instances,
            out: Self::default(),
            active: Vec::new(),
            complete: BTreeSet::new(),
            except_depth: 0,
            next_label_set: 0,
            recursive_index: Default::default(),
        };
        let language = pass.context(None);
        pass.out.contexts[language.0].language_entries = super::language::entries();
        pass.out.language_context = Some(language);
        for m in &source.modules {
            pass.module(m.id);
        }
        pass.out
    }
}
impl BinderPass<'_> {
    pub(super) fn module(&mut self, owner: ModuleId) {
        if self.complete.contains(&owner) || self.active.contains(&owner) {
            return;
        }
        self.active.push(owner);
        let source = self.source.module(owner);
        let module = source.raw.modules[0].clone();
        let scope = self.context(self.out.language_context);
        let mut coverage = Coverage::Exact;
        for ext in &module.extends {
            let target = self
                .source
                .edges
                .iter()
                .find(|e| {
                    e.owner == owner && e.kind == DependencyKind::Extends && e.name == ext.text
                })
                .and_then(|e| {
                    if let EdgeResolution::Module(id) = e.resolution {
                        Some(id)
                    } else {
                        None
                    }
                });
            if let Some(id) = target {
                crate::stack::maybe_grow(|| self.module(id));
                if let Some(record) = self.out.module(id).cloned() {
                    for symbol in &record.exports {
                        self.insert(scope, *symbol, true);
                    }
                    let c = self.out.context(record.context).clone();
                    self.out.contexts[scope.0]
                        .module_names
                        .extend(c.module_names);
                    self.out.contexts[scope.0]
                        .pending_instances
                        .extend(c.pending_instances);
                    if record.coverage != Coverage::Exact {
                        coverage = record.coverage;
                    }
                } else {
                    coverage = self.gap(
                        ScopeRule::S2,
                        &ext.span,
                        "Cyclic EXTENDS has no completed context.",
                    );
                }
            } else {
                coverage = self.gap(
                    ScopeRule::S2,
                    &ext.span,
                    "Extendee lacks a selected context.",
                );
            }
        }
        let mut statements = Vec::new();
        for unit in &module.units {
            if let Some(kind) = super::recursive_scope::placement(&unit.kind) {
                self.placement(scope, kind, &unit.span);
            }
            match &unit.kind {
                RawUnitKind::Declaration { variable, names } => {
                    for decl in names {
                        let kind = if *variable {
                            SymbolKind::Variable
                        } else {
                            SymbolKind::Constant
                        };
                        let id = self.symbol(
                            owner, scope, &decl.name, &decl.span, kind, decl.arity, unit.local,
                        );
                        self.builtin_conflict(id);
                        self.insert(scope, id, false);
                    }
                }
                RawUnitKind::Recursive(names) => self.recursive(owner, scope, names),
                RawUnitKind::Definition(def) if syntax::is_instance(&source.raw, &def.body) => {
                    coverage =
                        self.instance(owner, scope, Some(def), &def.body, unit.local, &unit.span);
                }
                RawUnitKind::Definition(def) => {
                    self.definition(owner, scope, def, unit.local, None);
                }
                RawUnitKind::Instance(expr) => {
                    coverage = self.instance(owner, scope, None, expr, unit.local, &unit.span);
                }
                RawUnitKind::Assumption(s) | RawUnitKind::Theorem(s) => {
                    let mut c = if s.opaque {
                        self.gap(ScopeRule::S12, &s.body.span, "Opaque statement scope.")
                    } else {
                        Coverage::Exact
                    };
                    let body = if s.opaque {
                        None
                    } else {
                        Some(self.expression(owner, scope, &s.body, s.name.is_some()))
                    };
                    if let Some(body) = body {
                        c = self.out.expressions[body.0].coverage;
                    }
                    let symbol = s.name.as_ref().map(|name| {
                        let id = self.symbol(
                            owner,
                            scope,
                            name,
                            &unit.span,
                            SymbolKind::Statement,
                            0,
                            unit.local,
                        );
                        self.out.symbols[id.0].body = body;
                        self.out.symbols[id.0].coverage = c;
                        self.insert(scope, id, false);
                        id
                    });
                    let id = StatementId(self.out.statements.len());
                    self.out.statements.push(StatementRecord {
                        id,
                        symbol,
                        expression: body,
                        assumption: matches!(unit.kind, RawUnitKind::Assumption(_)),
                        span: unit.span.clone(),
                        coverage: c,
                    });
                    statements.push(id);
                }
                RawUnitKind::InnerModule(inner) => {
                    coverage = self.gap(
                        ScopeRule::S12,
                        &inner.span,
                        "Inner bodies and module-name resolution remain retained.",
                    );
                    self.out.contexts[scope.0].module_names.push((
                        inner.name.text.clone(),
                        inner.span.clone(),
                        coverage,
                    ));
                }
                RawUnitKind::OpaqueProof | RawUnitKind::UseHide { .. } | RawUnitKind::Unparsed => {
                    coverage = self.gap(
                        ScopeRule::S12,
                        &unit.span,
                        "Proof-only or unclassified unit scope retained.",
                    );
                }
            }
        }
        self.finish_recursive(scope);
        if coverage == Coverage::Exact
            && let Some(c) = self
                .out
                .symbols
                .iter()
                .filter(|s| s.owner == owner)
                .map(|s| s.coverage)
                .find(|c| *c != Coverage::Exact)
        {
            coverage = c;
        }
        if coverage == Coverage::Exact
            && let Some(c) = statements
                .iter()
                .map(|id| self.out.statements[id.0].coverage)
                .find(|c| *c != Coverage::Exact)
        {
            coverage = c;
        }
        let exports = self
            .out
            .context(scope)
            .entries
            .iter()
            .map(|(_, id)| *id)
            .filter(|id| self.out.symbol(*id).visibility == Visibility::Public)
            .collect::<Vec<_>>();
        self.out.contexts[scope.0].exports = exports.clone();
        let instances = self
            .out
            .instances
            .iter()
            .filter(|i| i.owner == owner)
            .map(|i| i.id)
            .collect();
        self.out.modules.push(ModuleRecord {
            id: owner,
            source: source.source,
            context: scope,
            exports,
            units: module.units,
            statements,
            instances,
            coverage,
        });
        self.complete.insert(owner);
        self.active.pop();
    }
    pub(super) fn symbol(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        name: &RawName,
        span: &SourceSpan,
        kind: SymbolKind,
        arity: usize,
        local: bool,
    ) -> SymbolId {
        let id = SymbolId(self.out.symbols.len());
        self.out.symbols.push(SymbolRecord {
            id,
            name: name.text.clone(),
            kind,
            arity,
            function_parameters: None,
            declared_level: match kind {
                SymbolKind::Variable => Some(DeclaredLevel::State),
                SymbolKind::Constant | SymbolKind::Formal | SymbolKind::Bound => {
                    Some(DeclaredLevel::Constant)
                }
                _ => None,
            },
            owner,
            original: OriginalDefinitionId {
                source: self.source.module(owner).source,
                span: span.clone(),
                kind,
            },
            binding_span: span.clone(),
            name_span: name.span.clone(),
            visibility: if local || matches!(kind, SymbolKind::Formal | SymbolKind::Bound) {
                Visibility::Local
            } else {
                Visibility::Public
            },
            formals: Vec::new(),
            body: None,
            scope,
            recursive: false,
            recursive_declaration: None,
            recursive_section: None,
            recursive_section_order: None,
            recursive_recheck: false,
            defined: true,
            coverage: self.context_coverage(scope),
        });
        id
    }
    pub(super) fn builtin_conflict(&mut self, id: SymbolId) {
        let s = self.out.symbol(id).clone();
        if super::language::lookup(&s.name).is_some() {
            self.error(
                ScopeRule::S3,
                format!(
                    "Multiply-defined symbol '{}': this definition or declaration conflicts \nwith the one at In module --TLA+ BUILTINS--.",
                    s.name
                ),
                &s.original.span,
            );
        }
    }
    pub(super) fn definition(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        def: &RawDefinition,
        local: bool,
        outer_labels: Option<&mut super::labels::LabelState>,
    ) -> SymbolId {
        let old = self.out.lookup(scope, &def.name.text);
        let function = def.form == DefinitionForm::Function;
        let definition_span = syntax::definition_span(def);
        let mut incomplete_function = false;
        if old.is_none() && super::language::lookup(&def.name.text).is_some() {
            self.error(
                ScopeRule::S4,
                format!(
                    "Operator {} already defined or declared.",
                    syntax::spelling(&def.name.text)
                ),
                &definition_span,
            );
        }
        let mut reuse = None;
        if let Some(old) = old {
            let s = self.out.symbol(old);
            if s.recursive && !s.defined {
                if s.scope != scope {
                    self.error(
                        ScopeRule::S11,
                        format!(
                            "Recursive {} {} defined at wrong LET/IN level.",
                            if function { "function" } else { "operator" },
                            def.name.text
                        ),
                        &definition_span,
                    );
                } else {
                    reuse = Some(old);
                    let mismatch = if function {
                        s.arity != 0
                    } else {
                        s.arity != def.params.len()
                            || def.params.last().is_some_and(|p| p.arity != 0)
                    };
                    if mismatch {
                        incomplete_function = function;
                        let message = if function {
                            format!(
                                "Function {} has operator arguments in its RECURSIVE declaration.",
                                def.name.text
                            )
                        } else {
                            format!(
                                "Definition of {} has different arity than its RECURSIVE declaration.",
                                def.name.text
                            )
                        };
                        self.error(ScopeRule::S11, message, &definition_span);
                    }
                }
            } else {
                let message = if function {
                    format!(
                        "Function name `{}' already defined or declared.",
                        def.name.text
                    )
                } else {
                    format!(
                        "Operator {} already defined or declared.",
                        syntax::spelling(&def.name.text)
                    )
                };
                self.diagnostic(
                    Severity::Error,
                    ScopeRule::S4,
                    message,
                    &definition_span,
                    Some(old),
                    None,
                );
            }
        }
        let id = reuse.unwrap_or_else(|| {
            self.symbol(
                owner,
                scope,
                &def.name,
                &syntax::definition_span(def),
                SymbolKind::Operator,
                def.params.len(),
                local,
            )
        });
        self.out.symbols[id.0].name_span = def.name.span.clone();
        if old.is_none() {
            self.builtin_conflict(id);
        }
        let params_scope = self.context(Some(scope));
        let mut formals = Vec::new();
        for p in &def.params {
            let formal = self.symbol(
                owner,
                params_scope,
                &p.name,
                &p.span,
                SymbolKind::Formal,
                p.arity,
                false,
            );
            self.builtin_conflict(formal);
            self.insert(params_scope, formal, false);
            formals.push(formal);
        }
        if old.is_none()
            && let Some(formal) = self.out.lookup(params_scope, &def.name.text)
        {
            self.diagnostic(
                Severity::Error,
                ScopeRule::S4,
                format!(
                    "Operator {} already defined or declared.",
                    syntax::spelling(&def.name.text)
                ),
                &definition_span,
                Some(formal),
                Some(id),
            );
        }
        self.out.symbols[id.0].formals = formals;
        let body = if function {
            match syntax::function(&self.source.module(owner).raw, def) {
                Some((binders, body)) => {
                    self.out.symbols[id.0].function_parameters = Some(binders.len());
                    self.function_body(
                        owner,
                        params_scope,
                        &binders,
                        &body,
                        def,
                        old.is_none().then_some(id),
                        outer_labels,
                    )
                }
                None => self.unparsed(
                    owner,
                    params_scope,
                    &def.body,
                    "Function syntax lacks an executable view.",
                ),
            }
        } else {
            self.expression(owner, params_scope, &def.body, true)
        };
        if reuse.is_some() {
            self.out.symbols[id.0].original.span = syntax::definition_span(def);
        }
        self.definition_section(id, scope);
        self.out.symbols[id.0].body = Some(body);
        self.out.symbols[id.0].defined = !incomplete_function;
        if self.out.symbols[id.0].coverage == Coverage::Exact {
            self.out.symbols[id.0].coverage = self.out.expressions[body.0].coverage;
        }
        if reuse.is_none() {
            self.insert(scope, id, false);
        }
        id
    }
}
