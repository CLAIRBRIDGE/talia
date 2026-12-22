use super::{
    ResolverProfile,
    graph::*,
    levels::LevelGraph,
    source::{DependencyKind, EdgeResolution, ModuleId, SourceGraph},
    support::{self, EvaluationSupport, SymbolSupport},
};
use crate::tla_input::raw::SourceSpan;
use std::{collections::BTreeMap, path::Path};

#[derive(Clone, Debug)]
pub struct RootContext {
    pub module: ModuleId,
    pub context: ScopeId,
    pub names: Vec<(String, SymbolId)>,
    pub module_names: Vec<(String, SourceSpan)>,
}
#[derive(Clone, Debug, Default)]
pub struct ModuleScopedDefinitions {
    pub owned: BTreeMap<ModuleId, Vec<SymbolId>>,
    pub copies: BTreeMap<SymbolId, Vec<(InstanceId, SymbolId)>>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssumptionProvenance {
    Root,
    Extends,
}
#[derive(Clone, Debug)]
pub struct EvaluatedAssumption {
    pub statement: StatementId,
    pub expression: Option<ExprId>,
    pub symbol: Option<SymbolId>,
    pub module: ModuleId,
    pub provenance: AssumptionProvenance,
    pub span: SourceSpan,
}
#[derive(Clone, Debug)]
pub struct NativeDispatchInput {
    pub expression: ExprId,
    pub callee: ResolvedCallee,
    pub support: Option<EvaluationSupport>,
}

pub struct CheckedGraph {
    pub source: SourceGraph,
    pub scope: ScopeGraph,
    pub levels: LevelGraph,
    pub root: Option<RootContext>,
    pub scoped: ModuleScopedDefinitions,
    pub assumptions: Vec<EvaluatedAssumption>,
    pub support: Vec<SymbolSupport>,
    pub dispatch: Vec<NativeDispatchInput>,
    pub boundary: Option<super::bindings::Boundary>,
}

impl CheckedGraph {
    pub fn seal(root: &Path) -> Self {
        let folder = root.parent().unwrap_or(Path::new(".")).to_path_buf();
        Self::seal_with(root, ResolverProfile::import(folder))
    }

    pub fn seal_with(root: &Path, profile: ResolverProfile) -> Self {
        let source = SourceGraph::produce(root, profile);
        let scope = ScopeGraph::produce_instances(&source);
        let levels = LevelGraph::produce_obligations(&source, &scope);
        let root = source.root.and_then(|module| {
            let record = scope.module(module)?;
            let context = scope.context(record.context);
            Some(RootContext {
                module,
                context: record.context,
                names: context.entries.clone(),
                module_names: context
                    .module_names
                    .iter()
                    .map(|(name, span, _)| (name.clone(), span.clone()))
                    .collect(),
            })
        });
        let scoped = scoped(&scope);
        let assumptions = assumptions(&source, &scope);
        let support = support::records(&source.profile, &source, &scope);
        let by_symbol: BTreeMap<SymbolId, &EvaluationSupport> =
            support.iter().map(|s| (s.symbol, &s.evaluation)).collect();
        let dispatch = scope
            .expressions
            .iter()
            .filter_map(|e| match &e.occurrence {
                Some(OccurrenceBinding::Bound(callee)) => Some(NativeDispatchInput {
                    expression: e.id,
                    callee: *callee,
                    support: match callee {
                        ResolvedCallee::Language(_) => None,
                        ResolvedCallee::Source(s) => by_symbol.get(s).map(|e| (*e).clone()),
                    },
                }),
                _ => None,
            })
            .collect();
        Self {
            source,
            scope,
            levels,
            root,
            scoped,
            assumptions,
            support,
            dispatch,
            boundary: None,
        }
    }

    pub fn cfg_binding(&self, name: &str) -> Option<SymbolId> {
        let root = self.root.as_ref()?;
        let canonical = super::syntax::canonical(name);
        root.names
            .iter()
            .find(|(n, _)| super::syntax::canonical(n) == canonical)
            .map(|(_, id)| *id)
    }

    pub fn annotation_binding(&self, file: &str, name: &str) -> Option<SymbolId> {
        let stem = |f: &str| {
            let name = f.rsplit('/').next().unwrap_or(f);
            name.rsplit_once('.').map_or(name, |(s, _)| s).to_string()
        };
        let module = self
            .source
            .modules
            .iter()
            .find(|m| m.raw.file.as_str() == file)
            .or_else(|| {
                self.source
                    .modules
                    .iter()
                    .find(|m| stem(&m.raw.file) == stem(file))
            })?;
        let record = self.scope.module(module.id)?;
        let canonical = super::syntax::canonical(name);
        self.scope
            .context(record.context)
            .entries
            .iter()
            .find(|(n, _)| super::syntax::canonical(n) == canonical)
            .map(|(_, id)| *id)
    }

    pub fn support_of(&self, symbol: SymbolId) -> Option<&SymbolSupport> {
        self.support.iter().find(|s| s.symbol == symbol)
    }
}

fn scoped(scope: &ScopeGraph) -> ModuleScopedDefinitions {
    let mut out = ModuleScopedDefinitions::default();
    for copy in &scope.instance_copies {
        out.copies
            .entry(copy.source)
            .or_default()
            .push((copy.instance, copy.copy));
    }
    let copies: std::collections::BTreeSet<_> =
        scope.instance_copies.iter().map(|c| c.copy).collect();
    super::cost::visit(copies.len());
    for module in &scope.modules {
        let owned = scope
            .context(module.context)
            .entries
            .iter()
            .map(|(_, id)| *id)
            .filter(|id| {
                super::cost::visit(1);
                let s = scope.symbol(*id);
                s.owner == module.id && !copies.contains(id)
            })
            .collect();
        out.owned.insert(module.id, owned);
    }
    out
}

fn assumptions(source: &SourceGraph, scope: &ScopeGraph) -> Vec<EvaluatedAssumption> {
    fn visit(
        source: &SourceGraph,
        module: ModuleId,
        seen: &mut Vec<ModuleId>,
        order: &mut Vec<ModuleId>,
    ) {
        if seen.contains(&module) {
            return;
        }
        seen.push(module);
        let extended: Vec<_> = source
            .edges
            .iter()
            .filter(|e| e.owner == module && e.kind == DependencyKind::Extends)
            .filter_map(|e| match e.resolution {
                EdgeResolution::Module(id) => Some(id),
                _ => None,
            })
            .collect();
        for id in extended {
            visit(source, id, seen, order);
        }
        order.push(module);
    }
    let Some(root) = source.root else {
        return Vec::new();
    };
    let mut order = Vec::new();
    visit(source, root, &mut Vec::new(), &mut order);
    let mut out = Vec::new();
    for module in order {
        let Some(record) = scope.module(module) else {
            continue;
        };
        for id in &record.statements {
            let statement = &scope.statements[id.0];
            if statement.assumption {
                out.push(EvaluatedAssumption {
                    statement: statement.id,
                    expression: statement.expression,
                    symbol: statement.symbol,
                    module,
                    provenance: if module == root {
                        AssumptionProvenance::Root
                    } else {
                        AssumptionProvenance::Extends
                    },
                    span: statement.span.clone(),
                });
            }
        }
    }
    out
}
