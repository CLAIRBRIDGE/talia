use super::{
    ResolverKind, ResolverProfile, SourceOrigin, discover,
    resolver::{self, Resolver, Selected},
};
use crate::tla_input::{
    Place,
    raw::{RawName, RawSource, RawUnitKind, SourceSpan},
};
use std::{collections::BTreeMap, ops::Range, path::Path, sync::Arc};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SourceId(usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ModuleId(usize);

#[derive(Clone, Debug)]
pub struct SourceRecord {
    pub id: SourceId,
    pub identity: String,
    pub path: String,
    pub bytes: Arc<[u8]>,
    pub byte_digest: String,
    pub origin: SourceOrigin,
    pub selected_block: Option<Range<usize>>,
    pub profile: Arc<ResolverProfile>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DependencyKind {
    Extends,
    Instance,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EdgeResolution {
    Module(ModuleId),
    Missing,
    InvalidSource,
    RetainedInner,
}

#[derive(Clone, Debug)]
pub struct DependencyEdge {
    pub owner: ModuleId,
    pub name: String,
    pub kind: DependencyKind,
    pub span: SourceSpan,
    pub resolution: EdgeResolution,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceRule {
    M1,
    M2,
    M4,
    M6,
    M7,
    Syntax,
}

#[derive(Clone, Debug)]
pub struct SourceDiagnostic {
    pub rule: SourceRule,
    pub message: String,
    pub span: SourceSpan,
    pub path: Vec<ModuleId>,
}

#[derive(Clone, Debug)]
pub struct SourceGap {
    pub rule: SourceRule,
    pub span: SourceSpan,
    pub reason: String,
}

#[derive(Clone, Debug)]
pub struct SourceModule {
    pub id: ModuleId,
    pub source: SourceId,
    pub name: String,
    pub raw: RawSource,
    pub inner_name_hints: Vec<RawName>,
}

#[derive(Clone, Debug)]
pub struct SourceGraph {
    pub profile: Arc<ResolverProfile>,
    pub root: Option<ModuleId>,
    pub sources: Vec<SourceRecord>,
    pub modules: Vec<SourceModule>,
    pub edges: Vec<DependencyEdge>,
    pub diagnostics: Vec<SourceDiagnostic>,
    pub gaps: Vec<SourceGap>,
}

impl SourceGraph {
    pub fn produce(root: &Path, profile: ResolverProfile) -> Self {
        let profile = Arc::new(profile);
        let mut builder = Builder {
            graph: Self {
                profile,
                root: None,
                sources: Vec::new(),
                modules: Vec::new(),
                edges: Vec::new(),
                diagnostics: Vec::new(),
                gaps: Vec::new(),
            },
            resolver: Resolver::default(),
            states: Vec::new(),
            active: Vec::new(),
            identities: BTreeMap::new(),
            names: BTreeMap::new(),
        };
        let at = SourceSpan {
            bytes: 0..0,
            at: Place::new(&root.display().to_string(), 1, 1),
        };
        if let ResolverKind::Unsupported(policy) = &builder.graph.profile.kind {
            let message = format!("Unsupported source resolver profile: {policy}.");
            builder.diagnostic(SourceRule::M7, message, at);
            return builder.graph;
        }
        match builder
            .resolver
            .file(root, SourceOrigin::SpecificationFolder)
        {
            Ok(Some(selected)) => {
                builder.graph.root = builder.visit(selected, &at);
            }
            Ok(None) => {
                let name = root.file_stem().unwrap_or_default().to_string_lossy();
                builder.diagnostic(
                    SourceRule::M4,
                    format!("Cannot find source file for module {name}."),
                    at,
                );
            }
            Err(message) => builder.diagnostic(SourceRule::M4, message, at),
        }
        builder.graph
    }

    pub fn module(&self, id: ModuleId) -> &SourceModule {
        &self.modules[id.0]
    }
    pub fn source(&self, id: SourceId) -> &SourceRecord {
        &self.sources[id.0]
    }
}

#[derive(Clone, Copy)]
enum State {
    Active,
    Complete,
}

struct Builder {
    graph: SourceGraph,
    resolver: Resolver,
    states: Vec<State>,
    active: Vec<ModuleId>,
    identities: BTreeMap<(String, Option<String>, Option<String>), Option<ModuleId>>,
    names: BTreeMap<String, ModuleId>,
}

impl Builder {
    fn diagnostic(&mut self, rule: SourceRule, message: String, span: SourceSpan) {
        self.graph.diagnostics.push(SourceDiagnostic {
            rule,
            message,
            span,
            path: self.active.clone(),
        });
    }

    fn visit(&mut self, selected: Selected, at: &SourceSpan) -> Option<ModuleId> {
        let key = (
            selected.identity.clone(),
            selected.block.clone(),
            selected.external_stem.clone(),
        );
        if let Some(id) = self.identities.get(&key) {
            return *id;
        }
        self.identities.insert(key.clone(), None);
        let source = SourceId(self.graph.sources.len());
        self.graph.sources.push(SourceRecord {
            id: source,
            identity: selected.identity.clone(),
            path: selected.path.clone(),
            bytes: selected.bytes.clone(),
            byte_digest: crate::hash::checksum(&selected.bytes),
            origin: selected.origin.clone(),
            selected_block: None,
            profile: self.graph.profile.clone(),
        });
        let text = match std::str::from_utf8(&selected.bytes) {
            Ok(text) => text,
            Err(error) => {
                self.diagnostic(
                    SourceRule::Syntax,
                    format!("Source is not UTF-8: {error}"),
                    at.clone(),
                );
                return None;
            }
        };
        let view = resolver::lexical_view(text, selected.block.as_deref());
        let raw = match RawSource::parse_semantic(&selected.path, &view) {
            Ok(raw) => raw,
            Err(error) => {
                self.diagnostic(
                    SourceRule::Syntax,
                    error.message,
                    SourceSpan {
                        bytes: 0..0,
                        at: error.place,
                    },
                );
                return None;
            }
        };
        let Some(block) = raw.modules.first() else {
            self.diagnostic(
                SourceRule::Syntax,
                "No top level module header.".into(),
                at.clone(),
            );
            return None;
        };
        self.graph.sources[source.0].selected_block = Some(block.span.bytes.clone());
        if let Some(stem) = &selected.external_stem
            && stem != &block.name.text
        {
            self.diagnostic(SourceRule::M4, format!(
                "File name '{stem}' does not match the name '{}' of the top level module it contains.",
                block.name.text), block.name.span.clone());
            return None;
        }
        let name = block.name.text.clone();
        let dependencies = discover::dependencies(&raw, block);
        let mut hints = Vec::new();
        for unit in &block.units {
            match &unit.kind {
                RawUnitKind::InnerModule(inner) => {
                    hints.push(inner.name.clone());
                    self.graph.gaps.push(SourceGap {
                        rule: SourceRule::M1,
                        span: inner.span.clone(),
                        reason: "Inner body and full module-name contexts are retained gaps."
                            .into(),
                    });
                }
                RawUnitKind::OpaqueProof | RawUnitKind::UseHide { .. } => {
                    self.graph.gaps.push(SourceGap {
                        rule: SourceRule::M2,
                        span: unit.span.clone(),
                        reason: "Proof-only dependency scope is retained, not scanned.".into(),
                    })
                }
                RawUnitKind::Assumption(s) | RawUnitKind::Theorem(s) if s.opaque => {
                    self.graph.gaps.push(SourceGap {
                        rule: SourceRule::M2,
                        span: unit.span.clone(),
                        reason: "Opaque ASSUME/PROVE scope is retained, not scanned.".into(),
                    })
                }
                _ => {}
            }
        }
        let id = ModuleId(self.graph.modules.len());
        self.identities.insert(key, Some(id));
        self.names.entry(name.clone()).or_insert(id);
        self.graph.modules.push(SourceModule {
            id,
            source,
            name,
            raw,
            inner_name_hints: hints,
        });
        self.states.push(State::Active);
        self.active.push(id);
        for (kind, target) in dependencies {
            self.dependency(id, kind, target, &selected);
        }
        self.active.pop();
        self.states[id.0] = State::Complete;
        Some(id)
    }

    fn dependency(
        &mut self,
        owner: ModuleId,
        kind: DependencyKind,
        target: RawName,
        selected: &Selected,
    ) {
        let index = self.graph.edges.len();
        self.graph.edges.push(DependencyEdge {
            owner,
            name: target.text.clone(),
            kind,
            span: target.span.clone(),
            resolution: EdgeResolution::InvalidSource,
        });
        if self.graph.modules[owner.0]
            .inner_name_hints
            .iter()
            .any(|n| n.text == target.text)
        {
            self.graph.edges[index].resolution = EdgeResolution::RetainedInner;
            self.graph.gaps.push(SourceGap {
                rule: SourceRule::M1,
                span: target.span,
                reason: format!(
                    "{} needs the retained inner module-name context algorithm.",
                    target.text
                ),
            });
            return;
        }
        let known = self.names.get(&target.text).copied();
        let resolved = if let Some(id) = known {
            Some(id)
        } else {
            match self
                .resolver
                .find(&self.graph.profile, &target.text, selected)
            {
                Ok(Some(source)) => crate::stack::maybe_grow(|| self.visit(source, &target.span)),
                Ok(None) => {
                    self.graph.edges[index].resolution = EdgeResolution::Missing;
                    self.diagnostic(
                        SourceRule::M4,
                        format!(
                            "Cannot find source file for module {} imported in module {}.",
                            target.text, self.graph.modules[owner.0].name
                        ),
                        target.span.clone(),
                    );
                    None
                }
                Err(message) => {
                    self.diagnostic(SourceRule::M4, message, target.span.clone());
                    None
                }
            }
        };
        let Some(id) = resolved else { return };
        self.graph.edges[index].resolution = EdgeResolution::Module(id);
        if matches!(self.states[id.0], State::Active) {
            let start = self.active.iter().position(|active| *active == id).unwrap();
            let mut path: Vec<_> = self.active[start..]
                .iter()
                .map(|id| {
                    let path = &self.graph.source(self.graph.module(*id).source).path;
                    std::path::Path::new(path.as_str())
                        .file_name()
                        .map_or_else(|| path.clone(), |name| name.to_string_lossy().into_owned())
                })
                .collect();
            path.push(path[0].clone());
            self.diagnostic(
                SourceRule::M6,
                format!(
                    "Circular dependency among .tla files; dependency cycle is:\n\n  {}",
                    path.join(" --> ")
                ),
                target.span,
            );
        }
        if kind == DependencyKind::Extends {
            let hints = self.graph.modules[id.0].inner_name_hints.clone();
            self.graph.modules[owner.0].inner_name_hints.extend(hints);
        }
    }
}
