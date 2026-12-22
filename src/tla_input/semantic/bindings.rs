use super::{
    checked::CheckedGraph,
    graph::{SymbolId, SymbolKind},
    source::ModuleId,
};
use crate::tla_input::{Place, cfg::Constant, load::Model};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CfgRole {
    Specification,
    Init,
    Next,
    Invariant,
    Property,
    Constraint,
    ActionConstraint,
    Symmetry,
    View,
    Alias,
    Postcondition,
    ConstantValue,
    Replaced,
    ReplacementTarget,
    ScopedName,
    ScopedTarget,
    ScopedValue,
}

#[derive(Clone, Debug)]
pub struct CfgBinding {
    pub role: CfgRole,
    pub name: String,
    pub at: Place,
    pub module: Option<ModuleId>,
    pub symbol: Option<SymbolId>,
    pub copies: Vec<SymbolId>,
    pub legacy: Option<String>,
}

#[derive(Clone, Debug)]
pub struct AnnotationBinding {
    pub name: String,
    pub at: Place,
    pub symbol: Option<SymbolId>,
    pub copies: Vec<SymbolId>,
    pub legacy: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Boundary {
    pub cfg: Vec<CfgBinding>,
    pub annotations: Vec<AnnotationBinding>,
}

fn file_name(file: &str) -> &str {
    file.rsplit('/').next().unwrap_or(file)
}

pub struct LegacyIdentityBridge {
    by_place: HashMap<(String, usize, usize), Option<String>>,
}

impl LegacyIdentityBridge {
    pub fn new(model: &Model) -> Self {
        let mut by_place: HashMap<_, Option<String>> = HashMap::new();
        let places = model
            .defs
            .iter()
            .map(|(n, d)| (n, &d.at))
            .chain(model.constants.iter().map(|(n, _, at)| (n, at)))
            .chain(model.variables.iter().map(|(n, at)| (n, at)));
        for (name, at) in places {
            let key = (file_name(&at.file).to_string(), at.line, at.col);
            by_place
                .entry(key)
                .and_modify(|known| {
                    if known.as_deref() != Some(name.as_str()) {
                        *known = None;
                    }
                })
                .or_insert_with(|| Some(name.clone()));
        }
        Self { by_place }
    }

    pub fn legacy(&self, g: &CheckedGraph, id: SymbolId) -> Option<String> {
        let place = definition_place(g, id)?;
        self.by_place
            .get(&(file_name(&place.file).to_string(), place.line, place.col))
            .cloned()
            .flatten()
    }
}

pub fn definition_place(g: &CheckedGraph, id: SymbolId) -> Option<Place> {
    let symbol = g.scope.symbol(id);
    let module = g
        .source
        .modules
        .iter()
        .find(|m| m.source == symbol.original.source)?;
    let start = symbol.original.span.bytes.start;
    let token = module.raw.tokens.iter().find(|t| {
        t.span.bytes.start >= start && t.token.comment().is_none() && !t.token.is_word("LOCAL")
    })?;
    Some(super::boundary::place(g, &token.span))
}

fn lookup(g: &CheckedGraph, module: ModuleId, name: &str) -> Option<SymbolId> {
    let record = g.scope.module(module)?;
    let canonical = super::syntax::canonical(name);
    g.scope
        .context(record.context)
        .entries
        .iter()
        .find(|(n, _)| super::syntax::canonical(n) == canonical)
        .map(|(_, id)| *id)
        .filter(|id| {
            !matches!(
                g.scope.symbol(*id).kind,
                SymbolKind::Formal | SymbolKind::Bound
            )
        })
}

fn copies(g: &CheckedGraph, id: Option<SymbolId>) -> Vec<SymbolId> {
    id.and_then(|id| g.scoped.copies.get(&id))
        .map(|c| c.iter().map(|(_, copy)| *copy).collect())
        .unwrap_or_default()
}

pub fn bind_cfg(g: &CheckedGraph, bridge: &LegacyIdentityBridge, model: &Model) -> Vec<CfgBinding> {
    let cfg = &model.cfg;
    let root = g.root.as_ref().map(|r| r.module);
    let module_named = |name: &str| {
        g.source
            .modules
            .iter()
            .find(|m| m.name == name)
            .map(|m| m.id)
    };
    let mut out = Vec::new();
    let mut push = |role, name: &str, at: &Place, module: Option<ModuleId>| {
        let symbol = module.and_then(|m| lookup(g, m, name));
        out.push(CfgBinding {
            role,
            name: name.into(),
            at: at.clone(),
            module,
            symbol,
            copies: if module == root {
                Vec::new()
            } else {
                copies(g, symbol)
            },
            legacy: symbol.and_then(|s| bridge.legacy(g, s)),
        });
    };
    let single = [
        (CfgRole::Specification, &cfg.specification),
        (CfgRole::Init, &cfg.init),
        (CfgRole::Next, &cfg.next),
        (CfgRole::Symmetry, &cfg.symmetry),
        (CfgRole::View, &cfg.view),
        (CfgRole::Alias, &cfg.alias),
    ];
    for (role, entry) in single {
        if let Some((name, at)) = entry {
            push(role, name, at, root);
        }
    }
    let lists = [
        (CfgRole::Invariant, &cfg.invariants),
        (CfgRole::Property, &cfg.properties),
        (CfgRole::Constraint, &cfg.constraints),
        (CfgRole::ActionConstraint, &cfg.action_constraints),
        (CfgRole::Postcondition, &cfg.postconditions),
    ];
    for (role, entries) in lists {
        for (name, at) in entries {
            push(role, name, at, root);
        }
    }
    for constant in &cfg.constants {
        match constant {
            Constant::Value(name, _, at) => push(CfgRole::ConstantValue, name, at, root),
            Constant::Replace(name, target, at) => {
                push(CfgRole::Replaced, name, at, root);
                push(CfgRole::ReplacementTarget, target, at, root);
            }
        }
    }
    for (name, module, target, at) in &cfg.scoped {
        push(CfgRole::ScopedName, name, at, module_named(module));
        push(CfgRole::ScopedTarget, target, at, root);
    }
    for (name, module, _, at) in &cfg.scoped_values {
        push(CfgRole::ScopedValue, name, at, module_named(module));
    }
    out
}

pub fn bind_annotations(
    g: &CheckedGraph,
    bridge: &LegacyIdentityBridge,
    model: &Model,
) -> Vec<AnnotationBinding> {
    use crate::tla_input::annot::Target;
    model
        .declared
        .iter()
        .filter_map(|d| {
            let name = match &d.target {
                Target::Variable(n) | Target::Constant(n) | Target::Operator(n) => n,
                Target::Module => return None,
            };
            let symbol = g.annotation_binding(&d.at.file, name);
            Some(AnnotationBinding {
                name: name.clone(),
                at: d.at.clone(),
                symbol,
                copies: copies(g, symbol),
                legacy: symbol.and_then(|s| bridge.legacy(g, s)),
            })
        })
        .collect()
}

pub fn bound(model: &Model) -> Boundary {
    let bridge = LegacyIdentityBridge::new(model);
    Boundary {
        cfg: bind_cfg(&model.checked, &bridge, model),
        annotations: bind_annotations(&model.checked, &bridge, model),
    }
}
