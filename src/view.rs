mod analysis;
pub mod diagram_layout;
#[cfg(feature = "native")]
pub(crate) use analysis::analyze_resolved;
pub use analysis::{analyze, analyze_scenario};

mod translate;
use translate::translate_model;
mod json;
pub use json::json;

mod html;

pub use html::{render, render_error};
mod instances;
use instances::{instance_display, scalar_display};
mod access;
use access::{AccessIndex, resolved_paths, resolved_write_state, step_paths};
mod expression_equality;
mod expressions;
use expressions::Expander;
mod variants;
use variants::{resolved_constrained_variants, resolved_targets};
mod tags;
pub(crate) use tags::FALLBACK_NOTE;
pub use tags::MachineKind;

use crate::{
    ast::{Block, Decl, DeclKind, Expr, ExprKind, Span, Stmt, StmtKind, TypeSyntax, Update},
    backend::{core, resolve},
    check::{Checked, Type},
    structure::{self, DeltaGroup, Source, Write},
};
use std::collections::{BTreeMap, BTreeSet};

mod card;
mod flow;
mod property_text;
mod text;

pub use card::{CardItem, CardWrite, Takes};
pub use property_text::TemporalPart;

pub use flow::{MessageFlow, Reader};
pub use text::text;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Edge {
    pub action: String,
    pub from: String,
    pub to: String,
    pub preserves: bool,
    pub qualifier: Option<String>,
    pub condition: Option<String>,
    pub condition_span: Option<Span>,
    pub delta: Vec<DeltaGroup>,
    pub source: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstanceDisplay {
    pub keys: Vec<String>,
    pub total: usize,
    pub generic: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScenarioInstances {
    pub scenario: String,
    pub display: InstanceDisplay,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateDiagram {
    pub state: String,
    pub kind: MachineKind,
    pub enum_name: String,
    pub variants: Vec<String>,
    pub initial: Vec<String>,
    pub edges: Vec<Edge>,
    pub source: Span,
    pub node_source: Span,
    pub map: bool,
    pub domain: Option<String>,
    pub instances: InstanceDisplay,
    pub scenario_instances: Vec<ScenarioInstances>,
    pub trivial: bool,
}

impl StateDiagram {
    pub fn unwritten(&self) -> bool {
        self.kind != MachineKind::Enum && self.edges.iter().all(|edge| edge.preserves)
    }

    pub fn keeps(&self, edge: &Edge) -> bool {
        edge.preserves
            && !edge
                .delta
                .iter()
                .flat_map(|group| &group.writes)
                .any(|write| writes_state(write, &self.state))
    }

    pub fn unchanged_by(&self) -> Vec<String> {
        let mut unchanged = self
            .edges
            .iter()
            .filter(|edge| self.keeps(edge))
            .map(|edge| edge.action.clone())
            .collect::<BTreeSet<_>>();
        unchanged.retain(|action| {
            !self
                .edges
                .iter()
                .any(|edge| &edge.action == action && !self.keeps(edge))
        });
        unchanged.into_iter().collect()
    }
}

pub(crate) fn writes_state(write: &str, state: &str) -> bool {
    write.split(['[', '\'', ' ']).next() == Some(state)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateSummary {
    pub name: String,
    pub type_text: Option<String>,
    pub domain: Option<String>,
    pub source: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionSummary {
    pub name: String,
    pub parameters: Vec<String>,
    pub parameter_types: Vec<Option<String>>,
    pub env: bool,
    pub reads: Vec<String>,
    pub writes: Vec<String>,
    pub edges: Vec<structure::Edge>,
    pub card: Vec<CardItem>,
    pub source: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PropertySummary {
    pub kind: String,
    pub name: String,
    pub variables: Vec<String>,
    pub source: Span,
    pub body: Option<Source>,
    pub parts: Vec<TemporalPart>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelView {
    pub scenario: Option<String>,
    pub states: Vec<StateSummary>,
    pub state_variables: Vec<String>,
    pub diagrams: Vec<StateDiagram>,
    pub actions: Vec<ActionSummary>,
    pub properties: Vec<PropertySummary>,
    pub messages: Vec<MessageFlow>,
    pub graph: Option<StateGraph>,
    pub names: crate::modules::NameTable,
}

#[derive(Clone, Default)]
struct ResolvedPath {
    guards: Vec<core::ExprId>,
    writes: Vec<core::Write>,
    origin: Option<Span>,
    bindings: Vec<(core::SymbolId, core::ExprId)>,
}

const INSTANCE_LIMIT: usize = 8;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ConstantValue {
    Int(i64),
    Bool(bool),
    String(String),
    Symbol(String),
    Set(BTreeSet<ConstantValue>),
    Range(i64, i64),
}

#[derive(Clone)]
struct Constraint {
    values: BTreeSet<String>,
    qualifier: Option<String>,
}

#[derive(Clone, Debug)]
enum AnalyzedExpr {
    Literal(AnalyzedLiteral),
    Name(core::SymbolId),
    Unary(core::Unary, std::rc::Rc<AnalyzedExpr>),
    Binary(
        core::Binary,
        std::rc::Rc<AnalyzedExpr>,
        std::rc::Rc<AnalyzedExpr>,
    ),
    Call(core::SymbolId, Vec<std::rc::Rc<AnalyzedExpr>>),
    Builtin(core::Builtin, Vec<std::rc::Rc<AnalyzedExpr>>),
    Index(std::rc::Rc<AnalyzedExpr>, std::rc::Rc<AnalyzedExpr>),
    Map {
        binders: Vec<(core::SymbolId, std::rc::Rc<AnalyzedExpr>)>,
        value: std::rc::Rc<AnalyzedExpr>,
    },
    SetFilter {
        binders: Vec<(core::SymbolId, std::rc::Rc<AnalyzedExpr>)>,
        predicate: std::rc::Rc<AnalyzedExpr>,
    },
    SetMap {
        binders: Vec<(core::SymbolId, std::rc::Rc<AnalyzedExpr>)>,
        value: std::rc::Rc<AnalyzedExpr>,
        predicate: Option<std::rc::Rc<AnalyzedExpr>>,
    },
    Quant {
        universal: bool,
        binder: core::SymbolId,
        domain: std::rc::Rc<AnalyzedExpr>,
        value: std::rc::Rc<AnalyzedExpr>,
    },
    Case(core::ExprId),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum AnalyzedLiteral {
    Int(String),
    Bool(bool),
    String(String),
    Enum {
        owner: core::SymbolId,
        variant: String,
    },
}

const KEEPS: &str = "\u{0}keeps";

const STYLE: &str = r#"
:root{color-scheme:light dark;--bg:#f6f7f5;--surface:#fff;--surface-soft:#eef1ed;--text:#17201b;--muted:#627068;--border:rgba(23,32,27,.1);--accent:#256c4d;--accent-soft:#dcece3;--danger:#a23b35;--danger-soft:#f8e5e2;--shadow:0 1px 2px rgba(20,30,24,.05),0 8px 24px rgba(20,30,24,.06)}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--text);font-family:ui-sans-serif,-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;line-height:1.5}main{width:min(1180px,calc(100% - 32px));margin:0 auto;padding:64px 0 96px}header{margin-bottom:40px}h1,h2,h3,p{margin:0}h1{max-width:20ch;font-size:clamp(2rem,5vw,4rem);line-height:1.02;letter-spacing:-.04em;text-wrap:balance}h2{font-size:1.4rem;letter-spacing:-.02em}h3{font-size:1rem}a{color:inherit}.kind{color:var(--accent);font-size:.85rem;font-weight:650}.machine-type{margin-top:4px;color:var(--muted);font-size:.9rem}.lede{max-width:60ch;margin-top:16px;color:var(--muted);font-size:1.05rem}.sources{margin-top:14px;color:var(--muted);font-size:.82rem}.sources summary{cursor:pointer}.sources ul{margin:8px 0 0;padding-left:22px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace}.status{margin-top:18px;color:var(--muted);font-size:.85rem}section{margin-top:24px;padding:28px;background:var(--surface);border:1px solid var(--border);border-radius:18px;box-shadow:var(--shadow)}.section-heading{display:flex;align-items:end;justify-content:space-between;gap:24px;margin-bottom:24px}.section-heading>p{max-width:52ch;color:var(--muted);font-size:.9rem}.instance-note{display:block;margin-top:4px}.diagram-scroll{overflow-x:auto;border:1px solid var(--border);border-radius:12px;background:var(--surface-soft)}svg{display:block;width:100%;min-width:620px;height:auto}.node{fill:var(--surface);stroke:var(--accent);stroke-width:2}.node.meta{fill:var(--surface-soft);stroke:var(--muted);stroke-dasharray:5 5}.initial{fill:none;stroke:var(--accent);stroke-width:2;opacity:.35}.node-label,.edge-label{fill:var(--text);font-family:inherit;text-anchor:middle}.node-label{font-size:14px;font-weight:700}.edge-label{font-size:11px;font-weight:650;paint-order:stroke;stroke:var(--surface-soft);stroke-width:5px;stroke-linejoin:round}.edge{fill:none;stroke:var(--accent);stroke-width:1.75}.edge.dashed{stroke:var(--muted);stroke-dasharray:6 5}marker path{fill:var(--accent)}.edge-list{display:grid;margin-top:18px;border-top:1px solid var(--border)}.edge-row{display:grid;grid-template-columns:minmax(90px,1fr) minmax(160px,2fr) minmax(90px,1fr);gap:16px;padding:10px 4px;border-bottom:1px solid var(--border);font-size:.88rem}.edge-row strong{display:flex;flex-direction:column;align-items:flex-start}.edge-row strong small,.edge-delta small{color:var(--muted);font-size:.72rem;font-weight:500}.edge-delta{display:flex;flex-direction:column;margin-top:4px;text-align:left;font-family:ui-monospace,SFMono-Regular,Menlo,monospace}.edge-delta em,.action-edge em{font-family:inherit;font-style:normal;color:var(--muted)}.edge-row>span:last-child{text-align:right}.edge-row.preserves strong{color:var(--muted)}.edge-head{color:var(--muted);font-size:.7rem;font-weight:750;letter-spacing:.08em;text-transform:uppercase}.action-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(240px,1fr));gap:12px}.action{padding:18px;border:1px solid var(--border);border-radius:12px;background:var(--surface-soft)}dl{display:grid;gap:8px;margin:14px 0 0}dl div{display:grid;grid-template-columns:54px 1fr;gap:8px}dt{color:var(--muted);font-size:.78rem}dd{margin:0;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:.78rem;overflow-wrap:anywhere}.action-edges{display:grid;gap:8px;margin-top:14px}.action-edge{display:flex;flex-direction:column;gap:2px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:.75rem}.action-edge>small{color:var(--muted)}.state-list{display:flex;gap:12px;margin-top:18px;font-size:.88rem}.state-list span{color:var(--muted)}.property-list{display:grid;gap:10px}.property{display:grid;grid-template-columns:100px 1fr;gap:18px;align-items:baseline;padding:14px 0;border-bottom:1px solid var(--border)}.property:last-child{border-bottom:0}.property p{margin-top:3px;color:var(--muted);font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:.8rem}.empty{padding:20px;border-radius:10px;background:var(--surface-soft);color:var(--muted)}.error-page{max-width:880px}.error-card{border-color:color-mix(in oklch,var(--danger) 28%,transparent);background:var(--danger-soft)}.error-card h2{margin-top:6px}.error-card pre{max-height:55vh;margin:22px 0 0;padding:18px;overflow:auto;border-radius:10px;background:var(--surface);color:var(--danger);font:13px/1.6 ui-monospace,SFMono-Regular,Menlo,monospace;white-space:pre-wrap}
@media(max-width:680px){main{width:min(100% - 20px,1180px);padding:36px 0 64px}.section-heading{align-items:start;flex-direction:column}section{padding:20px;border-radius:14px}.property{grid-template-columns:1fr;gap:5px}.edge-row{grid-template-columns:72px minmax(120px,2fr) 72px}.action-grid{grid-template-columns:1fr}}
@media(prefers-color-scheme:dark){:root{--bg:#101411;--surface:#171d19;--surface-soft:#1d251f;--text:#edf3ee;--muted:#9eaba2;--border:#2c352f;--accent:#75c99d;--accent-soft:#213c2e;--danger:#f09a91;--danger-soft:#321e1d;--shadow:0 1px 2px rgba(0,0,0,.25),0 10px 30px rgba(0,0,0,.2)}}
"#;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphNode {
    pub values: Vec<(String, String)>,
    pub marks: Vec<String>,
    pub deadlock: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphTransition {
    pub from: usize,
    pub to: usize,
    pub action: String,
    pub arguments: Vec<(String, String)>,
    pub marks: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateGraph {
    pub scenario: String,
    pub initial: Vec<usize>,
    pub nodes: Vec<GraphNode>,
    pub transitions: Vec<GraphTransition>,
    pub properties: Vec<(String, String)>,
}

#[cfg(test)]
mod dag_tests;

mod graph_json;
mod html_svg;
