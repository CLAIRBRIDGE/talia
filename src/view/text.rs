mod diagrams;
use diagrams::render_diagram;
mod cards;
use cards::render_actions;
mod messages;
use messages::render_messages;

use super::{
    ActionSummary, CardItem, CardWrite, Edge, FALLBACK_NOTE, MachineKind, MessageFlow, ModelView,
    PropertySummary, StateDiagram,
};
use crate::structure::DeltaGroup;
use std::collections::{BTreeMap, BTreeSet};

pub fn text(model: &ModelView, title: &str, full: bool) -> String {
    let mut out = format!("{title}\n");
    if !model.diagrams.is_empty() {
        out.push_str("\nState machines\n");
        if model
            .diagrams
            .iter()
            .any(|diagram| diagram.kind != MachineKind::Enum)
        {
            out.push_str(&format!("  {FALLBACK_NOTE}\n"));
        }
        let (unwritten, written): (Vec<_>, Vec<_>) = model
            .diagrams
            .iter()
            .partition(|diagram| diagram.unwritten() && !full);
        let (hidden, shown): (Vec<_>, Vec<_>) = written
            .into_iter()
            .partition(|diagram| diagram.trivial && !full);
        for diagram in shown {
            render_diagram(&mut out, diagram, &model.actions, full);
        }
        if !hidden.is_empty() {
            let names = hidden
                .iter()
                .map(|diagram| diagram.state.as_str())
                .collect::<Vec<_>>();
            out.push_str(&format!(
                "  {}: any → value only, hidden; --full shows {}\n",
                names.join(", "),
                if names.len() == 1 { "it" } else { "them" }
            ));
        }
        if !unwritten.is_empty() {
            let names = unwritten
                .iter()
                .map(|diagram| diagram.state.as_str())
                .collect::<Vec<_>>();
            out.push_str(&format!(
                "  Not written by any action: {}; --full shows {}\n",
                names.join(", "),
                if names.len() == 1 { "it" } else { "them" }
            ));
        }
    }
    if !model.actions.is_empty() {
        out.push_str("\nActions\n");
        render_actions(&mut out, &model.actions);
    }
    if !model.messages.is_empty() {
        out.push_str("\nMessage flow\n");
        render_messages(&mut out, &model.messages);
    }
    if !model.properties.is_empty() {
        out.push_str("\nProperties\n");
        render_properties(&mut out, &model.properties);
    }
    if let Some(graph) = &model.graph {
        render_graph(&mut out, graph);
    }
    out
}

fn render_graph(out: &mut String, graph: &crate::view::StateGraph) {
    let pairs: std::collections::BTreeSet<_> = graph
        .transitions
        .iter()
        .map(|edge| (edge.from, edge.to))
        .collect();
    out.push_str(&format!(
        "\nState graph, scenario {}: {} states, {} labelled transitions ({} distinct state pairs)\n",
        graph.scenario,
        graph.nodes.len(),
        graph.transitions.len(),
        pairs.len()
    ));
    for (name, kind) in &graph.properties {
        let meaning = if kind == "reach" {
            "marks witness states"
        } else {
            "marks violating states"
        };
        out.push_str(&format!("  {kind} {name}: {meaning}\n"));
    }
    let initial = graph.initial.iter().copied().collect::<BTreeSet<_>>();
    let mut properties = BTreeMap::new();
    for (name, kind) in &graph.properties {
        properties.entry(name.as_str()).or_insert(kind.as_str());
    }
    let mut outgoing = BTreeMap::<_, Vec<_>>::new();
    for edge in &graph.transitions {
        outgoing.entry(edge.from).or_default().push(edge);
    }
    for (id, node) in graph.nodes.iter().enumerate() {
        let mut notes = Vec::new();
        if initial.contains(&id) {
            notes.push("initial".to_string());
        }
        if node.deadlock {
            notes.push("deadlock".to_string());
        }
        for mark in &node.marks {
            let kind = properties.get(mark.as_str()).copied().unwrap_or("");
            notes.push(format!(
                "{} {mark}",
                if kind == "reach" {
                    "witnesses"
                } else {
                    "violates"
                }
            ));
        }
        let values = node
            .values
            .iter()
            .map(|(name, value)| format!("{name} = {value}"))
            .collect::<Vec<_>>()
            .join(", ");
        let notes = if notes.is_empty() {
            String::new()
        } else {
            format!("    [{}]", notes.join("; "))
        };
        out.push_str(&format!("  s{id}: {values}{notes}\n"));
        for edge in outgoing.get(&id).into_iter().flatten() {
            let arguments = if edge.arguments.is_empty() {
                String::new()
            } else {
                format!(
                    "({})",
                    edge.arguments
                        .iter()
                        .map(|(name, value)| format!("{name} = {value}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            out.push_str(&format!(
                "      ──{}{arguments}──▶ s{}\n",
                edge.action, edge.to
            ));
            if !edge.marks.is_empty() {
                out.push_str(&format!("         violates {}\n", edge.marks.join(", ")));
            }
        }
    }
}

fn write_root(write: &str) -> &str {
    write.split(['[', '\'', ' ']).next().unwrap_or(write)
}

struct Branch {
    label: Option<String>,
    target: String,
    delta: Vec<DeltaGroup>,
}

const LABEL: usize = 8;
const LINE_LIMIT: usize = 100;
const WRAPPED_ARGUMENTS: usize = 6;

enum Row {
    Rows(&'static str, Vec<Line>),
    Branch(String, Vec<Row>),
}

struct Line {
    lead: String,
    value: String,
    suffix: String,
    base: usize,
}

impl Line {
    fn plain(value: &str) -> Self {
        Line {
            lead: String::new(),
            value: value.to_string(),
            suffix: String::new(),
            base: 0,
        }
    }
}

fn fit(line: &str) -> String {
    if width(line) <= LINE_LIMIT {
        return line.to_string();
    }
    let mut cut = line.chars().take(LINE_LIMIT - 1).collect::<String>();
    cut.push('…');
    cut
}

fn render_properties(out: &mut String, properties: &[PropertySummary]) {
    let name_width = properties
        .iter()
        .map(|property| width(&format!("{} {}", property.kind, property.name)))
        .max()
        .unwrap_or(0);
    for property in properties {
        let name = format!("{} {}", property.kind, property.name);
        let reads = if property.variables.is_empty() {
            "reads no state".into()
        } else {
            format!("reads {}", property.variables.join(", "))
        };
        out.push_str(&format!(
            "  {name}{}    {reads}\n",
            " ".repeat(name_width - width(&name))
        ));
    }
}

fn width(text: &str) -> usize {
    text.chars().count()
}
