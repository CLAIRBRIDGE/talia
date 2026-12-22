use super::html::{edge_label, escape, escape_attr, source_href};
use super::*;

struct GroupedArc {
    from: String,
    to: String,
    preserves: bool,
    label: String,
    title: String,
}

fn group_diagram_edges(edges: &[Edge]) -> Vec<GroupedArc> {
    let mut order: Vec<(String, String)> = Vec::new();
    let mut groups: BTreeMap<(String, String), Vec<&Edge>> = BTreeMap::new();
    for edge in edges {
        let to = if edge.to == "unchanged" {
            edge.from.clone()
        } else {
            edge.to.clone()
        };
        let key = (edge.from.clone(), to);
        if !groups.contains_key(&key) {
            order.push(key.clone());
        }
        groups.entry(key).or_default().push(edge);
    }
    order
        .into_iter()
        .map(|key| {
            let group = &groups[&key];
            let preserves = group.iter().all(|edge| edge.preserves);
            let title = group
                .iter()
                .map(|edge| edge_label(edge))
                .collect::<Vec<_>>()
                .join("; ");
            let label = if group.len() == 1 {
                edge_label(group[0])
            } else {
                let mut actions: Vec<&str> = Vec::new();
                for edge in group {
                    if !actions.contains(&edge.action.as_str()) {
                        actions.push(edge.action.as_str());
                    }
                }
                if actions.len() == 1 {
                    format!("{} (×{})", actions[0], group.len())
                } else if actions.len() == 2 && actions[0].len() + actions[1].len() <= 24 {
                    format!("{}, {}", actions[0], actions[1])
                } else {
                    format!("{} (+{})", actions[0], actions.len() - 1)
                }
            };
            GroupedArc {
                from: key.0,
                to: key.1,
                preserves,
                label,
                title,
            }
        })
        .collect()
}

#[derive(Clone, Copy)]
struct LabelBox {
    x0: f64,
    y0: f64,
    x1: f64,
    y1: f64,
}

impl LabelBox {
    fn centered(cx: f64, baseline_y: f64, text: &str) -> Self {
        let half_w = (text.chars().count() as f64 * 7.2 + 12.0) * 0.5;
        Self {
            x0: cx - half_w,
            y0: baseline_y - 13.0,
            x1: cx + half_w,
            y1: baseline_y + 5.0,
        }
    }

    fn overlaps(self, other: Self) -> bool {
        self.x0 - 6.0 < other.x1
            && other.x0 < self.x1 + 6.0
            && self.y0 - 4.0 < other.y1
            && other.y0 < self.y1 + 4.0
    }
}

enum PlacedArc {
    SelfLoop {
        x: f64,
        lift: f64,
        label_y: f64,
        preserves: bool,
        label: String,
        title: String,
    },
    Curve {
        start_x: f64,
        start_y: f64,
        ctrl_x: f64,
        ctrl_y: f64,
        end_x: f64,
        end_y: f64,
        label_x: f64,
        label_y: f64,
        preserves: bool,
        label: String,
        title: String,
    },
}

pub(super) fn diagram_svg(diagram: &StateDiagram, label: &str) -> String {
    let uses_any = diagram.edges.iter().any(|edge| edge.from == "any");
    let uses_computed = diagram.edges.iter().any(|edge| edge.to == "computed");
    let mut nodes = vec![];
    if uses_any {
        nodes.push(("any".to_string(), false, true));
    }
    nodes.extend(
        diagram
            .variants
            .iter()
            .map(|variant| (variant.clone(), diagram.initial.contains(variant), false)),
    );
    if uses_computed {
        nodes.push(("computed".to_string(), false, true));
    }
    let spacing = 190usize;
    let positions: BTreeMap<_, _> = nodes
        .iter()
        .enumerate()
        .map(|(index, (name, _, _))| (name.clone(), 90 + index * spacing))
        .collect();

    let grouped = group_diagram_edges(&diagram.edges);
    let mut self_loops = Vec::new();
    let mut forward = Vec::new();
    let mut backward = Vec::new();
    for arc in grouped {
        let Some(&from_x) = positions.get(&arc.from) else {
            continue;
        };
        if arc.from == arc.to {
            self_loops.push((from_x, arc));
        } else if let Some(&to_x) = positions.get(&arc.to) {
            if from_x < to_x {
                forward.push((to_x - from_x, from_x, to_x, arc));
            } else {
                backward.push((from_x - to_x, from_x, to_x, arc));
            }
        }
    }
    forward.sort_by_key(|(span, from_x, to_x, _)| (*span, *from_x, *to_x));
    backward.sort_by_key(|(span, from_x, to_x, _)| (*span, *from_x, *to_x));

    let mut placed_labels: Vec<LabelBox> = nodes
        .iter()
        .map(|(name, _, _)| {
            let x = positions[name] as f64;
            LabelBox {
                x0: x - 64.0,
                y0: -64.0,
                x1: x + 64.0,
                y1: 64.0,
            }
        })
        .collect();
    let mut arcs: Vec<PlacedArc> = Vec::new();
    let mut min_x = 0.0f64;
    let mut max_x = ((nodes.len().saturating_sub(1) * spacing + 180).max(360)) as f64;
    let mut min_y = -70.0f64;
    let mut max_y = 70.0f64;

    for (from_x, arc) in self_loops {
        let fx = from_x as f64;
        let mut lift = 46.0f64;
        let (label_y, rect) = loop {
            let apex_y = -48.0 - 0.75 * lift;
            let ly = apex_y - 8.0;
            let rect = LabelBox::centered(fx, ly, &arc.label);
            if !placed_labels.iter().any(|other| rect.overlaps(*other)) {
                break (ly, rect);
            }
            lift += 22.0;
        };
        placed_labels.push(rect);
        min_x = min_x.min(rect.x0 - 12.0);
        max_x = max_x.max(rect.x1 + 12.0);
        min_y = min_y.min(rect.y0 - 8.0).min(-48.0 - 0.75 * lift - 6.0);
        arcs.push(PlacedArc::SelfLoop {
            x: fx,
            lift,
            label_y,
            preserves: arc.preserves,
            label: arc.label,
            title: arc.title,
        });
    }

    for (span, from_x, to_x, arc) in forward {
        let fx = from_x as f64;
        let tx = to_x as f64;
        let start_x = fx + 28.0;
        let end_x = tx - 28.0;
        let start_y = -46.0;
        let mid_x = (fx + tx) * 0.5;
        let hops = (span / spacing).saturating_sub(1) as f64;
        let mut arch = 32.0 + hops * 24.0;
        let (ctrl_y, label_y, rect) = loop {
            let apex_y = start_y - arch;
            let ly = apex_y - 7.0;
            let rect = LabelBox::centered(mid_x, ly, &arc.label);
            if !placed_labels.iter().any(|other| rect.overlaps(*other)) {
                break (start_y - 2.0 * arch, ly, rect);
            }
            arch += 24.0;
        };
        placed_labels.push(rect);
        min_x = min_x.min(rect.x0 - 12.0);
        max_x = max_x.max(rect.x1 + 12.0);
        min_y = min_y.min(rect.y0 - 8.0).min(start_y - arch - 6.0);
        arcs.push(PlacedArc::Curve {
            start_x,
            start_y,
            ctrl_x: mid_x,
            ctrl_y,
            end_x,
            end_y: start_y,
            label_x: mid_x,
            label_y,
            preserves: arc.preserves,
            label: arc.label,
            title: arc.title,
        });
    }

    for (span, from_x, to_x, arc) in backward {
        let fx = from_x as f64;
        let tx = to_x as f64;
        let start_x = fx - 28.0;
        let end_x = tx + 28.0;
        let start_y = 46.0;
        let mid_x = (fx + tx) * 0.5;
        let hops = (span / spacing).saturating_sub(1) as f64;
        let mut arch = 32.0 + hops * 24.0;
        let (ctrl_y, label_y, rect) = loop {
            let apex_y = start_y + arch;
            let ly = apex_y + 16.0;
            let rect = LabelBox::centered(mid_x, ly, &arc.label);
            if !placed_labels.iter().any(|other| rect.overlaps(*other)) {
                break (start_y + 2.0 * arch, ly, rect);
            }
            arch += 24.0;
        };
        placed_labels.push(rect);
        min_x = min_x.min(rect.x0 - 12.0);
        max_x = max_x.max(rect.x1 + 12.0);
        max_y = max_y.max(rect.y1 + 8.0).max(start_y + arch + 6.0);
        arcs.push(PlacedArc::Curve {
            start_x,
            start_y,
            ctrl_x: mid_x,
            ctrl_y,
            end_x,
            end_y: start_y,
            label_x: mid_x,
            label_y,
            preserves: arc.preserves,
            label: arc.label,
            title: arc.title,
        });
    }

    let shift_x = (-min_x).max(0.0);
    let cy = (-min_y).max(74.0) + 16.0;
    let width = ((max_x + shift_x).ceil() as usize).max(360);
    let height = ((cy + max_y.max(74.0) + 16.0).ceil() as usize).max(210);
    let marker = escape_attr(label);
    let style_attr = if width > 620 {
        format!(" style=\"min-width:{width}px\"")
    } else {
        String::new()
    };
    let mut svg = format!(
        "<div class=diagram-scroll><svg viewBox=\"0 0 {width} {height}\"{style_attr} role=img aria-label=\"State diagram for {}\"><title>State diagram for {}</title><defs><marker id=\"arrow-{marker}\" viewBox=\"0 0 10 10\" refX=\"8\" refY=\"5\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto-start-reverse\"><path d=\"M 0 0 L 10 5 L 0 10 z\"/></marker></defs>",
        escape_attr(label),
        escape(label),
    );
    for arc in &arcs {
        match arc {
            PlacedArc::SelfLoop {
                x,
                lift,
                label_y,
                preserves,
                label: text,
                title,
            } => {
                let class = if *preserves { "edge dashed" } else { "edge" };
                let ax = x + shift_x;
                let y0 = cy - 48.0;
                let top = y0 - lift;
                let ly = cy + label_y;
                svg.push_str(&format!(
                    "<g><title>{}</title><path class=\"{class}\" d=\"M {:.1} {:.1} C {:.1} {:.1}, {:.1} {:.1}, {:.1} {:.1}\" marker-end=\"url(#arrow-{marker})\"/><text class=edge-label x=\"{:.1}\" y=\"{:.1}\">{}</text></g>",
                    escape(title),
                    ax - 22.0,
                    y0,
                    ax - 30.0,
                    top,
                    ax + 30.0,
                    top,
                    ax + 22.0,
                    y0,
                    ax,
                    ly,
                    escape(text),
                ));
            }
            PlacedArc::Curve {
                start_x,
                start_y,
                ctrl_x,
                ctrl_y,
                end_x,
                end_y,
                label_x,
                label_y,
                preserves,
                label: text,
                title,
            } => {
                let class = if *preserves { "edge dashed" } else { "edge" };
                svg.push_str(&format!(
                    "<g><title>{}</title><path class=\"{class}\" d=\"M {:.1} {:.1} Q {:.1} {:.1} {:.1} {:.1}\" marker-end=\"url(#arrow-{marker})\"/><text class=edge-label x=\"{:.1}\" y=\"{:.1}\">{}</text></g>",
                    escape(title),
                    start_x + shift_x,
                    cy + start_y,
                    ctrl_x + shift_x,
                    cy + ctrl_y,
                    end_x + shift_x,
                    cy + end_y,
                    label_x + shift_x,
                    cy + label_y,
                    escape(text),
                ));
            }
        }
    }
    for (name, initial, meta) in nodes {
        let x = positions[&name] as f64 + shift_x;
        let class = if meta { "node meta" } else { "node" };
        svg.push_str(&format!(
            "<a class=node-source href=\"{}\" aria-label=\"{} at {}:{}\">",
            escape(&source_href(&diagram.node_source)),
            escape_attr(&name),
            escape_attr(&diagram.node_source.file),
            diagram.node_source.line
        ));
        if initial {
            svg.push_str(&format!(
                "<circle class=initial cx=\"{x:.1}\" cy=\"{cy:.1}\" r=\"63\"/>"
            ));
        }
        svg.push_str(&format!(
            "<circle class=\"{class}\" cx=\"{x:.1}\" cy=\"{cy:.1}\" r=\"54\"/><text class=node-label x=\"{x:.1}\" y=\"{:.1}\">{}</text>",
            cy + 5.0,
            escape(&name)
        ));
        svg.push_str("</a>");
    }
    svg.push_str("</svg></div>");
    svg
}
