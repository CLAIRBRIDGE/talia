use super::*;

pub(super) fn render_diagram(
    out: &mut String,
    diagram: &StateDiagram,
    actions: &[ActionSummary],
    full: bool,
) {
    let mut header = format!("  {}", diagram.state);
    if diagram.map {
        header.push_str(&format!("[{}]", diagram.domain.as_deref().unwrap_or("key")));
    }
    header.push_str(&format!(": {}", diagram.enum_name));
    let mut notes = Vec::new();
    if diagram.map {
        let keys = &diagram.instances;
        if keys.generic {
            notes.push("one machine per key".to_string());
        } else {
            let mut list = keys.keys.join(", ");
            if keys.total > keys.keys.len() {
                list.push_str(&format!(", … ({} keys)", keys.total));
            }
            notes.push(format!("one machine, same for {list}"));
        }
    }
    if !diagram.initial.is_empty() {
        notes.push(format!("initial {}", diagram.initial.join(", ")));
    }
    out.push_str(&header);
    if !notes.is_empty() {
        out.push_str("    ");
        out.push_str(&notes.join(" · "));
    }
    out.push('\n');

    let writes_state = |edge: &Edge| {
        edge.delta.iter().any(|group| {
            group
                .writes
                .iter()
                .any(|write| write_root(write) == diagram.state)
        })
    };
    let mut unchanged = BTreeSet::new();
    let mut groups = BTreeMap::<(String, String), Vec<&Edge>>::new();
    for edge in &diagram.edges {
        if edge.preserves && !writes_state(edge) {
            unchanged.insert(edge.action.clone());
            continue;
        }
        groups
            .entry((edge.from.clone(), edge.action.clone()))
            .or_default()
            .push(edge);
    }
    let mut ordered = groups.into_iter().collect::<Vec<_>>();
    let mut ranks = BTreeMap::new();
    for (rank, variant) in diagram.variants.iter().enumerate() {
        ranks.entry(variant.as_str()).or_insert(rank);
    }
    let rank = |state: &str| ranks.get(state).copied().unwrap_or(usize::MAX);
    let mut action_orders = BTreeMap::new();
    for action in actions {
        action_orders
            .entry(action.name.as_str())
            .or_insert_with(|| {
                let mut order = BTreeMap::new();
                for (rank, edge) in action.edges.iter().enumerate() {
                    order.entry(edge.condition.clone()).or_insert(rank);
                }
                order
            });
    }
    ordered.sort_by_key(|((from, action), _)| (rank(from), from.clone(), action.clone()));
    for ((from, action), edges) in ordered {
        let order = action_orders.get(action.as_str());
        let mut branch_index = BTreeMap::new();
        let mut branches = Vec::<Branch>::new();
        for edge in edges {
            let label = edge.condition.clone().or_else(|| edge.qualifier.clone());
            let own = state_delta(&edge.delta, &diagram.state);
            let target = if edge.preserves || edge.to == "unchanged" {
                "unchanged".to_string()
            } else if edge.to == "computed" {
                short_value(&own).unwrap_or_else(|| "(computed)".into())
            } else {
                edge.to.clone()
            };
            let delta = if full { edge.delta.clone() } else { own };
            let key = (label.clone(), delta.clone());
            let existing = branch_index.get(&key).copied();
            match existing.map(|index: usize| &mut branches[index]) {
                Some(branch) => {
                    if !branch.target.split(" or ").any(|known| known == target) {
                        branch.target.push_str(" or ");
                        branch.target.push_str(&target);
                    }
                }
                None => {
                    branch_index.insert(key, branches.len());
                    branches.push(Branch {
                        label,
                        target,
                        delta,
                    });
                }
            }
        }
        branches.sort_by_key(|branch| {
            order
                .and_then(|order| order.get(&branch.label))
                .copied()
                .unwrap_or(usize::MAX)
        });
        render_tree(
            out,
            "    ",
            &format!("{from} ──{action}──"),
            &branches,
            true,
        );
    }
    unchanged.retain(|action| {
        !diagram
            .edges
            .iter()
            .any(|edge| &edge.action == action && !(edge.preserves && !writes_state(edge)))
    });
    if !unchanged.is_empty() {
        out.push_str(&format!(
            "    unchanged by {}\n",
            unchanged.into_iter().collect::<Vec<_>>().join(", ")
        ));
    }
}

pub(super) fn state_delta(delta: &[DeltaGroup], state: &str) -> Vec<DeltaGroup> {
    delta
        .iter()
        .filter_map(|group| {
            let (assignments, items): (Vec<_>, Vec<_>) = group
                .writes
                .iter()
                .zip(&group.assignments)
                .zip(&group.items)
                .filter(|((write, _), _)| write_root(write) == state)
                .map(|((_, assignment), item)| (assignment.clone(), item.clone()))
                .unzip();
            (!assignments.is_empty()).then(|| DeltaGroup {
                via: group.via.clone(),
                writes: assignments.clone(),
                assignments,
                items,
            })
        })
        .collect()
}

pub(super) fn short_value(delta: &[DeltaGroup]) -> Option<String> {
    let [group] = delta else { return None };
    let [assignment] = group.writes.as_slice() else {
        return None;
    };
    if assignment.contains(" if ") {
        return None;
    }
    let (_, value) = assignment.split_once(" = ")?;
    (width(value) <= 24).then(|| value.to_string())
}

pub(super) fn render_tree(
    out: &mut String,
    indent: &str,
    head: &str,
    branches: &[Branch],
    arrows: bool,
) {
    let labels = branches
        .iter()
        .map(|branch| {
            branch
                .label
                .as_ref()
                .map(|label| format!("[{label}]"))
                .unwrap_or_default()
        })
        .collect::<Vec<_>>();
    let label_width = labels.iter().map(|label| width(label)).max().unwrap_or(0);
    let target_width = branches
        .iter()
        .map(|branch| width(&branch.target))
        .max()
        .unwrap_or(0);
    let head_width = width(head);
    let single = branches.len() == 1;
    for (index, (branch, label)) in branches.iter().zip(&labels).enumerate() {
        let last = index + 1 == branches.len();
        let mut line = String::from(indent);
        if index == 0 {
            line.push_str(head);
        } else {
            line.push_str(&" ".repeat(head_width));
        }
        let bare = single && label_width == 0;
        let joint = match (single, index == 0, last) {
            (true, _, _) => "─",
            (false, true, _) => "┬",
            (false, false, true) => "└",
            (false, false, false) => "├",
        };
        if !bare {
            line.push_str(joint);
        }
        if label_width > 0 {
            line.push('─');
            line.push_str(label);
            let fill = if arrows { "─" } else { " " };
            line.push_str(&fill.repeat(label_width - width(label)));
        }
        if arrows {
            line.push_str(if bare { "▶ " } else { "─▶ " });
            line.push_str(&branch.target);
            line.push_str(&" ".repeat(target_width - width(&branch.target)));
        }
        let delta = delta_lines(&branch.delta);
        let column = width(&line) + 4;
        let rail = if last || single { " " } else { "│" };
        for (row, text) in delta.iter().enumerate() {
            if row == 0 {
                line.push_str("    ");
                line.push_str(text);
                out.push_str(line.trim_end());
            } else {
                let mut continuation = String::from(indent);
                continuation.push_str(&" ".repeat(head_width));
                continuation.push_str(rail);
                continuation.push_str(&" ".repeat(column - width(&continuation)));
                continuation.push_str(text);
                out.push_str(continuation.trim_end());
            }
            out.push('\n');
        }
        if delta.is_empty() {
            out.push_str(line.trim_end());
            out.push('\n');
        }
    }
}

pub(super) fn delta_lines(delta: &[DeltaGroup]) -> Vec<String> {
    if delta.is_empty() {
        return vec!["Δ (no writes)".into()];
    }
    let mut lines = Vec::new();
    for group in delta {
        let via = group
            .via
            .as_ref()
            .map(|name| format!("  via {name}"))
            .unwrap_or_default();
        let (conditional, plain): (Vec<_>, Vec<_>) =
            group.writes.iter().partition(|write| write.contains(" = "));
        if !plain.is_empty() {
            lines.push(format!(
                "Δ {}{via}",
                plain
                    .iter()
                    .map(|write| write.as_str())
                    .collect::<Vec<_>>()
                    .join(" ")
            ));
        }
        for write in conditional {
            lines.push(format!("Δ {}{via}", write.replacen(" if ", "  if ", 1)));
        }
    }
    lines
}
