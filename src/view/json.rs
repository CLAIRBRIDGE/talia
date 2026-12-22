use super::*;

pub fn json(model: &ModelView, files: &[String]) -> String {
    use serde_json::{Value, json};
    let instances = |display: &InstanceDisplay| json!({"keys": display.keys, "total": display.total, "generic": display.generic});
    let writes = |items: Vec<&Write>| {
        items
            .into_iter()
            .map(|write| serde_json::to_value(write).expect("writes are JSON serializable"))
            .collect::<Vec<_>>()
    };
    let machines = model
        .diagrams
        .iter()
        .map(|diagram| {
            let mut nodes = Vec::new();
            if diagram.edges.iter().any(|edge| edge.from == "any") {
                nodes.push(json!({
                    "name": "any", "kind": "any", "initial": false, "source": diagram.node_source,
                }));
            }
            nodes.extend(diagram.variants.iter().map(|name| {
                json!({
                    "name": name,
                    "kind": "variant",
                    "initial": diagram.initial.contains(name),
                    "source": diagram.node_source,
                })
            }));
            let edges = diagram
                .edges
                .iter()
                .map(|edge| {
                    let all = edge
                        .delta
                        .iter()
                        .flat_map(|group| &group.items)
                        .collect::<Vec<_>>();
                    let own = all
                        .iter()
                        .copied()
                        .filter(|write| writes_state(&write.target, &diagram.state))
                        .collect::<Vec<_>>();
                    let to = if diagram.variants.contains(&edge.to) {
                        json!({"kind": "state", "name": edge.to})
                    } else {
                        let value = match (edge.preserves, own.as_slice()) {
                            (false, [write]) => Some(&write.value.source),
                            _ => None,
                        };
                        json!({"kind": "any", "source": value})
                    };
                    let condition = edge.condition.as_ref().map(|text| {
                        json!({
                            "source": text,
                            "span": edge.condition_span.as_ref().unwrap_or(&edge.source),
                        })
                    });
                    json!({
                        "action": edge.action,
                        "from": edge.from,
                        "to": to,
                        "preserves": edge.preserves,
                        "qualifier": edge.qualifier,
                        "condition": condition,
                        "delta": writes(own),
                        "delta_full": writes(all),
                        "source": edge.source,
                    })
                })
                .collect::<Vec<_>>();
            json!({
                "state": diagram.state,
                "kind": diagram.kind.name(),
                "enum": diagram.enum_name,
                "source": diagram.source,
                "map": diagram.map,
                "domain": diagram.domain,
                "instances": instances(&diagram.instances),
                "scenario_instances": diagram
                    .scenario_instances
                    .iter()
                    .map(|scenario| json!({
                        "scenario": scenario.scenario,
                        "instances": instances(&scenario.display),
                    }))
                    .collect::<Vec<_>>(),
                "trivial": diagram.trivial,
                "nodes": nodes,
                "edges": edges,
                "unchanged_by": diagram
                    .unchanged_by()
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
            })
        })
        .collect::<Vec<_>>();
    let actions = model
        .actions
        .iter()
        .map(|action| {
            json!({
                "name": action.name,
                "parameters": action
                    .parameters
                    .iter()
                    .zip(&action.parameter_types)
                    .map(|(name, ty)| json!({"name": name, "type": ty}))
                    .collect::<Vec<_>>(),
                "env": action.env,
                "reads": action
                    .reads
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
                "writes": action
                    .writes
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
                "card": card_json(&action.card),
                "source": action.source,
            })
        })
        .collect::<Vec<_>>();
    let flow = model
        .messages
        .iter()
        .map(|flow| {
            json!({
                "through": flow.state,
                "message": flow.constructor,
                "sent_by": flow
                    .producers
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
                "read_by": flow
                    .readers
                    .iter()
                    .map(|reader| json!({
                        "kind": reader.kind,
                        "name": reader.name,
                        "how": reader.how,
                    }))
                    .collect::<Vec<_>>(),
            })
        })
        .collect::<Vec<_>>();
    let wire: Value = json!({
        "format": "talia-view-v1",
        "files": files,
        "scenario": model.scenario,
        "state": model
            .states
            .iter()
            .map(|state| json!({
                "name": state.name,
                "type": state.type_text,
                "domain": state.domain,
                "source": state.source,
            }))
            .collect::<Vec<_>>(),
        "machines": machines,
        "actions": actions,
        "flow": flow,
        "properties": model
            .properties
            .iter()
            .map(|property| {
                let mut value = json!({
                    "kind": property.kind,
                    "name": property.name,
                    "reads": property
                        .variables
                        .iter()
                        .map(String::as_str)
                        .collect::<Vec<_>>(),
                    "source": property.source,
                    "body": property.body,
                });
                if property.kind == "temporal" {
                    value["parts"] = property
                        .parts
                        .iter()
                        .map(|part| json!({"operator": part.operator, "body": part.body}))
                        .collect();
                }
                value
            })
            .collect::<Vec<_>>(),
    });
    serde_json::to_string(&super::graph_json::Wire { base: &wire, model })
        .expect("model views are JSON serializable")
}

pub(super) fn card_json(items: &[CardItem]) -> Vec<serde_json::Value> {
    use serde_json::json;
    items
        .iter()
        .map(|item| match item {
            CardItem::Takes(takes) => json!({
                "kind": "takes",
                "pattern": takes.pattern,
                "binder": takes.binder,
                "from": takes.from,
            }),
            CardItem::Let(name, value) => json!({"kind": "let", "name": name, "value": value}),
            CardItem::Requires(condition) => json!({"kind": "requires", "condition": condition}),
            CardItem::Runs(call) => json!({"kind": "runs", "call": call}),
            CardItem::Write(write) => {
                let mut value = serde_json::to_value(&write.write).expect("writes serialize");
                value["kind"] = json!("write");
                value
            }
            CardItem::Branch(label, items) => {
                json!({"kind": "branch", "label": label, "items": card_json(items)})
            }
        })
        .collect()
}
