use serde_json::{Value, json};

use super::route::{End, Routed, route};
use super::{Kind, VERSION};

pub fn record(input: &str) -> String {
    let Some(r) = route(input) else {
        return json!({
            "format": "talia-layout-record",
            "version": VERSION,
            "states": 0,
            "initial": [],
            "arrows": [],
            "dropped": 0,
            "items": [],
            "slots": [],
            "crossings": 0,
            "exact": false,
            "size": [0, 0],
            "nodes": [],
            "lanes": 0,
            "unrepaired": 0,
            "repair_rounds": 0,
            "band_empty": 0,
            "rings": 0,
            "label_squeezed": 0,
            "knobs": knobs(&super::KNOBS),
            "down": super::parse(input).down,
            "kinds": [],
        })
        .to_string();
    };
    record_of(&r).to_string()
}

fn knobs(k: &super::Knobs) -> Value {
    json!({
        "rows": k.rows, "port": k.port, "label": k.label, "state": k.state, "wrap": k.wrap,
        "lane": k.lane, "track": k.track, "corner": k.corner, "weight": k.weight,
    })
}

fn end(e: &End, down: bool) -> Value {
    json!({"side": e.side.letter(down), "state": e.state, "slot": e.slot})
}

fn record_of(r: &Routed) -> Value {
    let l = &r.laid;
    let items: Vec<Value> = l
        .plan
        .items
        .iter()
        .map(|item| match item.kind {
            Kind::Node(i) => json!({"kind": "state", "state": i}),
            Kind::Pass => json!({"kind": "pass"}),
            Kind::Label(k) => {
                json!({"kind": "label", "arrow": r.forward.get(k).copied().unwrap_or(k)})
            }
        })
        .collect();
    let mut chain_of: Vec<Vec<usize>> = vec![Vec::new(); r.graph.edges.len()];
    for (k, &orig) in r.forward.iter().enumerate() {
        if let Some(ch) = l.plan.chains.get(k) {
            chain_of[orig] = ch.clone();
        }
    }
    let arrows: Vec<Value> = r
        .graph
        .edges
        .iter()
        .enumerate()
        .map(|(k, edge)| {
            let a = r.arrows.get(k).and_then(|a| a.as_ref());
            json!({
                "from": edge.from,
                "to": edge.to,
                "reversed": r.reversed.get(k).copied().unwrap_or(false),
                "items": chain_of[k],
                "return": a.is_some_and(|a| a.back),
                "loop": a.is_some_and(|a| a.self_loop),
                "lane": a.map_or(0, |a| a.lane),
                "points": a.map_or(Vec::new(), |a| a.points.iter().map(|&(x, y)| [x, y]).collect()),
                "out": a.map(|a| end(&a.out, r.down)),
                "in": a.map(|a| end(&a.into, r.down)),
                "tracks": a.map_or(Vec::new(), |a| a.tracks.iter().map(|&(s, t)| json!([s, t])).collect()),
                "label": a.and_then(|a| a.label),
                "changes": a.map_or(0, |a| a.changes),
                "least": a.map_or(0, |a| a.least),
            })
        })
        .collect();
    let initial: Vec<usize> = (0..r.graph.nodes.len())
        .filter(|&i| r.graph.nodes[i].initial)
        .collect();
    json!({
        "format": "talia-layout-record",
        "version": VERSION,
        "states": r.graph.nodes.len(),
        "initial": initial,
        "arrows": arrows,
        "dropped": r.graph.dropped,
        "items": items,
        "slots": l.chosen.slots,
        "crossings": l.chosen.crossings,
        "exact": l.chosen.exact,
        "size": [r.size.0, r.size.1],
        "nodes": r.nodes,
        "dot": r.dot.map(|(x, y)| [x, y]),
        "start": r.start.as_ref().map(|s| s.iter().map(|&(x, y)| [x, y]).collect::<Vec<_>>()),
        "lanes": r.lanes,
        "unrepaired": r.unrepaired,
        "repair_rounds": r.repair_rounds,
        "band_empty": r.band_empty,
        "rings": r.rings,
        "label_squeezed": r.label_squeezed,
        "knobs": knobs(&r.knobs),
        "down": r.down,
        "kinds": r.graph.nodes.iter().map(|n| if n.dot { "dot" } else if n.border { "frame" } else { "state" }).collect::<Vec<_>>(),
    })
}
