use super::*;

pub(super) fn render_messages(out: &mut String, flows: &[MessageFlow]) {
    let mut by_state = BTreeMap::<&str, Vec<&MessageFlow>>::new();
    for flow in flows {
        by_state.entry(&flow.state).or_default().push(flow);
    }
    for (state, flows) in by_state {
        out.push_str(&format!("  through {state}\n"));
        let mut edges = Vec::new();
        let mut unread = Vec::new();
        let mut unsent = Vec::new();
        let mut property_readers = BTreeMap::new();
        for flow in &flows {
            let consumers = flow.consumers();
            property_readers.insert(flow.constructor.as_str(), flow.properties());
            if flow.producers.is_empty() {
                unsent.push(flow.constructor.as_str());
            }
            for producer in &flow.producers {
                if consumers.is_empty() {
                    unread.push((producer.as_str(), flow.constructor.as_str()));
                }
                for consumer in &consumers {
                    edges.push((producer.as_str(), flow.constructor.as_str(), *consumer));
                }
            }
        }
        if let Some(chain) = chain(&edges, &unread) {
            out.push_str(&format!("    {chain}\n"));
        } else {
            for (producer, constructor, consumer) in &edges {
                out.push_str(&format!("    {producer} ─{constructor}→ {consumer}\n"));
            }
            for (producer, constructor) in &unread {
                out.push_str(&format!("    {producer} ─{constructor}→\n"));
            }
        }
        for (_, constructor) in &unread {
            match property_readers.get(constructor).map(Vec::as_slice) {
                Some([]) | None => out.push_str(&format!(
                    "    {constructor} is not read by any action or property\n"
                )),
                Some([property]) => out.push_str(&format!(
                    "    {constructor} is read only by property {property}\n"
                )),
                Some(properties) => out.push_str(&format!(
                    "    {constructor} is read only by properties {}\n",
                    properties.join(", ")
                )),
            }
        }
        for constructor in unsent {
            out.push_str(&format!("    {constructor} is not sent by any action\n"));
        }
    }
}

pub(super) fn chain(edges: &[(&str, &str, &str)], unread: &[(&str, &str)]) -> Option<String> {
    if edges.is_empty() || unread.len() > 1 {
        return None;
    }
    let mut outgoing = BTreeMap::new();
    let mut incoming = BTreeMap::<&str, usize>::new();
    for (producer, constructor, consumer) in edges {
        if outgoing
            .insert(*producer, (*constructor, *consumer))
            .is_some()
        {
            return None;
        }
        *incoming.entry(consumer).or_default() += 1;
    }
    if incoming.values().any(|count| *count > 1) {
        return None;
    }
    let start = edges
        .iter()
        .map(|(producer, _, _)| *producer)
        .find(|producer| !incoming.contains_key(producer))?;
    let mut text = start.to_string();
    let mut current = start;
    let mut seen = BTreeSet::from([start]);
    while let Some((constructor, consumer)) = outgoing.get(current) {
        text.push_str(&format!(" ─{constructor}→ {consumer}"));
        if !seen.insert(*consumer) {
            return None;
        }
        current = consumer;
    }
    if seen.len() != outgoing.len() + 1 {
        return None;
    }
    if let Some((producer, constructor)) = unread.first() {
        if *producer != current {
            return None;
        }
        text.push_str(&format!(" ─{constructor}→"));
    }
    Some(text)
}
