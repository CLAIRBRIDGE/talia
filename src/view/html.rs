use super::*;

pub fn render(model: &ModelView, title: &str, sources: &[String], watch: bool) -> String {
    let mut body = String::new();
    body.push_str("<main><header><h1>");
    body.push_str(&escape(title));
    body.push_str(
        "</h1><p class=lede>Talia static view: the structure read from the source. No model checker was run.</p>",
    );
    render_sources(&mut body, sources);
    if watch {
        body.push_str(
            "<p class=status>Watching source files. The page refreshes every second.</p>",
        );
    }
    body.push_str("</header>");

    if model.diagrams.is_empty() {
        body.push_str("<section><div class=section-heading><div><h2>Action data flow</h2></div><p>No enum-typed state was inferred, so actions are shown by the state they read and write.</p></div>");
        render_actions(&mut body, &model.actions);
        body.push_str("<div class=state-list><strong>State variables</strong><span>");
        body.push_str(&escape(&join_or_none(&model.state_variables)));
        body.push_str("</span></div></section>");
    } else {
        if model
            .diagrams
            .iter()
            .any(|diagram| diagram.kind != MachineKind::Enum)
        {
            body.push_str("<p class=lede>");
            body.push_str(&escape(FALLBACK_NOTE));
            body.push_str("</p>");
        }
        let (unwritten, written): (Vec<_>, Vec<_>) = model
            .diagrams
            .iter()
            .partition(|diagram| diagram.unwritten());
        for diagram in written {
            render_diagram(&mut body, diagram);
        }
        if !unwritten.is_empty() {
            body.push_str("<p class=lede>Not written by any action: ");
            body.push_str(&escape(
                &unwritten
                    .iter()
                    .map(|diagram| diagram.state.as_str())
                    .collect::<Vec<_>>()
                    .join(", "),
            ));
            body.push_str(".</p>");
        }
        body.push_str("<section><div class=section-heading><div><h2>Action reads and writes</h2></div><p>Reads include guards and next-value expressions after checked helper and local expansion.</p></div>");
        render_actions(&mut body, &model.actions);
        body.push_str("</section>");
    }

    body.push_str("<section><div class=section-heading><div><h2>Properties</h2></div><p>State variables mentioned by invariants, reach properties, and temporal properties.</p></div>");
    if model.properties.is_empty() {
        body.push_str("<p class=empty>No invariants, reach properties, or temporal properties are declared.</p>");
    } else {
        body.push_str("<div class=property-list>");
        for property in &model.properties {
            body.push_str("<article class=property><span class=kind>");
            body.push_str(&escape(&property.kind));
            body.push_str("</span><div><h3>");
            body.push_str(&escape(&property.name));
            body.push_str("</h3><p>");
            body.push_str(&escape(&join_or_none(&property.variables)));
            body.push_str("</p></div></article>");
        }
        body.push_str("</div>");
    }
    body.push_str("</section></main>");
    body.push_str("<script type=application/json id=talia-view>");
    body.push_str(&json(model, sources).replace("</", "<\\/"));
    body.push_str("</script>");
    page(title, watch, &body)
}

pub fn render_error(title: &str, sources: &[String], error: &str, watch: bool) -> String {
    let mut body = String::new();
    body.push_str("<main class=error-page><header><h1>");
    body.push_str(&escape(title));
    body.push_str("</h1>");
    render_sources(&mut body, sources);
    body.push_str("</header><section class=error-card><h2>Source error: the diagram could not be regenerated</h2><pre>");
    body.push_str(&escape(error));
    body.push_str("</pre>");
    if watch {
        body.push_str("<p class=status>Still watching. Save a valid model to retry.</p>");
    }
    body.push_str("</section></main>");
    page(title, watch, &body)
}

pub(super) fn render_sources(output: &mut String, sources: &[String]) {
    if sources.is_empty() {
        return;
    }
    output.push_str("<details class=sources><summary>");
    output.push_str(&format!(
        "{} source file{}",
        sources.len(),
        if sources.len() == 1 { "" } else { "s" }
    ));
    output.push_str("</summary><ul>");
    for source in sources {
        output.push_str("<li>");
        output.push_str(&escape(source));
        output.push_str("</li>");
    }
    output.push_str("</ul></details>");
}

pub(super) fn render_diagram(output: &mut String, diagram: &StateDiagram) {
    if !diagram.map {
        render_diagram_lane(output, diagram, None, None);
        return;
    }
    if diagram.instances.generic {
        render_diagram_lane(
            output,
            diagram,
            Some("key"),
            Some("Generic per-key diagram; select one scenario to resolve parameter values."),
        );
        return;
    }
    if diagram.instances.total == 0 {
        output.push_str("<section><div class=section-heading><div><h2>");
        output.push_str(&source_anchor(
            &diagram.state,
            &diagram.source,
            "state-source",
        ));
        output.push_str("</h2><p class=machine-type>State machine of the type ");
        output.push_str(&escape(&diagram.enum_name));
        output.push_str("</p></div><p>0 instances in the map key domain.</p></div></section>");
        return;
    }
    for (index, key) in diagram.instances.keys.iter().enumerate() {
        let note =
            (index == 0 && diagram.instances.total > diagram.instances.keys.len()).then(|| {
                format!(
                    "{} instances, showing first {}.",
                    diagram.instances.total,
                    diagram.instances.keys.len()
                )
            });
        render_diagram_lane(output, diagram, Some(key), note.as_deref());
    }
}

pub(super) fn render_diagram_lane(
    output: &mut String,
    diagram: &StateDiagram,
    key: Option<&str>,
    note: Option<&str>,
) {
    let label = key
        .map(|key| format!("{}[{key}]", diagram.state))
        .unwrap_or_else(|| diagram.state.clone());
    output.push_str("<section><div class=section-heading><div><h2>");
    output.push_str(&source_anchor(&label, &diagram.source, "state-source"));
    output.push_str("</h2><p class=machine-type>State machine of the type ");
    output.push_str(&escape(&diagram.enum_name));
    output.push_str("</p></div><p>Initial: <strong>");
    output.push_str(&escape(&join_or_none(&diagram.initial)));
    output.push_str("</strong>");
    if let Some(note) = note {
        output.push_str("<small class=instance-note>");
        output.push_str(&escape(note));
        output.push_str("</small>");
    }
    output.push_str("</p></div>");
    output.push_str(&super::html_svg::diagram_svg(diagram, &label));
    output.push_str("<div class=edge-list><div class=edge-row edge-head><span>From</span><span>Action</span><span>To</span></div>");
    for edge in &diagram.edges {
        output.push_str("<div class=\"edge-row");
        if edge.preserves {
            output.push_str(" preserves");
        }
        output.push_str("\"><span>");
        output.push_str(&escape(&edge.from));
        output.push_str("</span><strong>");
        output.push_str(&source_anchor(&edge.action, &edge.source, "edge-source"));
        if let Some(qualifier) = edge_qualifier(edge) {
            output.push_str("<small>");
            output.push_str(&escape(&qualifier));
            output.push_str("</small>");
        }
        if let Some(condition) = &edge.condition {
            output.push_str("<small class=edge-condition>[");
            output.push_str(&escape(condition));
            output.push_str("]</small>");
        }
        if !edge.delta.is_empty() {
            output.push_str("<span class=edge-delta>");
            render_delta(output, &edge.delta);
            output.push_str("</span>");
        }
        output.push_str("</strong><span>");
        output.push_str(&escape(&edge.to));
        output.push_str("</span></div>");
    }
    output.push_str("</div></section>");
}

pub(super) fn source_anchor(label: &str, source: &Span, class: &str) -> String {
    format!(
        "<a class={class} href=\"{}\" title=\"{}:{}\">{}</a>",
        escape(&source_href(source)),
        escape(&source.file),
        source.line,
        escape(label)
    )
}

pub(super) fn source_href(source: &Span) -> String {
    if source.file.starts_with("talia:") {
        return format!("{}#L{}", source.file, source.line);
    }
    let path = std::path::Path::new(&source.file);
    let absolute = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map(|directory| directory.join(path))
            .unwrap_or_else(|_| path.to_path_buf())
    };
    let absolute = std::fs::canonicalize(&absolute).unwrap_or(absolute);
    format!("file://{}#L{}", absolute.display(), source.line)
}

pub(super) fn edge_qualifier(edge: &Edge) -> Option<String> {
    (edge.qualifier.as_deref() == Some("all")).then(|| format!("when all are {}", edge.from))
}

pub(super) fn edge_label(edge: &Edge) -> String {
    let action = edge
        .condition
        .as_ref()
        .map(|condition| format!("{} [{condition}]", edge.action))
        .unwrap_or_else(|| edge.action.clone());
    edge_qualifier(edge)
        .map(|qualifier| format!("{action} ({qualifier})"))
        .unwrap_or(action)
}

pub(super) fn render_actions(output: &mut String, actions: &[ActionSummary]) {
    if actions.is_empty() {
        output.push_str("<p class=empty>No named actions are declared; transitions may be defined directly in step.</p>");
        return;
    }
    output.push_str("<div class=action-grid>");
    for action in actions {
        output.push_str("<article class=action><h3>");
        output.push_str(&escape(&action.name));
        output.push_str("</h3><dl><div><dt>Reads</dt><dd>");
        output.push_str(&escape(&join_or_none(&action.reads)));
        output.push_str("</dd></div><div><dt>Writes</dt><dd>");
        output.push_str(&escape(&join_or_none(&action.writes)));
        output.push_str("</dd></div></dl>");
        if !action.edges.is_empty() {
            output.push_str("<div class=action-edges>");
            for edge in &action.edges {
                output.push_str("<div class=action-edge><strong>");
                output.push_str(&escape(&structure::edge_label(edge.condition.as_deref())));
                output.push_str("</strong>");
                render_delta(output, &edge.delta);
                output.push_str("</div>");
            }
            output.push_str("</div>");
        }
        output.push_str("</article>");
    }
    output.push_str("</div>");
}

pub(super) fn render_delta(output: &mut String, delta: &[DeltaGroup]) {
    if delta.is_empty() {
        output.push_str("<small>Δ (no writes)</small>");
        return;
    }
    for group in delta {
        output.push_str("<small>Δ ");
        output.push_str(&escape(&group.writes.join(", ")));
        if let Some(via) = &group.via {
            output.push_str(" <em>via ");
            output.push_str(&escape(via));
            output.push_str("</em>");
        }
        output.push_str("</small>");
    }
}

pub(super) fn join_or_none(values: &[String]) -> String {
    if values.is_empty() {
        "none".into()
    } else {
        values.join(", ")
    }
}

pub(super) fn page(title: &str, watch: bool, body: &str) -> String {
    let refresh = if watch {
        "<meta http-equiv=\"refresh\" content=\"1\">"
    } else {
        ""
    };
    format!(
        "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"><meta name=\"color-scheme\" content=\"light dark\">{refresh}<title>{}</title><style>{STYLE}</style></head><body>{body}</body></html>",
        escape(title)
    )
}

pub(super) fn escape(value: &str) -> String {
    value
        .replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&#39;")
}

pub(super) fn escape_attr(value: &str) -> String {
    escape(value)
        .chars()
        .map(|character| {
            if character.is_ascii_alphanumeric() || character == '-' || character == '_' {
                character
            } else {
                '-'
            }
        })
        .collect()
}
