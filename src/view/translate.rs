use super::*;

pub(super) fn translate_model(model: &mut ModelView) {
    let names = &model.names;
    if let Some(scenario) = &mut model.scenario {
        *scenario = names.display(scenario).into();
    }
    for state in &mut model.states {
        state.name = names.display(&state.name).into();
        state.type_text = state
            .type_text
            .as_deref()
            .map(|text| names.translate_text(text));
        state.domain = state
            .domain
            .as_deref()
            .map(|text| names.translate_text(text));
    }
    for state in &mut model.state_variables {
        *state = names.display(state).into();
    }
    for diagram in &mut model.diagrams {
        diagram.state = names.display(&diagram.state).into();
        diagram.enum_name = names.display(&diagram.enum_name).into();
        for variant in &mut diagram.variants {
            *variant = names.display(variant).into();
        }
        for initial in &mut diagram.initial {
            *initial = names.display(initial).into();
        }
        for edge in &mut diagram.edges {
            edge.action = names.display(&edge.action).into();
            edge.from = names.display(&edge.from).into();
            edge.to = names.display(&edge.to).into();
            edge.condition = edge
                .condition
                .as_deref()
                .map(|text| names.translate_text(text));
            translate_delta(&mut edge.delta, names);
        }
        diagram.domain = diagram
            .domain
            .as_deref()
            .map(|text| names.translate_text(text));
        for scenario in &mut diagram.scenario_instances {
            scenario.scenario = names.display(&scenario.scenario).into();
        }
    }
    for action in &mut model.actions {
        action.name = names.display(&action.name).into();
        for parameter in &mut action.parameters {
            *parameter = crate::modules::authored_name(parameter).into();
        }
        for ty in action.parameter_types.iter_mut().flatten() {
            *ty = names.translate_text(ty);
        }
        for read in &mut action.reads {
            *read = names.display(read).into();
        }
        for write in &mut action.writes {
            *write = names.display(write).into();
        }
        for edge in &mut action.edges {
            edge.condition = edge
                .condition
                .as_deref()
                .map(|text| names.translate_text(text));
            translate_delta(&mut edge.delta, names);
        }
        translate_card(&mut action.card, names);
    }
    for property in &mut model.properties {
        property.name = names.display(&property.name).into();
        for variable in &mut property.variables {
            *variable = names.display(variable).into();
        }
        for body in property
            .body
            .iter_mut()
            .chain(property.parts.iter_mut().map(|part| &mut part.body))
        {
            body.source = names.translate_text(&body.source);
        }
    }
    for flow in &mut model.messages {
        flow.state = names.display(&flow.state).into();
        flow.constructor = names.display(&flow.constructor).into();
        for producer in &mut flow.producers {
            *producer = names.display(producer).into();
        }
        for reader in &mut flow.readers {
            reader.name = names.display(&reader.name).into();
        }
    }
}

pub(super) fn translate_delta(groups: &mut [DeltaGroup], names: &crate::modules::NameTable) {
    for group in groups {
        if let Some(via) = &mut group.via {
            *via = names.display(via).into();
        }
        for write in &mut group.writes {
            *write = names.translate_text(write);
        }
        for assignment in &mut group.assignments {
            *assignment = names.translate_text(assignment);
        }
        for write in &mut group.items {
            translate_write(write, names);
        }
    }
}

pub(super) fn translate_write(write: &mut Write, names: &crate::modules::NameTable) {
    write.target = names.translate_text(&write.target);
    write.value.source = names.translate_text(&write.value.source);
    if let Some(via) = &mut write.via {
        *via = names.display(via).into();
    }
    if let Some(condition) = &mut write.condition {
        condition.source = names.translate_text(&condition.source);
    }
}

pub(super) fn translate_card(items: &mut [CardItem], names: &crate::modules::NameTable) {
    for item in items {
        match item {
            CardItem::Takes(takes) => {
                takes.text = names.translate_text(&takes.text);
                takes.binder.source = names.translate_text(&takes.binder.source);
                takes.from.source = names.translate_text(&takes.from.source);
            }
            CardItem::Let(name, value) => {
                *name = crate::modules::authored_name(name).into();
                value.source = names.translate_text(&value.source);
            }
            CardItem::Requires(value) | CardItem::Runs(value) => {
                value.source = names.translate_text(&value.source);
            }
            CardItem::Write(write) => {
                write.target = names.translate_text(&write.target);
                write.value = names.translate_text(&write.value);
                if let Some(via) = &mut write.via {
                    *via = names.display(via).into();
                }
                translate_write(&mut write.write, names);
            }
            CardItem::Branch(label, items) => {
                *label = names.translate_text(label);
                translate_card(items, names);
            }
        }
    }
}
