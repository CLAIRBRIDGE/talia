use super::*;

pub fn translate_step(step: &mut Step, names: &crate::modules::NameTable) -> StepForm {
    let generated = step.action.name.clone();
    translate_action(&mut step.action, names);
    let form = step_form::step_form(&generated, &step.action, names);
    let index_names = step_form::index_names(&generated, names);
    let indices = step
        .action
        .arguments
        .iter_mut()
        .zip(&form.roles)
        .filter(|(_, role)| **role == ArgumentRole::Index);
    for ((argument, _), (_, authored)) in indices.zip(&index_names) {
        argument.name = (*authored).to_string();
    }
    if let Some(branch) = &mut step.branch {
        *branch = names.translate_text(branch);
        for (lifted, authored) in &index_names {
            if let Some(lifted) = lifted.filter(|lifted| lifted != authored) {
                *branch = step_form::replace_word(branch, lifted, authored);
            }
        }
    }
    for change in &mut step.changes {
        translate_change(change, names);
    }
    if let Some(mapped) = step.mapped.take() {
        step.mapped = Some(
            mapped
                .into_iter()
                .map(|(instance, mut values)| {
                    for value in values.values_mut() {
                        translate_value(value, names);
                    }
                    (translate_path(&instance, names), values)
                })
                .collect(),
        );
    }
    form
}

pub fn translate_action(action: &mut Action, names: &crate::modules::NameTable) {
    action.name = names.display(&action.name).into();
    for argument in &mut action.arguments {
        translate_value(&mut argument.value, names);
    }
}

pub fn translate_change(change: &mut Change, names: &crate::modules::NameTable) {
    change.path = translate_path(&change.path, names);
    translate_value(&mut change.after, names);
    if let Some(before) = &mut change.before {
        translate_value(before, names);
    }
    if let Some(via) = &mut change.via {
        *via = names.display(via).into();
    }
}

pub fn translate_state_value(
    name: &mut String,
    value: &mut Value,
    names: &crate::modules::NameTable,
) {
    *name = names.display(name).into();
    translate_value(value, names);
}
