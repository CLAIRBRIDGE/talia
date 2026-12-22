use super::*;
use crate::modules::NameTable;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum ArgumentRole {
    Index,
    Argument,
    Choose,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepForm {
    pub call: String,
    pub instance: Option<String>,
    pub roles: Vec<ArgumentRole>,
    pub arguments_known: bool,
    pub name_known: bool,
}

pub(crate) fn step_form(generated: &str, action: &Action, names: &NameTable) -> StepForm {
    if action.name.is_empty() {
        return StepForm {
            call: String::new(),
            instance: None,
            roles: vec![ArgumentRole::Argument; action.arguments.len()],
            arguments_known: false,
            name_known: false,
        };
    }
    let path = names.action_path(generated);
    let Some(parameters) = names.action_parameter_count(generated) else {
        return StepForm {
            call: action.human(),
            instance: None,
            roles: vec![ArgumentRole::Argument; action.arguments.len()],
            arguments_known: true,
            name_known: true,
        };
    };
    let indices = path
        .map_or(0, |path| path.indices().count())
        .min(parameters);
    let known = action.arguments.len() >= parameters;
    let roles = (0..action.arguments.len())
        .map(|position| {
            if position < indices {
                ArgumentRole::Index
            } else if position < parameters {
                ArgumentRole::Argument
            } else {
                ArgumentRole::Choose
            }
        })
        .collect();
    let instance = path.and_then(|path| {
        (known || indices == 0).then(|| instance_text(path, &action.arguments[..indices]))
    });
    let head = match (path, &instance) {
        (Some(path), Some(instance)) if indices > 0 => format!("{instance}.{}", path.action),
        _ => action.name.clone(),
    };
    let call = if known && parameters > indices {
        let values = action.arguments[indices..parameters]
            .iter()
            .map(|argument| argument.value.human())
            .collect::<Vec<_>>();
        format!("{head}({})", values.join(", "))
    } else {
        head
    };
    StepForm {
        call,
        instance,
        roles,
        arguments_known: known,
        name_known: true,
    }
}

fn instance_text(path: &crate::modules::ActionPath, indices: &[Argument]) -> String {
    let mut values = indices.iter();
    path.instances
        .iter()
        .map(
            |instance| match instance.index.as_ref().and_then(|_| values.next()) {
                Some(index) => format!("{}[{}]", instance.name, index.value.human()),
                None => instance.name.clone(),
            },
        )
        .collect::<Vec<_>>()
        .join(".")
}

pub(crate) fn index_names<'a>(
    generated: &str,
    names: &'a NameTable,
) -> Vec<(Option<&'a str>, &'a str)> {
    names
        .action_path(generated)
        .map(|path| {
            path.indices()
                .map(|index| (index.lifted.as_deref(), index.authored.as_str()))
                .collect()
        })
        .unwrap_or_default()
}

pub(crate) fn replace_word(text: &str, from: &str, to: &str) -> String {
    let word =
        |character: char| character.is_ascii_alphanumeric() || character == '_' || character == '$';
    if from.is_empty() {
        return text.to_string();
    }
    let mut output = String::with_capacity(text.len());
    let mut start = 0;
    while let Some(offset) = text[start..].find(from) {
        let at = start + offset;
        let end = at + from.len();
        let whole = !text[..at].chars().next_back().is_some_and(word)
            && !text[end..].chars().next().is_some_and(word);
        output.push_str(&text[start..at]);
        output.push_str(if whole { to } else { from });
        start = end;
    }
    output.push_str(&text[start..]);
    output
}
