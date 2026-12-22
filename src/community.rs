use serde::Deserialize;
use std::sync::OnceLock;

#[derive(Deserialize)]
struct Operator {
    tla: String,
    talia: String,
    library: Option<String>,
}

fn operators() -> &'static [Operator] {
    static OPERATORS: OnceLock<Vec<Operator>> = OnceLock::new();
    OPERATORS.get_or_init(|| {
        serde_json::from_str(include_str!("../libraries/community-operators.json"))
            .expect("valid embedded community-operator mapping")
    })
}

pub(crate) fn name_error(name: &str, imported: impl FnOnce(&str) -> bool) -> Option<String> {
    let operator = operators().iter().find(|operator| operator.tla == name)?;
    let mut message = format!(
        "{} is the TLA+ name; in Talia it is {}",
        operator.tla, operator.talia
    );
    if let Some(library) = &operator.library
        && !imported(library)
    {
        message.push_str(&format!(" (use talia:{library})"));
    }
    Some(message)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mapping_is_unique_and_points_at_its_library() {
        let mut names = std::collections::BTreeSet::new();
        for operator in operators() {
            assert!(names.insert(&operator.tla));
            if let Some(library) = &operator.library {
                assert!(operator.talia.starts_with(&format!("{library}.")));
            }
        }
    }
}
