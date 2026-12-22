use crate::oracle::{Class, Finding, Job, RANGE_ERROR};

fn named_state(error: &str) -> Option<&str> {
    let before = error.split(RANGE_ERROR).next()?;
    before.split_whitespace().next_back()
}

fn is_written(state: &str, names: &[String]) -> bool {
    state.split('.').all(|part| {
        let word = part.split('[').next().unwrap_or(part);
        word.is_empty() || names.iter().any(|name| name == word)
    })
}

pub fn unwritten_names(jobs: &[Job], names: &[String], run: &str) -> Vec<Finding> {
    let mut out: Vec<Finding> = Vec::new();
    for job in jobs.iter().filter(|job| job.error.contains(RANGE_ERROR)) {
        let Some(state) = named_state(&job.error) else {
            continue;
        };
        if is_written(state, names) || !out.is_empty() {
            continue;
        }
        out.push(Finding {
            class: Class::Naming,
            cause: "a range error names a state that no file of the model has".into(),
            run: run.to_string(),
            detail: format!("{state}: {}", job.error),
        });
    }
    out
}

pub fn instance_path_in_refusal(
    message: &str,
    files: &[(String, String)],
    run: &str,
) -> Option<Finding> {
    let place = message.split_whitespace().next()?;
    let (file, rest) = place.split_once('[')?;
    let instance = rest.split_once("::")?.1.split(']').next()?;
    let module = &files.iter().find(|(path, _)| path == file)?.1;
    let has_its_own = module.lines().any(|line| {
        line.strip_prefix("inst ").is_some_and(|rest| {
            rest.starts_with(instance)
                && !rest[instance.len()..]
                    .starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
        })
    });
    if has_its_own {
        return None;
    }
    let text = &message[place.len()..];
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let has_path = |text: &str, path: &str| {
        text.match_indices(path).any(|(at, _)| {
            let before = text[..at].chars().next_back();
            let after = text[at + path.len()..].chars().next();
            !before.is_some_and(|c| word(c) || c == '.') && !after.is_some_and(word)
        })
    };
    let named = crate::forms_text::declared_names(module)
        .into_iter()
        .find(|name| {
            let path = format!("{instance}.{name}");
            has_path(text, &path) && !has_path(module, &path)
        })?;
    Some(Finding {
        class: Class::Naming,
        cause: "a refusal at a place inside a module names the path through the instance".into(),
        run: run.to_string(),
        detail: format!("{instance}.{named} in a message at a place in {file}: {message}"),
    })
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::unwritten_names;
    use crate::oracle::jobs_of;

    fn found(error: &str) -> usize {
        let jobs = json!([{ "property": "c", "actual": "ToolError", "error": error }]);
        let jobs = jobs_of(&json!({ "jobs": jobs }));
        let names = [
            "cell".to_string(),
            "v".to_string(),
            "c".to_string(),
            "c_v".to_string(),
        ];
        unwritten_names(&jobs, &names, "new native").len()
    }

    #[test]
    fn a_refusal_inside_a_module_uses_the_names_of_the_module() {
        let files = vec![
            (
                "main.tal".to_string(),
                "use abs\n\ninst target = abs()\n".to_string(),
            ),
            (
                "abs.tal".to_string(),
                "state t: 0..2\n\nconst p = grow(1)\n".to_string(),
            ),
        ];
        let found = |message: &str| {
            super::instance_path_in_refusal(message, &files, "new native").is_some()
        };
        assert!(found(
            "abs.tal[main.tal::target]:3:1: the type of target.p contains the record Tree"
        ));
        assert!(!found(
            "abs.tal[main.tal::target]:3:1: the type of p contains the record Tree"
        ));
        assert!(!found(
            "main.tal:3:1: the type of target.p contains the record Tree"
        ));
        assert!(!found(
            "abs.tal[main.tal::target]:3:1: the type of target.q contains the record Tree"
        ));
        let nested = vec![
            (
                "main.tal".to_string(),
                "use m1\n\ninst c = m1()\n".to_string(),
            ),
            (
                "m1.tal".to_string(),
                "state y: 0..2\n\ninst c = m2() maps {\n  y = y\n}\n".to_string(),
            ),
        ];
        let own = "m1.tal[main.tal::c]:3:9: m2 has no state c.y; map one of: m2.y";
        assert!(super::instance_path_in_refusal(own, &nested, "new native").is_none());
        let written = vec![
            (
                "main.tal".to_string(),
                "use m1\n\ninst c = m1()\n".to_string(),
            ),
            (
                "m1.tal".to_string(),
                "state y: 0..2\n\ninst cs = m2() maps {\n  c.y = y\n}\n".to_string(),
            ),
        ];
        assert!(super::instance_path_in_refusal(own, &written, "new native").is_none());
    }

    #[test]
    fn a_range_error_must_name_a_state_of_the_model() {
        assert_eq!(
            found("Talia main.tal:6:7: v is outside its declared range"),
            0
        );
        assert_eq!(
            found("Talia main.tal:6:7: c.v is outside its declared range"),
            0
        );
        assert_eq!(
            found("Talia main.tal:6:7: c[1].v is outside its declared range"),
            0
        );
        assert_eq!(
            found("Talia main.tal:6:7: cell_v is outside its declared range"),
            1
        );
        assert_eq!(found("Talia main.tal:6:7: map lookup key is absent"), 0);
    }
}
