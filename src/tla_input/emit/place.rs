use super::Emitter;
use super::stmt::Stmt;

fn choices(text: &str, name: &str) -> Option<(Vec<String>, bool)> {
    let body = text.strip_prefix(&format!("action {name} {{\n  choose {{\n"))?;
    let body = body.strip_suffix("  }\n}\n")?;
    let mut plain = Vec::new();
    let mut only_plain = true;
    for line in body.lines() {
        match line.strip_prefix("    ") {
            Some(rest) if !rest.starts_with(' ') => {
                if rest.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                    plain.push(rest.to_string());
                } else if rest != "}" {
                    only_plain = false;
                }
            }
            _ => {}
        }
    }
    Some((plain, only_plain))
}

impl<'m> Emitter<'m> {
    pub(super) fn replace_in_next(&mut self, groups: Vec<Stmt>) -> Vec<Stmt> {
        let Some(next) = self
            .step_def
            .as_ref()
            .and_then(|name| self.global.get(name))
        else {
            return groups;
        };
        let next = next.clone();
        let mut kept = Vec::new();
        for group in groups {
            let Stmt::Invoke(name) = &group else {
                kept.push(group);
                continue;
            };
            let find = |emitter: &Self, action: &str| {
                emitter
                    .out
                    .actions
                    .iter()
                    .find(|(_, text)| text.starts_with(&format!("action {action} {{\n")))
                    .map(|(key, text)| (*key, text.clone()))
            };
            let (Some((_, group_text)), Some((next_key, next_text))) =
                (find(self, name), find(self, &next))
            else {
                kept.push(group);
                continue;
            };
            let (Some((parts, true)), Some((alternatives, _))) =
                (choices(&group_text, name), choices(&next_text, &next))
            else {
                kept.push(group);
                continue;
            };
            if parts.is_empty() || !parts.iter().all(|part| alternatives.contains(part)) {
                kept.push(group);
                continue;
            }
            let mut replaced = false;
            let mut text = String::new();
            for line in next_text.split_inclusive('\n') {
                let choice = line
                    .strip_prefix("    ")
                    .map(|rest| rest.trim_end_matches('\n'));
                match choice {
                    Some(part) if parts.iter().any(|known| known == part) => {
                        if !replaced {
                            text.push_str(&format!("    {name}\n"));
                            replaced = true;
                        }
                    }
                    _ => text.push_str(line),
                }
            }
            self.out.actions.insert(next_key, text);
        }
        kept
    }
}
