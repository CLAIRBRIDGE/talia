use super::*;

pub(super) fn writes(model: &Model, updates: &Updates) -> ast::Result<()> {
    let mut seen = BTreeSet::new();
    let states = model.states.iter().copied().collect::<BTreeSet<_>>();
    for write in &updates.writes {
        let state = match write {
            Write::Keep(s) | Write::Set { state: s, .. } => *s,
            Write::Uniform { state, .. } | Write::Entries { state, .. } => *state,
        };
        if !states.contains(&state) || !seen.insert(state) {
            return Err(updates
                .origin
                .error("typed IR: invalid or duplicate state slot"));
        }
        let ty = model.symbol(state).ty.as_ref().unwrap();
        match write {
            Write::Keep(_) if updates.phase == Phase::Initial => {
                return Err(updates
                    .origin
                    .error("typed IR: initialization cannot omit state"));
            }
            Write::Set { value, .. } => {
                if &model.expression(*value).ty != ty {
                    return Err(updates.origin.error("typed IR: assignment type differs"));
                }
            }
            Write::Entries { entries, .. } => {
                let ValueType::Map(k, v) = ty else {
                    return Err(updates.origin.error("typed IR: indexed update of non-map"));
                };
                for entry in entries {
                    let mut key_type = k.as_ref();
                    let mut value_type = v.as_ref();
                    let mut valid = true;
                    for (position, key) in entry.keys.iter().enumerate() {
                        if &model.expression(*key).ty != key_type {
                            valid = false;
                            break;
                        }
                        if position + 1 < entry.keys.len() {
                            let ValueType::Map(next_key, next_value) = value_type else {
                                valid = false;
                                break;
                            };
                            key_type = next_key;
                            value_type = next_value;
                        }
                    }
                    if !valid || &model.expression(entry.value).ty != value_type {
                        return Err(entry.origin.error("typed IR: indexed update types differ"));
                    }
                }
            }
            Write::Uniform { value, .. } => {
                let ValueType::Map(_, v) = ty else {
                    return Err(updates.origin.error("typed IR: uniform init of non-map"));
                };
                if updates.phase != Phase::Initial || &model.expression(*value).ty != v.as_ref() {
                    return Err(updates
                        .origin
                        .error("typed IR: invalid uniform initialization"));
                }
            }
            _ => {}
        }
    }
    if seen.len() != model.states.len() {
        return Err(updates.origin.error("typed IR: incomplete state slot plan"));
    }
    Ok(())
}
