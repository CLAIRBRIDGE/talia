use super::*;

pub(super) fn update_map_path<'a>(
    map: &mut ValueMap<'a>,
    keys: &[Value<'a>],
    value: Value<'a>,
    origin: &Span,
) -> Result<(), RuntimeError> {
    if keys.len() == 1 {
        map.insert(keys[0], value);
        return Ok(());
    }
    let Some(current) = map.get(&keys[0]).copied() else {
        return Err(RuntimeError {
            stop: None,
            message: "map lookup key is absent".into(),
            source: origin.clone(),
        });
    };
    let Value::Map(mut inner) = current else {
        return Err(RuntimeError {
            stop: None,
            message: "expected a map value".into(),
            source: origin.clone(),
        });
    };
    update_map_path(&mut inner, &keys[1..], value, origin)?;
    map.insert(keys[0], Value::Map(inner));
    Ok(())
}

fn update_map_path_once<'a>(
    map: &ValueMap<'a>,
    keys: &[Value<'a>],
    value: Value<'a>,
    origin: &Span,
) -> Result<ValueMap<'a>, RuntimeError> {
    let slot = match &keys[0] {
        Value::Int(key) => map.integer_position(*key),
        key => map.position(key),
    };
    let new = if keys.len() == 1 {
        value
    } else {
        let Some(index) = slot else {
            return Err(RuntimeError {
                stop: None,
                message: "map lookup key is absent".into(),
                source: origin.clone(),
            });
        };
        let Value::Map(inner) = *map.value_at(index) else {
            return Err(RuntimeError {
                stop: None,
                message: "expected a map value".into(),
                source: origin.clone(),
            });
        };
        Value::Map(update_map_path_once(&inner, &keys[1..], value, origin)?)
    };
    let Some(index) = slot else {
        let mut grown = *map;
        grown.insert(keys[0], new);
        return Ok(grown);
    };
    let mut values = ValueBuf::new();
    for old in map.values() {
        values.push(*old);
    }
    values.as_mut_slice()[index] = new;
    Ok(map.with_values(values.as_slice()))
}

fn update_map_paths<'a>(
    map: &ValueMap<'a>,
    paths: &[Vec<Value<'a>>],
    written: &[Value<'a>],
    selected: u64,
    depth: usize,
) -> Option<ValueMap<'a>> {
    let mut values = ValueBuf::new();
    for value in map.values() {
        values.push(*value);
    }
    let mut left = selected;
    while left != 0 {
        let first = left.trailing_zeros() as usize;
        let key = &paths[first][depth];
        let mut group = 0u64;
        let mut rest = left;
        while rest != 0 {
            let other = rest.trailing_zeros() as usize;
            rest &= rest - 1;
            if paths[other][depth] == *key {
                group |= 1 << other;
            }
        }
        left &= !group;
        let index = map.position(key)?;
        if group.count_ones() == 1 && paths[first].len() == depth + 1 {
            values.as_mut_slice()[index] = written[first];
            continue;
        }
        let mut members = group;
        while members != 0 {
            let other = members.trailing_zeros() as usize;
            members &= members - 1;
            if paths[other].len() == depth + 1 {
                return None;
            }
        }
        let Value::Map(inner) = values.as_slice()[index] else {
            return None;
        };
        values.as_mut_slice()[index] =
            Value::Map(update_map_paths(&inner, paths, written, group, depth + 1)?);
    }
    Some(map.with_values(values.as_slice()))
}

#[derive(Default)]
pub(super) struct Buffers<'a> {
    paths: Vec<Vec<Value<'a>>>,
    spare: Vec<Vec<Value<'a>>>,
    entries: Vec<usize>,
}

impl<'a> Buffers<'a> {
    pub(super) fn parked_bytes(&self) -> usize {
        debug_assert!(self.paths.is_empty());
        let bytes = memory::vec_bytes(&self.paths)
            .saturating_add(memory::vec_bytes(&self.spare))
            .saturating_add(memory::vec_bytes(&self.entries));
        self.spare.iter().fold(bytes, |bytes, path| {
            bytes.saturating_add(memory::vec_bytes(path))
        })
    }

    fn clear(&mut self) {
        for mut path in self.paths.drain(..) {
            path.clear();
            self.spare.push(path);
        }
        self.entries.clear();
    }

    fn path(&mut self) -> Vec<Value<'a>> {
        self.spare.pop().unwrap_or_default()
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn updates(
        &self,
        updates: &core::Updates,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
    ) -> Result<State<'a>, RuntimeError> {
        let mut buffers = self
            .update_buffers
            .with(|pool| pool.pop().unwrap_or_default());
        let result = self.updates_with(updates, state, environment, &mut buffers);
        buffers.clear();
        self.update_buffers.with(|pool| pool.push(buffers));
        result
    }

    fn updates_with(
        &self,
        updates: &core::Updates,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        buffers: &mut Buffers<'a>,
    ) -> Result<State<'a>, RuntimeError> {
        let mut values = if updates.phase == Phase::Next {
            super::scratch::state_vec_from(&state.expect("next update has incoming state").0)
        } else {
            let mut values = super::scratch::take_state_vec(self.model.states.len());
            values.reserve(self.model.states.len());
            values
        };
        if updates.phase == Phase::Initial {
            values.resize(self.model.states.len(), Value::Bool(false));
        }
        let mut cache = eval_cache::CacheLease::new();
        for write in &updates.writes {
            self.poll_work()?;
            buffers.clear();
            let lookup = self.action_cache.write(write, state, environment);
            let mut presorted = false;
            let pending = match lookup {
                actions::action_cache::WriteLookup::Hit(written) => {
                    presorted = true;
                    let symbol = match write {
                        Write::Set { state, .. }
                        | Write::Uniform { state, .. }
                        | Write::Entries { state, .. } => *state,
                        Write::Keep(_) => unreachable!("keep is not cached"),
                    };
                    values[self.state_index(symbol)] = written.value;
                    for path in written.paths() {
                        let mut keys = buffers.path();
                        keys.extend_from_slice(path);
                        buffers.paths.push(keys);
                    }
                    None
                }
                lookup => {
                    match write {
                        Write::Keep(_) => {}
                        Write::Set {
                            state: symbol,
                            value: expression,
                            ..
                        } => {
                            values[self.state_index(*symbol)] =
                                self.eval_cached(*expression, state, environment, &mut cache)?;
                        }
                        Write::Uniform {
                            state: symbol,
                            binder,
                            domain,
                            value,
                        } => {
                            let domain =
                                self.eval_set_cached(*domain, state, environment, &mut cache)?;
                            let saved = environment[binder.0];
                            let mut map = BTreeMap::new();
                            for key in domain.iter().cloned() {
                                self.poll_work()?;
                                environment[binder.0] = Some(key);
                                map.insert(key, self.eval(*value, state, environment)?);
                            }
                            environment[binder.0] = saved;
                            values[self.state_index(*symbol)] =
                                Value::Map(ValueMap::new(self.arena, map));
                        }
                        Write::Entries {
                            state: symbol,
                            fixed,
                            entries,
                        } => {
                            let mut map = if updates.phase == Phase::Next {
                                let Value::Map(map) = &state.unwrap().0[self.state_index(*symbol)]
                                else {
                                    return Err(RuntimeError {
                                        stop: None,
                                        message: "expected a map value".into(),
                                        source: updates.origin.clone(),
                                    });
                                };
                                *map
                            } else {
                                ValueMap::empty(self.arena)
                            };
                            for (index, entry) in entries.iter().enumerate() {
                                self.poll_work()?;
                                if let Some(guard) = entry.guard
                                    && !self.eval_bool_cached(
                                        guard,
                                        state,
                                        environment,
                                        &mut cache,
                                    )?
                                {
                                    continue;
                                }
                                let mut keys = buffers.path();
                                for key in &entry.keys {
                                    keys.push(self.eval_cached(
                                        *key,
                                        state,
                                        environment,
                                        &mut cache,
                                    )?);
                                }
                                if *fixed && !map.contains_key(&keys[0]) {
                                    return Err(RuntimeError {
                                        stop: None,
                                        message: "indexed update is outside the fixed domain"
                                            .into(),
                                        source: entry.origin.clone(),
                                    });
                                }
                                if let Some(first) = buffers
                                    .paths
                                    .iter()
                                    .zip(&buffers.entries)
                                    .find(|(prior, _)| {
                                        prior.iter().zip(&keys).all(|(left, right)| left == right)
                                    })
                                    .map(|(_, prior)| &entries[*prior].origin)
                                {
                                    return Err(RuntimeError {
                                        stop: None,
                                        message: format!(
                                            "indexed update targets overlap; first write at {}:{}:{}",
                                            crate::artifact::diagnostic_text(&first.file),
                                            first.line,
                                            first.column
                                        ),
                                        source: entry.origin.clone(),
                                    });
                                }
                                buffers.paths.push(keys);
                                buffers.entries.push(index);
                            }
                            let mut written = ValueBuf::new();
                            for index in &buffers.entries {
                                let entry = &entries[*index];
                                match self.eval_cached(entry.value, state, environment, &mut cache)
                                {
                                    Ok(value) => written.push(value),
                                    Err(error) => {
                                        let mut prior = map;
                                        for ((keys, index), value) in buffers
                                            .paths
                                            .iter()
                                            .zip(&buffers.entries)
                                            .zip(written.as_slice())
                                        {
                                            update_map_path(
                                                &mut prior,
                                                keys,
                                                *value,
                                                &entries[*index].origin,
                                            )?;
                                        }
                                        return Err(error);
                                    }
                                }
                            }
                            let count = written.as_slice().len();
                            let batched = if (2..=64).contains(&count) {
                                let all = if count == 64 {
                                    u64::MAX
                                } else {
                                    (1u64 << count) - 1
                                };
                                update_map_paths(&map, &buffers.paths, written.as_slice(), all, 0)
                            } else {
                                None
                            };
                            if let Some(batched) = batched {
                                map = batched;
                            } else {
                                for ((keys, index), value) in buffers
                                    .paths
                                    .iter()
                                    .zip(&buffers.entries)
                                    .zip(written.as_slice())
                                {
                                    map = update_map_path_once(
                                        &map,
                                        keys,
                                        *value,
                                        &entries[*index].origin,
                                    )?;
                                }
                            }
                            values[self.state_index(*symbol)] = Value::Map(map);
                        }
                    }
                    match lookup {
                        actions::action_cache::WriteLookup::Miss(inputs) => Some(inputs),
                        _ => None,
                    }
                }
            };
            if !presorted {
                buffers.paths.sort();
            }
            let changed_paths = &buffers.paths;
            if let Some(inputs) = pending {
                let symbol = match write {
                    Write::Set { state, .. }
                    | Write::Uniform { state, .. }
                    | Write::Entries { state, .. } => *state,
                    Write::Keep(_) => unreachable!("keep is not cached"),
                };
                self.action_cache.remember_write(
                    inputs,
                    values[self.state_index(symbol)],
                    changed_paths,
                );
            }
            if let Write::Entries { state: written, .. } = write
                && updates.phase == Phase::Next
            {
                self.certify_type_update(
                    *written,
                    &state.unwrap().0[self.state_index(*written)],
                    &values[self.state_index(*written)],
                    changed_paths,
                );
            }
            if let Write::Set {
                state: written,
                origin,
                ..
            } = write
            {
                let value = values[self.state_index(*written)];
                self.check_fixed_domain(*written, &value, origin, state, environment)?;
            }
            let written = match write {
                Write::Keep(_) => continue,
                Write::Set { state, .. }
                | Write::Uniform { state, .. }
                | Write::Entries { state, .. } => *state,
            };
            if self.symbol_ranges[written.0] {
                let ty = self.model.symbol(written).ty.as_ref().unwrap();
                let refinement = self
                    .model
                    .refinements
                    .get(&written)
                    .unwrap_or(&core::Refinement::None);
                let value = values[self.state_index(written)];
                let source = self
                    .model
                    .ranges
                    .iter()
                    .find(|range| range.symbol == written)
                    .map(|range| range.origin.clone())
                    .unwrap_or_else(|| match write {
                        Write::Set { value, .. } => self.model.expression(*value).origin.clone(),
                        Write::Uniform { value, .. } => {
                            self.model.expression(*value).origin.clone()
                        }
                        Write::Entries { entries, .. } => {
                            self.model.expression(entries[0].value).origin.clone()
                        }
                        Write::Keep(_) => unreachable!(),
                    });
                let previous =
                    if matches!(write, Write::Entries { .. }) && updates.phase == Phase::Next {
                        Some(&state.unwrap().0[self.state_index(written)])
                    } else {
                        None
                    };
                self.check_state_refinement(
                    written,
                    ty,
                    refinement,
                    &value,
                    previous,
                    changed_paths,
                    state,
                    environment,
                    &source,
                    &self.model.symbol(written).source_name,
                )?;
            }
        }
        Ok(State(values))
    }
}
