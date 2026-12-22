use super::*;

fn scan(
    files: &[FixedColumn<8>],
    rows: usize,
    mut each: impl FnMut(usize, &[u64]),
) -> Result<(), String> {
    const CHUNK: usize = 8192;
    let mut buffers = vec![vec![[0u8; 8]; CHUNK]; files.len()];
    let mut words = vec![0u64; files.len()];
    let mut first = 0;
    while first < rows {
        let count = CHUNK.min(rows - first);
        for (file, buffer) in files.iter().zip(&mut buffers) {
            let read = file.get_rows(first, &mut buffer[..count])?;
            if read != count {
                return Err(format!("a truth column ends at row {}", first + read));
            }
        }
        for row in 0..count {
            for (word, buffer) in words.iter_mut().zip(&buffers) {
                *word = u64::from_le_bytes(buffer[row]);
            }
            each(first + row, &words);
        }
        first += count;
    }
    Ok(())
}

fn bit(words: &[u64], column: usize) -> bool {
    words[column / 64] & (1 << (column % 64)) != 0
}

impl<'a> PreparedAtoms<'a> {
    pub(in crate::explore::liveness) fn read_failed(&self, error: String) {
        self.read_fault
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
            .get_or_insert(error);
    }

    pub(in crate::explore::liveness) fn read_fault(&self) -> Option<String> {
        self.read_fault
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
            .clone()
    }

    pub(in crate::explore::liveness) fn successors(
        &self,
        state: u32,
        out: &mut Vec<(u32, u32, u64)>,
    ) -> Result<(), String> {
        let mut cache = self
            .cache
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        self.log.successors(state, &mut cache, out)
    }

    pub(in crate::explore::liveness) fn enabled(
        &self,
        state: u32,
        position: usize,
    ) -> Result<bool, String> {
        let mut cache = self
            .cache
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        self.log.any_flag(state, 1 + position, &mut cache)
    }

    pub(in crate::explore::liveness) fn edge_row(
        &self,
        edge: u32,
    ) -> Result<(u32, Option<u32>), String> {
        let row = self
            .edge_rows
            .get(edge as usize)?
            .ok_or_else(|| format!("no row for graph edge {edge}"))?;
        let target = u32::from_le_bytes(row[..4].try_into().unwrap());
        let label = u32::from_le_bytes(row[4..].try_into().unwrap());
        Ok((target, label.checked_sub(1)))
    }

    pub(in crate::explore::liveness) fn edge_flags(&self, edge: u32) -> Result<u64, String> {
        let row = self
            .edge_flags
            .get(edge as usize)?
            .ok_or_else(|| format!("no flags for graph edge {edge}"))?;
        Ok(u64::from_le_bytes(row))
    }

    fn step_columns_for(
        &self,
        explorer: &Explorer<'a>,
        scenario: &str,
        ids: &HashMap<(ExpressionRef<'a>, bool), usize>,
        edges: usize,
    ) -> Result<Vec<(usize, usize)>, String> {
        if self.broken {
            return Err(format!(
                "{FAULT}a state or an edge was published out of ID order"
            ));
        }
        if let Some(fault) = &self.fault {
            return Err(format!("{FAULT}{fault}"));
        }
        if self.edges != edges {
            return Err(format!(
                "{} edges published, {edges} in the graph",
                self.edges
            ));
        }
        if self.scenario != scenario {
            return Err("another scenario".into());
        }
        ids.iter()
            .map(|(key, atom)| {
                let origin = &explorer.model.expression(key.0.id).origin;
                let at = format!("{}:{}:{}", origin.file, origin.line, origin.column);
                let column = *self
                    .step_columns
                    .get(key)
                    .ok_or_else(|| format!("step atom not prepared, at {at}"))?;
                if self.step_faults[column].is_some() {
                    return Err(format!("step atom with an error, at {at}"));
                }
                Ok((*atom, column))
            })
            .collect()
    }

    fn columns_for(
        &self,
        explorer: &Explorer<'a>,
        scenario: &str,
        ids: &HashMap<ExpressionRef<'a>, usize>,
        states: usize,
    ) -> Result<Vec<(usize, usize)>, String> {
        if self.literals_after_search {
            return Err("full states: the state literals are read after the search".into());
        }
        if self.broken {
            return Err(format!("{FAULT}a state was published out of ID order"));
        }
        if let Some(fault) = &self.fault {
            return Err(format!("{FAULT}{fault}"));
        }
        if self.states != states {
            return Err(format!(
                "{} states published, {states} in the graph",
                self.states
            ));
        }
        if self.scenario != scenario {
            return Err("another scenario".into());
        }
        let source = |expression: &ExpressionRef<'a>| {
            let origin = &explorer.model.expression(expression.id).origin;
            format!("{}:{}:{}", origin.file, origin.line, origin.column)
        };
        ids.iter()
            .map(|(expression, atom)| {
                let column = *self
                    .columns
                    .get(expression)
                    .ok_or_else(|| format!("literal not prepared, at {}", source(expression)))?;
                if self.faulty[column] {
                    return Err(format!("literal with an error, at {}", source(expression)));
                }
                Ok((*atom, column))
            })
            .collect()
    }
}

pub(in crate::explore::liveness) fn prepared_values<'a>(
    store: &FormulaStore<'_, 'a>,
    graph: &Graph<'a>,
    thread: Option<&PropertyThread<'a>>,
    ids: &HashMap<ExpressionRef<'a>, usize>,
) -> Result<TruthValues<'a>, String> {
    if thread.is_some() {
        return Err("an indexed property".into());
    }
    if ids.is_empty() {
        return Ok(TruthValues::new(graph.states.len(), &[None], 0));
    }
    let Some(prepared) = graph.liveness_atoms.as_ref() else {
        return Err("nothing prepared".into());
    };
    let columns = prepared.columns_for(store.explorer, store.scenario, ids, graph.states.len())?;
    let mut values = TruthValues::new(graph.states.len(), &[None], ids.len());
    scan(&prepared.bits, graph.states.len(), |state, words| {
        for (atom, column) in &columns {
            values.set(state as u32, &None, *atom, bit(words, *column));
        }
    })
    .map_err(|error| format!("{FAULT}{error}"))?;
    Ok(values)
}

pub(in crate::explore::liveness) fn cross_check() -> bool {
    static CHECK: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *CHECK.get_or_init(|| {
        (cfg!(debug_assertions) && crate::test_hook!(os "NO_CROSS_CHECK").is_none())
            || std::env::var_os("TALIA_CHECK_LIVENESS_ATOMS").is_some()
    })
}

pub(in crate::explore) fn keep_rows_for_check() -> bool {
    static CHECK: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *CHECK.get_or_init(|| std::env::var_os("TALIA_CHECK_LIVENESS_ATOMS").is_some())
}

pub(in crate::explore::liveness) fn step_error<'a>(
    store: &FormulaStore<'_, 'a>,
    graph: &Graph<'a>,
    ids: &HashMap<(ExpressionRef<'a>, bool), usize>,
) -> Option<RuntimeError> {
    let prepared = graph.liveness_atoms.as_ref()?;
    if prepared.scenario != store.scenario {
        return None;
    }
    ids.keys()
        .filter_map(|key| prepared.step_columns.get(key))
        .filter_map(|column| Some((prepared.step_faults[*column].as_ref()?, *column)))
        .min_by_key(|((edge, _), column)| (*edge, *column))
        .map(|((_, error), _)| error.clone())
}

pub(in crate::explore::liveness) fn prepared_steps<'a>(
    store: &FormulaStore<'_, 'a>,
    graph: &Graph<'a>,
    thread: Option<&PropertyThread<'a>>,
    ids: &HashMap<(ExpressionRef<'a>, bool), usize>,
) -> Result<TruthValues<'a>, String> {
    if thread.is_some() {
        return Err("an indexed property".into());
    }
    let Some(prepared) = graph.liveness_atoms.as_ref() else {
        return Err("nothing prepared".into());
    };
    let edges = system::edge_count(graph);
    let columns = prepared.step_columns_for(store.explorer, store.scenario, ids, edges)?;
    let mut values = TruthValues::new(edges, &[None], ids.len());
    scan(&prepared.step_bits, edges, |edge, words| {
        for (atom, column) in &columns {
            values.set(edge as u32, &None, *atom, bit(words, *column));
        }
    })
    .map_err(|error| format!("{FAULT}{error}"))?;
    Ok(values)
}
