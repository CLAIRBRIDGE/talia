use super::runs::{RunEntry, has_id};
use super::*;
use crate::explore::worker_panic::LockAny;

pub(in crate::explore) struct SearchIds<'s, 'a, 'model> {
    search: &'s Search<'a, 'model>,
    opened: Vec<Vec<Option<File>>>,
    pages: Vec<Vec<(usize, Vec<RunEntry>)>>,
}

impl<'a, 'model> Search<'a, 'model> {
    pub(in crate::explore) fn id_lookup(&self) -> SearchIds<'_, 'a, 'model> {
        SearchIds {
            search: self,
            opened: (0..PARTITIONS).map(|_| Vec::new()).collect(),
            pages: (0..PARTITIONS).map(|_| Vec::new()).collect(),
        }
    }
}

impl IdLookup for SearchIds<'_, '_, '_> {
    fn lookup(
        &mut self,
        queries: &[IdQuery<'_>],
        out: &mut Vec<Option<StateId>>,
    ) -> Result<(), SeenError> {
        let search = self.search;
        let files = search.seen_disk.files.lock_any();
        if !search.seen_disk.is_on() || !files.ids {
            return Err(
                "the seen set was asked for the ID of a state, and it keeps none: the \
                 search did not enter the candidate protocol with IDs"
                    .to_string()
                    .into(),
            );
        }
        let exact = search.seen.is_exact();
        for query in queries {
            if exact && query.key.is_none() {
                return Err("the seen set in exact mode was asked for an ID with no key"
                    .to_string()
                    .into());
            }
            let fp = Fingerprint((query.fp >> 64) as u64, query.fp as u64);
            if let Some(id) = search.seen.recent_pinned_id_bytes(fp, query.key) {
                out.push(Some(id));
                continue;
            }
            let mut found = None;
            let part = partition(query.fp);
            for (index, run) in files.runs.get(part).into_iter().flatten().enumerate() {
                if !has_id(run.kind) {
                    return Err(format!(
                        "the run {} has no state IDs (kind {}) in a search that asked for them",
                        run.path.display(),
                        run.kind
                    )
                    .into());
                }
                if self.opened[part].len() <= index {
                    self.opened[part].resize_with(index + 1, || None);
                    self.pages[part].resize_with(index + 1, Default::default);
                }
                if self.opened[part][index].is_none() {
                    self.opened[part][index] = Some(run.open()?);
                }
                let file = self.opened[part][index].as_ref().expect("an open run");
                for page in run.pages_of(query.fp) {
                    let cached = &mut self.pages[part][index];
                    if cached.1.is_empty() || cached.0 != page {
                        *cached = (page, run.read_page(file, page)?);
                    }
                    let at = cached.1.binary_search_by(|entry| {
                        entry
                            .fp
                            .cmp(&query.fp)
                            .then_with(|| entry.key.as_deref().cmp(&query.key))
                    });
                    if let Ok(at) = at {
                        let id = cached.1[at].id;
                        if id == super::runs::NO_ID {
                            return Err(format!(
                                "the run {} holds the fingerprint {:032x} with no ID",
                                run.path.display(),
                                query.fp
                            )
                            .into());
                        }
                        found = Some(id);
                        break;
                    }
                }
                if found.is_some() {
                    break;
                }
            }
            out.push(found);
        }
        Ok(())
    }
}

pub(super) type Published = Vec<(u128, Option<Vec<u8>>, u32)>;

impl SeenDisk {
    pub(super) fn note_id(&self, fp: u128, key: Option<&EncodedState>, id: u32) {
        if settings::ids_check() {
            self.published
                .lock()
                .unwrap()
                .push((fp, key.map(|key| key.as_bytes().to_vec()), id));
        }
    }
}

impl<'model> Search<'_, 'model> {
    pub(super) fn check_ids(&self, label: &str) -> Result<(), String> {
        if !settings::ids_check() || !self.seen_disk.is_on() {
            return Ok(());
        }
        let mut pairs = self.seen_disk.published.lock_any().clone();
        pairs.sort_unstable_by(|left, right| (left.0, &left.1).cmp(&(right.0, &right.1)));
        let mut lookup = self.id_lookup();
        let (mut wrong, mut missing) = (0u64, 0u64);
        let mut answers = Vec::new();
        for chunk in pairs.chunks(4096) {
            let queries: Vec<IdQuery<'_>> = chunk
                .iter()
                .map(|(fp, key, _)| IdQuery {
                    fp: *fp,
                    key: key.as_deref(),
                })
                .collect();
            answers.clear();
            lookup
                .lookup(&queries, &mut answers)
                .map_err(engine_error_text)?;
            for ((_, _, id), answer) in chunk.iter().zip(&answers) {
                match answer {
                    Some(answer) if answer == id => {}
                    Some(_) => wrong += 1,
                    None => missing += 1,
                }
            }
        }
        let checked = pairs.len();
        crate::observe::engine_event("id_check", || {
            serde_json::json!({
                "label": label, "checked": checked, "wrong": wrong, "missing": missing,
            })
        });
        if wrong != 0 || missing != 0 {
            return Err(format!(
                "the IDs of the seen set differ from the IDs of the stored states: count 8: \
                 {checked} checked at {label}, {wrong} wrong, {missing} with no answer"
            ));
        }
        Ok(())
    }

    pub(super) fn initial_ids_from_rows(
        &self,
        shared: &Shared<'model>,
    ) -> Result<Vec<(Fingerprint, StateId)>, String> {
        let states = shared.graph.states.len();
        let mut fps = Vec::new();
        self.seen
            .flat_sweep_bounded(
                crate::explore::visited::FLAT_SORT_BYTES,
                &mut |_| {},
                &mut || false,
                &mut |fp| {
                    fps.push(fp);
                    Ok(())
                },
            )
            .map_err(|error| format!("cannot read the table of the seen set: {error}"))?;
        let mut list = Vec::with_capacity(fps.len());
        for fp in fps {
            let row = crate::explore::encoding::row_bytes(fp);
            let ids: Vec<usize> = (0..states)
                .filter(|&id| shared.graph.states.matches_fingerprint_row(id, &row))
                .collect();
            let [id] = ids[..] else {
                return Err(format!(
                    "the rows name {} states for the fingerprint {:032x} (a test route that cannot \
                     serve a state that a constraint stops)",
                    ids.len(),
                    fp_word(fp)
                ));
            };
            list.push((fp, id as StateId));
        }
        list.sort_unstable_by_key(|&(_, id)| id);
        Ok(list)
    }

    pub(super) fn note_entry_ids(
        &self,
        shared: &Shared<'model>,
        ids: &EntryIds,
    ) -> Result<(), String> {
        if !settings::ids_check() {
            return Ok(());
        }
        match ids {
            EntryIds::No => {}
            EntryIds::Fingerprints(list) => {
                for (fp, id) in list {
                    self.seen_disk.note_id(fp_word(*fp), None, *id);
                }
            }
            EntryIds::Rows => {
                let table = if self.uses_keys {
                    &shared.graph.keys
                } else {
                    &shared.graph.states
                };
                for id in 0..shared.graph.states.len() {
                    let key = table.get(id)?;
                    let fp = fp_word(self.seen.key_fingerprint(&key));
                    self.seen_disk.note_id(fp, Some(&key), id as u32);
                }
            }
        }
        Ok(())
    }
}

fn engine_error_text(error: SeenError) -> String {
    error.to_string()
}
