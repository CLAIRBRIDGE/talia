use super::runs::{KIND_FP_KEY, KIND_FP_KEY_ID, NO_ID, PAGE, RunEntry, RunWriter};
use super::*;
use crate::explore::worker_panic::LockAny;
use std::io::{BufWriter, Write};

const MOVE_BATCH: usize = 4096;

pub(super) fn kind3_bound(bytes: u64, entries: u64) -> u64 {
    let page = PAGE as u64;
    2 * (bytes + 18 * entries) + page + 2 * page + (8 * (entries + 1) + 16).div_ceil(page) * page
}

impl<'model> Search<'_, 'model> {
    fn write_key_run(
        &self,
        (spill, held): (&mut NativeSpill, usize),
        path: PathBuf,
        q: usize,
        entries: Vec<RunEntry>,
        ids: bool,
    ) -> Result<RunMeta, String> {
        let kind = if ids { KIND_FP_KEY_ID } else { KIND_FP_KEY };
        let bytes: u64 = entries
            .iter()
            .map(|entry| 20 + 4 * u64::from(ids) + entry_key(entry).len() as u64)
            .sum();
        let bound = kind3_bound(bytes, entries.len() as u64);
        let writer_path = try_clone_path(&path)?;
        spill.reserve(bound, held)?;
        let direct = direct_io::wanted(self.options);
        let count = entries.len() as u64;
        let written =
            RunWriter::create(writer_path, kind, q as u16, count, direct).and_then(|mut writer| {
                for entry in entries {
                    writer.push(entry)?;
                }
                writer.finish(0)
            });
        match written {
            Ok(meta) => {
                spill.release(bound - meta.bytes);
                Ok(meta)
            }
            Err(error) => {
                let _ = fs::remove_file(&path);
                spill.release(bound);
                Err(error)
            }
        }
    }

    pub(super) fn move_exact(
        &self,
        shared: &mut Shared<'model>,
    ) -> Result<Option<(Vec<(usize, RunMeta)>, usize)>, String> {
        let graph = &mut shared.graph;
        let len = graph.states.len();
        let table = if self.uses_keys {
            &graph.keys
        } else {
            &graph.states
        };
        let spill = graph.spill.as_mut().expect("a spill folder");
        let mut files = self.seen_disk.files.lock_any();
        let ids = files.ids;
        let mut buckets: Vec<Option<(PathBuf, BufWriter<super::io_sites::Counted<File>>, u64)>> =
            (0..PARTITIONS).map(|_| None).collect();
        let (mut longest, mut reserved) = (0, 0u64);
        let mut fill = || -> Result<bool, String> {
            for first in (0..len).step_by(MOVE_BATCH) {
                stop_for_test('M');
                if self.stop_due() {
                    return Ok(true);
                }
                let count = MOVE_BATCH.min(len - first);
                let rows: Vec<EncodedState> = if table.exact_on_disk() {
                    table.read_run(first, count)?
                } else {
                    (first..first + count)
                        .map(|id| table.get(id))
                        .collect::<Result<_, _>>()?
                };
                let added: u64 = rows
                    .iter()
                    .map(|key| 20 + 4 * u64::from(ids) + key.as_bytes().len() as u64)
                    .sum();
                spill.reserve(added, len)?;
                reserved += added;
                for (at, key) in rows.into_iter().enumerate() {
                    let id = u32::try_from(first + at)
                        .map_err(|_| "a state ID of the seen set is over u32".to_string())?;
                    let fp = fp_word(self.seen.key_fingerprint(&key));
                    let q = partition(fp);
                    if buckets[q].is_none() {
                        let path = files.try_file_name(&spill.path, "move", q)?;
                        let file = File::create(&path).map_err(|error| {
                            format!("cannot create the seen file {}: {error}", path.display())
                        })?;
                        buckets[q] = Some((
                            path,
                            BufWriter::new(super::io_sites::Counted {
                                inner: file,
                                site: super::io_sites::WSite::SeenMove,
                            }),
                            0,
                        ));
                    }
                    let (path, out, entries) = buckets[q].as_mut().unwrap();
                    let key = key.as_bytes();
                    longest = longest.max(key.len());
                    out.write_all(&fp.to_le_bytes())
                        .and_then(|()| out.write_all(&(key.len() as u32).to_le_bytes()))
                        .and_then(|()| out.write_all(key))
                        .and_then(|()| {
                            if ids {
                                out.write_all(&id.to_le_bytes())
                            } else {
                                Ok(())
                            }
                        })
                        .map_err(|error| {
                            format!("cannot write the seen file {}: {error}", path.display())
                        })?;
                    *entries += 1;
                }
            }
            Ok(false)
        };
        let filled = fill();
        let mut stopped = matches!(filled, Ok(true));
        let mut result = filled.map(|_| ());
        let mut made = Vec::new();
        for (q, bucket) in buckets.iter_mut().enumerate() {
            let Some((path, out, entries)) = bucket.take() else {
                continue;
            };
            if result.is_ok() && !stopped {
                stop_for_test('R');
                stopped = self.stop_due();
            }
            if result.is_ok() && !stopped {
                let refused = fault_now("move-disk-limit").then(|| {
                    "spill disk limit reached at the move of the seen set (test fault)".to_string()
                });
                let run = out
                    .into_inner()
                    .map_err(|error| {
                        format!("cannot write the seen file {}: {error}", path.display())
                    })
                    .and_then(|_| refused.map_or(Ok(()), Err))
                    .and_then(|()| read_bucket(&path, entries, ids))
                    .and_then(|entries| {
                        let name = files.try_file_name(&spill.path, "run", q)?;
                        self.write_key_run((spill, len), name, q, entries, ids)
                    });
                match run {
                    Ok(meta) => made.push((q, meta)),
                    Err(error) => result = Err(error),
                }
            }
            let _ = fs::remove_file(&path);
        }
        spill.release(reserved);
        if result.is_err() || stopped {
            for (_, meta) in &made {
                let _ = fs::remove_file(&meta.path);
                spill.release(meta.bytes);
            }
        }
        let left = || {
            fs::read_dir(&spill.path)
                .into_iter()
                .flatten()
                .flatten()
                .filter(|entry| {
                    let name = entry.file_name().to_string_lossy().to_string();
                    name.starts_with("move-") || name.starts_with("run-")
                })
                .count()
        };
        if let Err(error) = result {
            crate::observe::engine_event(
                "seen_move_failed",
                || serde_json::json!({ "files_left": left() }),
            );
            return Err(error);
        }
        if stopped {
            crate::observe::engine_event(
                "seen_move_stopped",
                || serde_json::json!({ "states": len, "runs_removed": made.len(), "files_left": left() }),
            );
            return Ok(None);
        }
        self.seen.recent_clear();
        Ok(Some((made, longest)))
    }

    pub(super) fn sweep_exact(
        &self,
        shared: &mut Shared<'model>,
    ) -> Result<Vec<(usize, RunMeta)>, String> {
        if self.seen_disk.files.lock_any().ids {
            let entries = self.seen.recent_pinned_sorted_ids()?;
            self.sweep_exact_entries(
                shared,
                entries,
                true,
                |entry| entry.0,
                |(fp, key, id)| (fp, key, id),
            )
        } else {
            let entries = self.seen.recent_pinned_sorted()?;
            self.sweep_exact_entries(
                shared,
                entries,
                false,
                |entry| entry.0,
                |(fp, key)| (fp, key, NO_ID),
            )
        }
    }

    fn sweep_exact_entries<E>(
        &self,
        shared: &mut Shared<'model>,
        mut entries: Vec<E>,
        ids: bool,
        fp_of: impl Fn(&E) -> Fingerprint,
        split: impl Fn(E) -> (Fingerprint, EncodedState, u32),
    ) -> Result<Vec<(usize, RunMeta)>, String> {
        if !entries.is_empty() && fault_now("sweep-drop") {
            let dropped = entries.remove(0);
            self.note_sweep_drop(partition(fp_word(fp_of(&dropped))));
        }
        let held = shared.graph.states.len();
        let spill = shared.graph.spill.as_mut().expect("a spill folder");
        let mut files = self.seen_disk.files.lock_any();
        let mut made: Vec<(usize, RunMeta)> = Vec::new();
        let mut entries = entries.into_iter().peekable();
        let mut result = Ok(());
        while let Some(first) = entries.peek() {
            let q = partition(fp_word(fp_of(first)));
            let written = (|| {
                let mut part = Vec::new();
                while let Some(entry) =
                    entries.next_if(|entry| partition(fp_word(fp_of(entry))) == q)
                {
                    let (fp, key, id) = split(entry);
                    if ids && id == NO_ID {
                        return Err(format!(
                            "the seen set on disk lost an ID: count 5: R pins the fingerprint \
                             {:032x} with no ID",
                            fp_word(fp)
                        ));
                    }
                    part.try_reserve(1)
                        .map_err(|e| format!("seen sweep run entries allocation failed: {e}"))?;
                    let mut copied = Vec::new();
                    copied
                        .try_reserve_exact(key.as_bytes().len())
                        .map_err(|e| format!("seen sweep key copy allocation failed: {e}"))?;
                    copied.extend_from_slice(key.as_bytes());
                    part.push(RunEntry {
                        fp: fp_word(fp),
                        key: Some(copied),
                        id,
                    });
                }
                made.try_reserve(1)
                    .map_err(|e| format!("seen sweep run list allocation failed: {e}"))?;
                let name = files.try_file_name(&spill.path, "run", q)?;
                if fault_now("sweep-write") {
                    Err("seen sweep publication failed (test fault)".to_string())
                } else {
                    self.write_key_run((spill, held), name, q, part, ids)
                }
            })();
            match written {
                Ok(meta) => made.push((q, meta)),
                Err(error) => {
                    result = Err(error);
                    break;
                }
            }
        }
        if let Err(error) = result {
            for (_, meta) in &made {
                let _ = fs::remove_file(&meta.path);
                spill.release(meta.bytes);
            }
            return Err(error);
        }
        Ok(made)
    }
}

fn entry_key(entry: &RunEntry) -> &[u8] {
    entry.key.as_deref().unwrap_or_default()
}

fn read_bucket(path: &Path, count: u64, ids: bool) -> Result<Vec<RunEntry>, String> {
    let bytes = fs::read(path)
        .map_err(|error| format!("cannot read the seen file {}: {error}", path.display()))?;
    let cut = || {
        format!(
            "the seen file {} is damaged: it ends inside an entry",
            path.display()
        )
    };
    let mut entries = Vec::with_capacity(count as usize);
    let mut at = 0;
    while at < bytes.len() {
        let head = bytes.get(at..at + 20).ok_or_else(cut)?;
        let fp = u128::from_le_bytes(head[..16].try_into().unwrap());
        let length = u32::from_le_bytes(head[16..].try_into().unwrap()) as usize;
        let key = bytes.get(at + 20..at + 20 + length).ok_or_else(cut)?;
        let id = if ids {
            let id = bytes
                .get(at + 20 + length..at + 24 + length)
                .ok_or_else(cut)?;
            u32::from_le_bytes(id.try_into().unwrap())
        } else {
            NO_ID
        };
        entries.push(RunEntry {
            fp,
            key: Some(key.to_vec()),
            id,
        });
        at += 20 + length + 4 * usize::from(ids);
    }
    if entries.len() as u64 != count {
        return Err(format!(
            "the seen set on disk lost a state at its move: {} entries read from {} against {count} \
             written",
            entries.len(),
            path.display()
        ));
    }
    entries.sort_unstable();
    if let Some(pair) = entries.windows(2).find(|pair| pair[0] == pair[1]) {
        return Err(format!(
            "the seen set holds a state twice at its move (fingerprint {:032x})",
            pair[0].fp
        ));
    }
    Ok(entries)
}
