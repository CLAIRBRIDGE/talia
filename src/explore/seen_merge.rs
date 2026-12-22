use super::super::runs::{KIND_FP_KEY, PAGE, RunReader, RunWriter};
use super::*;
use crate::explore::worker_panic::LockAny;

pub(in super::super) const TIER_RUNS: usize = 8;

impl<'model> Search<'_, 'model> {
    pub(super) fn merge_tiers(
        &self,
        q: usize,
        runs: &mut Vec<RunMeta>,
    ) -> Result<(u64, u64), String> {
        let (mut merges, mut shared) = (0, 0);
        loop {
            let Some(tier) = (0..32u32)
                .find(|tier| runs.iter().filter(|run| run.tier == *tier).count() >= TIER_RUNS)
            else {
                return Ok((merges, shared));
            };
            let inputs: Vec<usize> = runs
                .iter()
                .enumerate()
                .filter(|(_, run)| run.tier == tier)
                .map(|(index, _)| index)
                .take(TIER_RUNS)
                .collect();
            let (merged, equal) =
                self.merge_runs(q, inputs.iter().map(|index| &runs[*index]), tier + 1)?;
            shared += equal;
            let mut index = 0;
            let mut removed = Vec::new();
            runs.retain(|run| {
                let keep = !inputs.contains(&index);
                index += 1;
                if !keep {
                    removed.push((run.path.clone(), run.bytes));
                }
                keep
            });
            if fault_now("merge-drop-run") {
                removed.push((merged.path.clone(), merged.bytes));
            } else {
                runs.push(merged);
            }
            for (path, bytes) in removed {
                self.remove_seen_file(&path, bytes);
            }
            merges += 1;
        }
    }

    fn merge_runs<'r>(
        &self,
        q: usize,
        inputs: impl Iterator<Item = &'r RunMeta>,
        tier: u32,
    ) -> Result<(RunMeta, u64), String> {
        let inputs: Vec<&RunMeta> = inputs.collect();
        let entries: u64 = inputs.iter().map(|run| run.entries).sum();
        let kind = inputs[0].kind;
        let input_bytes: u64 = inputs.iter().map(|run| run.bytes).sum();
        let bytes = if kind == KIND_FP_KEY {
            super::super::exact::kind3_bound(input_bytes, entries)
        } else {
            input_bytes + 2 * PAGE as u64
        };
        let reserved = if fault_now("merge-disk-limit") {
            Err("spill disk limit reached at a merge of the seen set (test fault)".to_string())
        } else {
            self.reserve_disk(bytes)
        };
        if let Err(error) = reserved {
            crate::observe::engine_event("seen_merge_failed", || {
                serde_json::json!({
                    "partition": q,
                    "inputs_kept": inputs.iter().all(|run| run.path.exists()),
                })
            });
            return Err(error);
        }
        let paths = {
            let mut files = self.seen_disk.files.lock_any();
            let folder = inputs[0].path.parent().expect("a run in the spill folder");
            files.try_file_name(folder, "run", q)
        }
        .and_then(|path| {
            let writer_path = try_clone_path(&path)?;
            Ok((path, writer_path))
        });
        let (path, writer_path) = match paths {
            Ok(paths) => paths,
            Err(error) => {
                self.release_disk(bytes);
                return Err(error);
            }
        };
        let written = write_merged(
            &inputs,
            writer_path,
            q as u16,
            entries,
            direct_io::wanted(self.options),
            tier,
            |_, _| {},
            || false,
        );
        match written {
            Ok((meta, equal)) => {
                self.release_disk(bytes - meta.bytes);
                Ok((meta, equal))
            }
            Err(error) => {
                let _ = fs::remove_file(&path);
                self.release_disk(bytes);
                Err(error)
            }
        }
    }
}

pub(in super::super) fn write_merged(
    inputs: &[&RunMeta],
    path: PathBuf,
    partition: u16,
    entries: u64,
    direct: bool,
    tier: u32,
    mut observe: impl FnMut(&RunWriter, usize),
    mut stopped: impl FnMut() -> bool,
) -> Result<(RunMeta, u64), String> {
    let mut readers = Vec::with_capacity(inputs.len());
    let mut heads = Vec::with_capacity(inputs.len());
    for run in inputs {
        let mut reader = RunReader::open(run)?;
        heads.push(reader.next()?);
        readers.push(reader);
    }
    let mut writer = RunWriter::create(path, inputs[0].kind, partition, entries, direct)?;
    let entries_backing = readers
        .iter()
        .map(RunReader::entry_backing_bytes)
        .sum::<usize>();
    let reader_backing = entries_backing
        + readers.capacity() * std::mem::size_of::<RunReader<'_>>()
        + heads.capacity() * std::mem::size_of_val(&heads[0]);
    observe(&writer, reader_backing);
    let mut equal = 0;
    let mut last_fp = None;
    let mut written = 0usize;
    while let Some(next) = heads
        .iter()
        .enumerate()
        .filter_map(|(at, head)| head.as_ref().map(|head| (head, at)))
        .min()
        .map(|(_, at)| at)
    {
        if written.is_multiple_of(1 << 16) && stopped() {
            return Err("seen sweep stopped during run compaction".into());
        }
        let entry = heads[next].take().expect("a head");
        heads[next] = readers[next].next()?;
        equal += u64::from(last_fp == Some(entry.fp));
        last_fp = Some(entry.fp);
        writer.push(entry)?;
        written = written.wrapping_add(1);
    }
    Ok((writer.finish(tier)?, equal))
}

pub(super) fn rotational(search: &Search<'_, '_>) -> bool {
    static ROTATIONAL: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ROTATIONAL.get_or_init(|| {
        #[cfg(target_os = "linux")]
        {
            use std::os::unix::fs::MetadataExt;
            let shared = search.shared.lock_any();
            let Some(spill) = shared.graph.spill.as_ref() else {
                return false;
            };
            let Ok(device) = fs::metadata(&spill.path).map(|meta| meta.dev()) else {
                return false;
            };
            let (major, minor) = (libc::major(device), libc::minor(device));
            let base = PathBuf::from(format!("/sys/dev/block/{major}:{minor}"));
            for flag in [
                base.join("queue/rotational"),
                base.join("../queue/rotational"),
            ] {
                if let Ok(text) = fs::read_to_string(flag) {
                    return text.trim() == "1";
                }
            }
            false
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = search;
            false
        }
    })
}
