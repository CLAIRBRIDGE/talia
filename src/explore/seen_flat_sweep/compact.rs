use super::*;

pub(super) fn compact(
    files: &mut Files,
    spill: &mut NativeSpill,
    states: usize,
    part: usize,
    direct: bool,
    observed: &mut SweepObservation,
    mut stop: impl FnMut() -> bool,
) -> Result<(), SeenError> {
    let runs = &files.runs[part];
    let tier = (0..22)
        .find(|&tier| runs.iter().filter(|run| run.tier == tier).count() >= TIER_RUNS)
        .ok_or("seen run directory has no tier to compact")?;
    let mut matches = runs.iter().enumerate().filter(|(_, run)| run.tier == tier);
    let indices: [usize; TIER_RUNS] = std::array::from_fn(|_| matches.next().unwrap().0);
    let entries = indices
        .iter()
        .try_fold(0u64, |sum, &at| sum.checked_add(runs[at].entries))
        .ok_or("seen merged run count overflow")?;
    let kind = runs[indices[0]].kind;
    let bytes = fixed_bytes(kind, entries).ok_or("seen merged run exceeds its u32 page count")?;
    let (path, keep) = private_path(files, spill, states, part, bytes)?;
    let runs = &mut files.runs[part];
    let inputs = indices.map(|at| &runs[at]);
    let stopped = Cell::new(false);
    let written = write_merged(
        &inputs,
        path,
        part as u16,
        entries,
        direct,
        tier + 1,
        |writer, readers| {
            let (transport, index) = writer.fp_backing_bytes();
            observed.measure(0, transport + readers, index + keep.capacity(), 0, 0);
        },
        || {
            stopped.set(stop());
            stopped.get()
        },
    );
    let (merged, _) = match written {
        Ok(written) => written,
        Err(error) => {
            let (message, left) = rollback(spill, &[(keep, bytes)], error);
            return if stopped.get() && left == 0 {
                Err(SeenError::Stopped)
            } else {
                Err(message.into())
            };
        }
    };
    let mut removed: [Option<RunMeta>; TIER_RUNS] = std::array::from_fn(|_| None);
    for (position, at) in indices.into_iter().rev().enumerate() {
        removed[position] = Some(runs.remove(at));
    }
    runs.push(merged);
    let mut first_error = None;
    for old in removed.into_iter().flatten() {
        if let Err(error) = unlink(spill, &old.path, old.bytes, false) {
            first_error.get_or_insert(error);
        }
    }
    first_error.map_or(Ok(()), |error| Err(error.into()))
}
