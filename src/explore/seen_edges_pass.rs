use super::merge::{Merge, spool_order};
use super::*;

pub(super) struct Env<'a, X> {
    pub(super) ctx: &'a mut X,
    pub(super) spill_of: fn(&mut X) -> &mut NativeSpill,
    pub(super) held: usize,
    pub(super) direct: bool,
    pub(super) by_fp: bool,
    pub(super) exact: bool,
    pub(super) budget: usize,
    pub(super) set_live: &'a dyn Fn(usize),
    pub(super) stop: &'a dyn Fn() -> bool,
}

impl<X> Env<'_, X> {
    pub(super) fn spill(&mut self) -> &mut NativeSpill {
        (self.spill_of)(self.ctx)
    }
}

pub(super) fn count_error(count: u32, what: &str, left: u64, right: u64) -> String {
    format!("the seen set on disk lost an edge: count {count}: {left} {what} against {right}")
}

fn cand_bytes(cand: &Cand) -> usize {
    cand.bytes() + std::mem::size_of::<Cand>()
}

pub(super) fn write_segment(
    out: &mut Out,
    spill: &mut NativeSpill,
    held: usize,
    blocks: &mut u64,
    bytes_in: &mut u64,
    rows: &[Cand],
    scratch: &mut Vec<u8>,
) -> Result<Segment, String> {
    scratch.clear();
    let made = encode_blocks(rows, *blocks, scratch);
    spill.reserve(scratch.len() as u64, held)?;
    out.write(scratch)?;
    let segment = Segment {
        offset: *bytes_in,
        bytes: scratch.len() as u64,
        first_block: *blocks,
        entries: rows.len() as u64,
    };
    *blocks += made;
    *bytes_in += scratch.len() as u64;
    Ok(segment)
}

pub(super) fn remove_file(spill: &mut NativeSpill, path: &Path, bytes: u64) {
    if fs::remove_file(path).is_ok() {
        spill.release(bytes);
    }
}

pub(super) fn join<X>(
    state: &mut EdgeState,
    env: &mut Env<'_, X>,
    level: usize,
    handed: Vec<EdgeBuffers>,
) -> Result<(), String> {
    let started = crate::clock::Instant::now();
    let result = join_rows(state, env, level, handed);
    if let Some(spool) = state.spool.as_mut() {
        spool.join_ns += started.elapsed().as_nanos() as u64;
    }
    result
}

fn join_rows<X>(
    state: &mut EdgeState,
    env: &mut Env<'_, X>,
    level: usize,
    handed: Vec<EdgeBuffers>,
) -> Result<(), String> {
    let pushed: u64 = handed.iter().map(EdgeBuffers::pushed).sum();
    if pushed == 0 {
        return Ok(());
    }
    let mut rows: Vec<Cand> = Vec::new();
    let mut lost = fault("edge-lose-buffer");
    for mut buffer in handed {
        if std::mem::take(&mut lost) {
            continue;
        }
        rows.append(&mut buffer.rows);
    }
    if rows.len() as u64 != pushed {
        return Err(count_error(
            6,
            "rows taken at a join",
            rows.len() as u64,
            pushed,
        ));
    }
    if state.spool.is_none() {
        let path = env.spill().path.join(format!("edge-{level:06}"));
        state.spool = Some(EdgeSpool {
            out: Some(Out::create(path.clone(), env.direct)?),
            path,
            blocks: 0,
            bytes: 0,
            segments: vec![Vec::new(); PARTITIONS],
            written: vec![0; PARTITIONS],
            join_ns: 0,
            join_parts: [0; 5],
            fp: if env.by_fp {
                Some(FpRows::create(
                    env.spill().path.join(format!("edgerow-{level:06}")),
                    env.direct,
                )?)
            } else {
                None
            },
        });
    }
    let spool = state.spool.as_mut().unwrap();
    let started = crate::clock::Instant::now();
    if spool.fp.is_some() {
        return super::fp::join(spool, env, rows, pushed);
    }
    rows.sort_unstable_by(|left, right| {
        partition(left.fp)
            .cmp(&partition(right.fp))
            .then_with(|| spool_order(left, right))
    });
    spool.join_parts[3] += started.elapsed().as_nanos() as u64;
    let started = crate::clock::Instant::now();
    let mut scratch = Vec::new();
    let mut written = 0u64;
    let mut at = 0;
    while at < rows.len() {
        let q = partition(rows[at].fp);
        let end = at + rows[at..].partition_point(|row| partition(row.fp) == q);
        let out = spool.out.as_mut().expect("an open edge spool");
        let held = env.held;
        let segment = write_segment(
            out,
            env.spill(),
            held,
            &mut spool.blocks,
            &mut spool.bytes,
            &rows[at..end],
            &mut scratch,
        )?;
        spool.written[q] += segment.entries;
        written += segment.entries;
        if !fault("edge-drop-segment") {
            spool.segments[q].push(segment);
        }
        at = end;
    }
    spool.join_parts[4] += started.elapsed().as_nanos() as u64;
    if written != pushed {
        return Err(count_error(6, "rows written at a join", written, pushed));
    }
    Ok(())
}

pub(super) fn resolve<X>(
    spool: EdgeSpool,
    env: &mut Env<'_, X>,
    level: usize,
    ids: &mut dyn IdLookup,
    deliver: &mut dyn FnMut(&mut X, EdgeResolved) -> Result<(), String>,
) -> Result<EdgeEnd, SeenError> {
    if spool.fp.is_some() {
        return super::fp::resolve(spool, env, level, ids, deliver);
    }
    let EdgeSpool {
        out,
        path,
        bytes,
        segments,
        written,
        join_ns,
        join_parts,
        ..
    } = spool;
    let total: u64 = written.iter().sum();
    let listed: u64 = segments
        .iter()
        .flatten()
        .map(|segment| segment.entries)
        .sum();
    out.expect("an open edge spool").finish()?;
    let resolved_path = env.spill().path.join(format!("edgeres-{level:06}"));
    let mut resolved = Resolved {
        out: Some(Out::create(resolved_path.clone(), env.direct)?),
        blocks: 0,
        bytes: 0,
        segments: Vec::new(),
        rows: 0,
    };
    let ended = (|| {
        if listed != total {
            return Err(count_error(6, "rows in the segments", listed, total).into());
        }
        let started = crate::clock::Instant::now();
        if resolve_partitions(&path, &segments, env, ids, &mut resolved)? == EdgeEnd::Stopped {
            return Ok(EdgeEnd::Stopped);
        }
        let targets_ns = started.elapsed().as_nanos() as u64;
        if resolved.rows != total {
            return Err(count_error(7, "rows resolved", resolved.rows, total).into());
        }
        resolved.out.take().expect("an open file").finish()?;
        let started = crate::clock::Instant::now();
        let delivered = deliver_resolved(&resolved_path, &resolved, env, deliver)?;
        if delivered != total {
            return Err(count_error(7, "rows delivered", delivered, total).into());
        }
        super::fp::event(
            "sorted",
            total,
            [join_ns, targets_ns, started.elapsed().as_nanos() as u64],
            [bytes, resolved.bytes, 0],
            (0, 0),
            join_parts,
        );
        Ok(EdgeEnd::Delivered(delivered))
    })();
    (env.set_live)(0);
    drop(resolved.out.take());
    remove_file(env.spill(), &path, bytes);
    let resolved_bytes = resolved.bytes;
    remove_file(env.spill(), &resolved_path, resolved_bytes);
    ended
}

struct Resolved {
    out: Option<Out>,
    blocks: u64,
    bytes: u64,
    segments: Vec<Segment>,
    rows: u64,
}

impl Resolved {
    fn flush<X>(
        &mut self,
        env: &mut Env<'_, X>,
        pending: &mut Vec<Cand>,
        scratch: &mut Vec<u8>,
    ) -> Result<(), String> {
        if pending.is_empty() {
            return Ok(());
        }
        pending.sort_unstable_by_key(|row| (row.position, row.t));
        let out = self.out.as_mut().expect("an open file");
        let held = env.held;
        let segment = write_segment(
            out,
            env.spill(),
            held,
            &mut self.blocks,
            &mut self.bytes,
            pending,
            scratch,
        )?;
        self.rows += segment.entries;
        self.segments.push(segment);
        pending.clear();
        Ok(())
    }
}

fn resolve_partitions<X>(
    path: &Path,
    segments: &[Vec<Segment>],
    env: &mut Env<'_, X>,
    ids: &mut dyn IdLookup,
    resolved: &mut Resolved,
) -> Result<EdgeEnd, SeenError> {
    let input = File::open(path)
        .map_err(|error| format!("cannot open the edge spool {}: {error}", path.display()))?;
    let (mut pending, mut pending_bytes) = (Vec::<Cand>::new(), 0usize);
    let mut scratch = Vec::new();
    let (mut batch, mut answers) = (Vec::<Cand>::new(), Vec::new());
    for part in segments.iter().filter(|part| !part.is_empty()) {
        let mut merge = Merge::new(&input, path, part, false)?;
        loop {
            batch.clear();
            let mut batch_bytes = 0;
            while batch_bytes < env.budget / 2
                && let Some(cand) = merge.next()?
            {
                batch_bytes += cand_bytes(&cand);
                batch.push(cand);
            }
            if batch.is_empty() {
                break;
            }
            (env.set_live)(
                batch_bytes
                    .saturating_add(pending_bytes)
                    .saturating_add(merge.owned_bytes()),
            );
            stop_for_test('V');
            if (env.stop)() {
                return Ok(EdgeEnd::Stopped);
            }
            let queries: Vec<IdQuery<'_>> = batch
                .iter()
                .map(|cand| IdQuery {
                    fp: cand.fp,
                    key: env.exact.then(|| split(cand).0),
                })
                .collect();
            answers.clear();
            ids.lookup(&queries, &mut answers)?;
            drop(queries);
            if answers.len() != batch.len() {
                return Err(format!(
                    "the lookup of edge targets answered {} of {} queries",
                    answers.len(),
                    batch.len()
                )
                .into());
            }
            for (cand, answer) in batch.drain(..).zip(answers.drain(..)) {
                let Some(target) = answer else {
                    return Err(format!(
                        "an edge of the state at position {} (item {}) leads to a state that is \
                         not stored: count 7",
                        cand.position, cand.t
                    )
                    .into());
                };
                let row = Cand {
                    fp: u128::from(target),
                    position: cand.position,
                    t: cand.t,
                    token: 0,
                    key: Some(EncodedState::from_bytes(split(&cand).1.to_vec())),
                };
                pending_bytes += cand_bytes(&row);
                pending.push(row);
            }
            if pending_bytes >= env.budget / 2 {
                resolved.flush(env, &mut pending, &mut scratch)?;
                pending_bytes = 0;
            }
        }
    }
    resolved.flush(env, &mut pending, &mut scratch)?;
    Ok(EdgeEnd::Delivered(resolved.rows))
}

fn deliver_resolved<X>(
    path: &Path,
    resolved: &Resolved,
    env: &mut Env<'_, X>,
    deliver: &mut dyn FnMut(&mut X, EdgeResolved) -> Result<(), String>,
) -> Result<u64, SeenError> {
    let input = File::open(path)
        .map_err(|error| format!("cannot open the edge spool {}: {error}", path.display()))?;
    let mut merge = Merge::new(&input, path, &resolved.segments, true)?;
    (env.set_live)(merge.owned_bytes());
    let (mut delivered, mut last) = (0u64, None::<(u32, u32)>);
    while let Some(cand) = merge.next()? {
        stop_for_test('D');
        let at = (cand.position, cand.t);
        if last.is_some_and(|last| last >= at) {
            return Err(format!(
                "the edge (source {}, item {}) was spooled twice or delivered out of order",
                at.0, at.1
            )
            .into());
        }
        last = Some(at);
        let payload = cand
            .key
            .as_ref()
            .map_or(Box::default(), |key| key.as_bytes().into());
        deliver(
            &mut *env.ctx,
            EdgeResolved {
                source: cand.position,
                t: cand.t,
                target: u32::try_from(cand.fp).map_err(|_| "an edge target ID is over u32")?,
                payload,
            },
        )?;
        delivered += 1;
    }
    Ok(delivered)
}
