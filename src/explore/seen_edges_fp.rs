use super::encode::{encode_entries, write_encoded};
use super::merge::{Merge, Order};
use super::pass::{Env, count_error, remove_file};
use super::sweep::Bucket;
use super::*;

pub(super) struct FpRows {
    pub(super) out: Option<Out>,
    path: PathBuf,
    blocks: u64,
    bytes: u64,
    segments: Vec<Segment>,
    next_edge: u64,
}

impl FpRows {
    pub(super) fn create(path: PathBuf, direct: bool) -> Result<Self, String> {
        Ok(Self {
            out: Some(Out::create(path.clone(), direct)?),
            path,
            blocks: 0,
            bytes: 0,
            segments: Vec::new(),
            next_edge: 0,
        })
    }

    pub(super) fn file(&self) -> (&Path, u64) {
        (&self.path, self.bytes)
    }
}

pub(super) fn join<X>(
    spool: &mut EdgeSpool,
    env: &mut Env<'_, X>,
    mut rows: Vec<Cand>,
    pushed: u64,
) -> Result<(), String> {
    let started = crate::clock::Instant::now();
    rows.sort_unstable_by_key(|row| (row.position, row.t));
    spool.join_parts[1] += started.elapsed().as_nanos() as u64;
    let exact = env.exact;
    let held = env.held;
    let fp_rows = spool.fp.as_mut().expect("a spool by fingerprint");
    let base = fp_rows.next_edge;
    let started = crate::clock::Instant::now();
    let mut scratch = Vec::new();
    let made = encode_entries(rows.len(), fp_rows.blocks, &mut scratch, |n| {
        let cand = &rows[n];
        let packed = cand.key.as_ref().map_or(&[][..], EncodedState::as_bytes);
        let key = if exact {
            [&[0u8; 4][..], split(cand).1]
        } else {
            [packed, &[][..]]
        };
        (0, cand.position, cand.t, base + n as u64, Some(key))
    });
    spool.join_parts[0] += started.elapsed().as_nanos() as u64;
    let started = crate::clock::Instant::now();
    let fp_rows = spool.fp.as_mut().expect("a spool by fingerprint");
    let out = fp_rows.out.as_mut().expect("an open rows file");
    let segment = write_encoded(
        out,
        env.spill(),
        held,
        (&mut fp_rows.blocks, &mut fp_rows.bytes),
        &scratch,
        (made, rows.len() as u64),
    )?;
    fp_rows.segments.push(segment);
    fp_rows.next_edge += rows.len() as u64;
    spool.join_parts[2] += started.elapsed().as_nanos() as u64;
    let started = crate::clock::Instant::now();
    let key_of = |n: u32| split(&rows[n as usize]).0;
    let mut order: Vec<(u128, u32)> = rows
        .iter()
        .enumerate()
        .map(|(n, cand)| (cand.fp, n as u32))
        .collect();
    order.sort_unstable();
    spool.join_parts[3] += started.elapsed().as_nanos() as u64;
    let started = crate::clock::Instant::now();
    let mut written = 0u64;
    let mut at = 0;
    while at < order.len() {
        let q = partition(order[at].0);
        let end = at + order[at..].partition_point(|row| partition(row.0) == q);
        scratch.clear();
        let made = encode_entries(end - at, spool.blocks, &mut scratch, |k| {
            let (fp, n) = order[at + k];
            (
                fp,
                0,
                0,
                base + u64::from(n),
                exact.then(|| [key_of(n), &[][..]]),
            )
        });
        let out = spool.out.as_mut().expect("an open edge spool");
        let segment = write_encoded(
            out,
            env.spill(),
            held,
            (&mut spool.blocks, &mut spool.bytes),
            &scratch,
            (made, (end - at) as u64),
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

pub(super) fn event(
    mode: &'static str,
    rows: u64,
    ns: [u64; 3],
    bytes: [u64; 3],
    (twins, splits): (u64, u64),
    parts: [u64; 5],
) {
    crate::observe::engine_event("edge_pass", || {
        serde_json::json!({
            "mode": mode, "rows": rows,
            "join_ms": ns[0] as f64 / 1e6, "targets_ms": ns[1] as f64 / 1e6, "deliver_ms": ns[2] as f64 / 1e6,
            "bytes_a": bytes[0], "bytes_b": bytes[1], "bytes_ids": bytes[2], "twin_targets": twins, "bucket_splits": splits,
            "join_parts_ms": parts.map(|ns| ns as f64 / 1e6),
        })
    });
}

struct IdsFile {
    file: File,
    path: PathBuf,
    bytes: u64,
}

pub(super) fn resolve<X>(
    spool: EdgeSpool,
    env: &mut Env<'_, X>,
    level: usize,
    ids: &mut dyn IdLookup,
    deliver: &mut dyn FnMut(&mut X, EdgeResolved) -> Result<(), String>,
) -> Result<EdgeEnd, SeenError> {
    let EdgeSpool {
        out,
        path,
        bytes,
        segments,
        written,
        fp,
        join_ns,
        join_parts,
        ..
    } = spool;
    let mut fp = fp.expect("a spool by fingerprint");
    let total: u64 = written.iter().sum();
    let listed: u64 = segments
        .iter()
        .flatten()
        .map(|segment| segment.entries)
        .sum();
    let rows_listed: u64 = fp.segments.iter().map(|segment| segment.entries).sum();
    let mut ids_file: Option<IdsFile> = None;
    let ended = (|| {
        out.expect("an open edge spool").finish()?;
        fp.out.take().expect("an open rows file").finish()?;
        if listed != total {
            return Err(count_error(6, "rows in the segments", listed, total).into());
        }
        if rows_listed != total || fp.next_edge != total {
            return Err(count_error(6, "rows in the rows file", rows_listed, total).into());
        }
        let path_ids = env.spill().path.join(format!("edgeids-{level:06}"));
        let file = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path_ids)
            .map_err(|error| format!("cannot make {}: {error}", path_ids.display()))?;
        let held = env.held;
        env.spill().reserve(total * 4, held)?;
        let made = ids_file.insert(IdsFile {
            file,
            path: path_ids,
            bytes: total * 4,
        });
        let started = crate::clock::Instant::now();
        let (mut twins, mut splits) = (0u64, 0u64);
        if resolve_targets(
            &path,
            &segments,
            total,
            env,
            ids,
            made,
            (&mut twins, &mut splits),
        )? == EdgeEnd::Stopped
        {
            return Ok(EdgeEnd::Stopped);
        }
        let targets_ns = started.elapsed().as_nanos() as u64;
        let started = crate::clock::Instant::now();
        let delivered = deliver_rows(&fp, made, env, deliver)?;
        if delivered != total {
            return Err(count_error(7, "rows delivered", delivered, total).into());
        }
        event(
            "fingerprint",
            total,
            [join_ns, targets_ns, started.elapsed().as_nanos() as u64],
            [bytes, fp.bytes, made.bytes],
            (twins, splits),
            join_parts,
        );
        Ok(EdgeEnd::Delivered(delivered))
    })();
    (env.set_live)(0);
    drop(fp.out.take());
    remove_file(env.spill(), &path, bytes);
    let (rows_path, rows_bytes) = fp.file();
    remove_file(env.spill(), rows_path, rows_bytes);
    if let Some(made) = ids_file {
        remove_file(env.spill(), &made.path, made.bytes);
    }
    ended
}

fn resolve_targets<X>(
    path: &Path,
    segments: &[Vec<Segment>],
    total: u64,
    env: &mut Env<'_, X>,
    ids: &mut dyn IdLookup,
    made: &IdsFile,
    (twins, splits): (&mut u64, &mut u64),
) -> Result<EdgeEnd, SeenError> {
    let input = File::open(path)
        .map_err(|error| format!("cannot open the edge spool {}: {error}", path.display()))?;
    let range = ((env.budget / 4) as u64).max(if cfg!(test) { 1 } else { 1 << 22 });
    let mut bucket = Bucket::default();
    let share = sweep::share(env.budget);
    let (set_live, stop, exact) = (env.set_live, env.stop, env.exact);
    let mut first = 0u64;
    while first < total {
        let end = (first + range).min(total);
        let mut found = vec![u32::MAX; (end - first) as usize];
        let mut settle = |bucket: &mut Bucket, found: &mut Vec<u32>| -> Result<bool, SeenError> {
            ids.restart();
            set_live(bucket.owned_bytes().saturating_add(found.len() * 4));
            stop_for_test('V');
            if stop() {
                return Ok(true);
            }
            bucket.sort(exact);
            bucket.answer(exact, first, ids, found, twins)?;
            Ok(false)
        };
        for part in segments.iter().filter(|part| !part.is_empty()) {
            for segment in part {
                let range = first..end;
                let mut on_full = |bucket: &mut Bucket| {
                    *splits += 1;
                    settle(bucket, &mut found)
                };
                if bucket.load(&input, path, *segment, exact, &range, share, &mut on_full)? {
                    return Ok(EdgeEnd::Stopped);
                }
            }
            if settle(&mut bucket, &mut found)? {
                return Ok(EdgeEnd::Stopped);
            }
        }
        if found.contains(&u32::MAX) {
            return Err(count_error(
                7,
                "rows resolved",
                found.iter().filter(|id| **id != u32::MAX).count() as u64,
                end - first,
            )
            .into());
        }
        let mut bytes = Vec::with_capacity(found.len() * 4);
        for id in &found {
            bytes.extend_from_slice(&id.to_le_bytes());
        }
        write_ids(made, first * 4, &bytes)?;
        first = end;
    }
    Ok(EdgeEnd::Delivered(total))
}

fn write_ids(made: &IdsFile, offset: u64, bytes: &[u8]) -> Result<(), String> {
    #[cfg(unix)]
    let wrote = {
        use std::os::unix::fs::FileExt;
        super::io_sites::count_write(super::io_sites::WSite::EdgeIds, bytes.len());
        made.file.write_all_at(bytes, offset)
    };
    #[cfg(not(unix))]
    let wrote = {
        let mut file = &made.file;
        file.seek(SeekFrom::Start(offset))
            .and_then(|_| file.write_all(bytes))
    };
    wrote.map_err(|error| format!("cannot write {}: {error}", made.path.display()))
}

struct IdsReader<'f> {
    made: &'f IdsFile,
    pages: HashMap<u64, Vec<u32>>,
}

const IDS_PAGE: u64 = 16 * 1024;
const IDS_PAGES_KEPT: usize = 512;

impl IdsReader<'_> {
    fn id(&mut self, edge: u64) -> Result<u32, String> {
        let page = edge / IDS_PAGE;
        if !self.pages.contains_key(&page) {
            if self.pages.len() >= IDS_PAGES_KEPT {
                self.pages.clear();
            }
            let start = page * IDS_PAGE * 4;
            let length = (self.made.bytes - start).min(IDS_PAGE * 4) as usize;
            let mut bytes = vec![0u8; length];
            super::super::blocks::read_at(&self.made.file, &mut bytes, start, &self.made.path)?;
            self.pages.insert(
                page,
                bytes
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|&word| u32::from_le_bytes(word))
                    .collect(),
            );
        }
        Ok(self.pages[&page][(edge % IDS_PAGE) as usize])
    }
}

fn deliver_rows<X>(
    rows: &FpRows,
    made: &IdsFile,
    env: &mut Env<'_, X>,
    deliver: &mut dyn FnMut(&mut X, EdgeResolved) -> Result<(), String>,
) -> Result<u64, SeenError> {
    let input = File::open(&rows.path)
        .map_err(|error| format!("cannot open the edge rows {}: {error}", rows.path.display()))?;
    let mut merge = Merge::with_order(&input, &rows.path, &rows.segments, Order::Source, true)?;
    (env.set_live)(merge.owned_bytes());
    let mut reader = IdsReader {
        made,
        pages: HashMap::default(),
    };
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
        let payload = split(&cand).1.into();
        deliver(
            &mut *env.ctx,
            EdgeResolved {
                source: cand.position,
                t: cand.t,
                target: reader.id(cand.token)?,
                payload,
            },
        )?;
        delivered += 1;
    }
    Ok(delivered)
}
