use super::super::confirm::merge::{TIER_RUNS, write_merged};
use super::super::runs::{KIND_FP_KEY, RunEntry, RunWriter};
use super::super::{SPILL_ID, damage_file};
use super::*;
use std::fs;
use std::sync::atomic::Ordering;

struct Directory {
    files: Files,
    path: PathBuf,
}

impl Directory {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "talia-seen-filter-{}-{}",
            std::process::id(),
            SPILL_ID.fetch_add(1, Ordering::Relaxed),
        ));
        fs::create_dir(&path).unwrap();
        let files = Files {
            runs: (0..PARTITIONS).map(|_| Vec::new()).collect(),
            ..Files::default()
        };
        Self { files, path }
    }

    fn add(&mut self, part: usize, fps: &[u128]) {
        let path = self.files.try_file_name(&self.path, "run", part).unwrap();
        let mut writer =
            RunWriter::create(path, KIND_FP, part as u16, fps.len() as u64, false).unwrap();
        for &fp in fps {
            writer
                .push(RunEntry {
                    fp,
                    key: None,
                    id: crate::explore::visited::NO_ID,
                })
                .unwrap();
        }
        self.files.runs[part].push(writer.finish(0).unwrap());
    }

    fn build(&self, capacity: u64) -> SeenFilter {
        SeenFilter::build(
            FilterSize::for_listed_capacity(capacity).unwrap(),
            &self.files,
            usize::MAX,
            || false,
        )
        .unwrap()
        .unwrap()
    }
}

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn assert_no_false_no(filter: &SeenFilter, files: &Files) {
    for (part, runs) in files.runs.iter().enumerate() {
        let view = filter.cover(part, runs).unwrap();
        for run in runs {
            let mut reader = RunReader::open(run).unwrap();
            while let Some(entry) = reader.next().unwrap() {
                assert_eq!(view.query(entry.fp), Answer::Maybe, "listed {:x}", entry.fp);
            }
        }
    }
}

#[test]
fn fixed_global_capacity_and_admission() {
    let mut directory = Directory::new();
    directory.add(0, &(0..60).collect::<Vec<_>>());
    let size = FilterSize::for_listed_capacity(60).unwrap();
    assert_eq!(
        FilterSize::for_listed_capacity(1_000_000_000)
            .unwrap()
            .block_bytes(),
        1_250_000_896
    );
    assert!(FilterSize::for_listed_capacity(0).is_none());
    assert!(
        SeenFilter::build(size, &directory.files, size.block_bytes(), || false)
            .unwrap()
            .is_none()
    );
    let filter = directory.build(60);
    assert!(filter.owned_bytes() > size.block_bytes());
    assert_no_false_no(&filter, &directory.files);
    assert_eq!(
        filter
            .cover(0, &directory.files.runs[0])
            .unwrap()
            .query(1 << 64),
        Answer::Maybe
    );
    directory.add(1, &[1 << 120]);
    let resplit = filter
        .resplit(
            FilterSize::for_listed_capacity(20_000).unwrap(),
            &directory.files,
            usize::MAX,
            || false,
        )
        .unwrap()
        .unwrap();
    assert_no_false_no(&resplit, &directory.files);
    directory.files.runs[1].clear();
    let filter = directory.build(60);
    directory.add(1, &[1 << 120]);
    assert!(
        filter
            .advance(&directory.files, usize::MAX, || false)
            .unwrap()
            .is_none()
    );
}

#[test]
fn a_later_pin_flush_invalidates_an_admission_time_no() {
    let mut directory = Directory::new();
    let fp = 3 << 120;
    directory.add(0, &[0, 1]);
    let filter = directory.build(100);
    assert_eq!(
        filter.cover(3, &directory.files.runs[3]).unwrap().query(fp),
        Answer::No
    );

    directory.add(3, &[fp]);
    assert!(filter.cover(3, &directory.files.runs[3]).is_none());
    assert!(filter.cover(0, &directory.files.runs[0]).is_some());
    let chunk = ChunkFilter::new(Box::new(filter), &directory.files);
    assert!(!chunk.excludes(fp));
    assert!(!chunk.excludes(0));
    assert!((2..1024).any(|key| chunk.excludes(key)));
    let filter = chunk.into_filter();
    let filter = filter
        .advance(&directory.files, usize::MAX, || false)
        .unwrap()
        .unwrap();
    assert_no_false_no(&filter, &directory.files);
    let view = filter.cover(3, &directory.files.runs[3]).unwrap();
    assert_eq!(view.query(fp), Answer::Maybe);
    assert!((1..1024).any(|lo| view.query(fp | lo) == Answer::No));
}

#[test]
fn tier_rollover_reseals_the_actual_replacement() {
    let mut directory = Directory::new();
    for n in 0..TIER_RUNS {
        directory.add(0, &[n as u128]);
    }
    let filter = directory.build(100);
    let path = directory
        .files
        .try_file_name(&directory.path, "run", 0)
        .unwrap();
    let inputs: Vec<_> = directory.files.runs[0].iter().collect();
    let (merged, _) = write_merged(
        &inputs,
        path,
        0,
        TIER_RUNS as u64,
        false,
        1,
        |_, _| {},
        || false,
    )
    .unwrap();
    drop(inputs);
    for run in directory.files.runs[0].drain(..) {
        fs::remove_file(run.path).unwrap();
    }
    directory.files.runs[0].push(merged);
    assert!(filter.cover(0, &directory.files.runs[0]).is_none());
    let filter = filter
        .advance(&directory.files, usize::MAX, || false)
        .unwrap()
        .unwrap();
    assert_no_false_no(&filter, &directory.files);
}

#[test]
fn an_equal_count_replacement_is_not_the_sealed_run() {
    let mut directory = Directory::new();
    directory.add(0, &[0]);
    let filter = directory.build(100);
    let old = directory.files.runs[0].pop().unwrap();
    directory.add(0, &[1]);
    assert!(filter.cover(0, &directory.files.runs[0]).is_none());
    assert_eq!(old.entries, directory.files.runs[0][0].entries);
    damage_file(&directory.files.runs[0][0].path, PAGE as u64 + 40);
    let result = filter.advance(&directory.files, usize::MAX, || false);
    assert!(matches!(result, Err(SeenError::Failure(message)) if message.contains("checksum")));
}

#[test]
fn a_missing_listed_file_cannot_supply_a_filter() {
    let mut directory = Directory::new();
    directory.add(0, &[0]);
    fs::remove_file(&directory.files.runs[0][0].path).unwrap();
    let size = FilterSize::for_listed_capacity(100).unwrap();
    let result = SeenFilter::build(size, &directory.files, usize::MAX, || false);
    assert!(matches!(result, Err(SeenError::Failure(message)) if message.contains("cannot open")));
}

#[test]
fn exact_keys_and_a_stopped_update_cannot_supply_a_filter() {
    let mut directory = Directory::new();
    let path = directory
        .files
        .try_file_name(&directory.path, "run", 0)
        .unwrap();
    let mut writer = RunWriter::create(path, KIND_FP_KEY, 0, 2, false).unwrap();
    for key in [vec![0], vec![1; 9000]] {
        writer
            .push(RunEntry {
                fp: 5,
                key: Some(key),
                id: crate::explore::visited::NO_ID,
            })
            .unwrap();
    }
    directory.files.runs[0].push(writer.finish(0).unwrap());
    let size = FilterSize::for_listed_capacity(100).unwrap();
    let exact = SeenFilter::build(size, &directory.files, usize::MAX, || false);
    assert!(matches!(exact, Err(SeenError::Failure(message)) if message.contains("kind")));

    directory.files.runs[0].clear();
    directory.add(0, &[0]);
    let filter = directory.build(100);
    directory.add(0, &[1]);
    assert!(matches!(
        filter.advance(&directory.files, usize::MAX, || true),
        Err(SeenError::Stopped)
    ));
}
