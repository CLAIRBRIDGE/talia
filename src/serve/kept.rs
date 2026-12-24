use super::checking::CheckKey;
use super::grid_route::KeptGrid;
use super::*;
use crate::source_record::{self, SourceFile};
use serde_json::value::RawValue;
use std::{collections::BTreeMap, sync::OnceLock};

const LIMIT: usize = 8;

const PAGE_GRAPH_LIMIT: usize = 3_000_000;

type GridSlot = Arc<OnceLock<Result<Option<Arc<KeptGrid>>, String>>>;
pub(super) type AnswerSlot = Arc<Mutex<BTreeMap<String, String>>>;

type Stamp = Option<(SystemTime, u64)>;

struct Entry {
    run: u64,
    revision: u64,
    selection: plan::SelectionRequest,
    key: CheckKey,
    report: Arc<trace::Report>,
    decision_flow: Option<decision::Flow>,
    grid: GridSlot,
    refinement: AnswerSlot,
}

pub(super) struct Cached {
    pub report: trace::Report,
    pub run: u64,
    pub decision_flow: Option<decision::Flow>,
}

impl Entry {
    fn cached(&self) -> Cached {
        Cached {
            report: trace::Report::clone(&self.report),
            run: self.run,
            decision_flow: self.decision_flow.clone(),
        }
    }

    fn is(&self, selection: &plan::SelectionRequest, key: CheckKey) -> bool {
        &self.selection == selection && self.key == key
    }
}

#[derive(Default)]
pub(super) struct KeptResults {
    entries: Mutex<Vec<Entry>>,
    runs: std::sync::atomic::AtomicU64,
    file: Mutex<Option<(PathBuf, u64)>>,
    file_grid: Mutex<Option<(Stamp, GridSlot)>>,
}

pub(super) type Fields = BTreeMap<String, Box<RawValue>>;

type Files<'a> = [(&'a str, &'a str)];

fn read_fields(file: &Path, files: &Files) -> Result<Fields, String> {
    let mut fields = read_report(file)?;
    check_record(file, fields.remove("sources"), files)?;
    Ok(fields)
}

pub(super) fn read_report(file: &Path) -> Result<Fields, String> {
    let name = file.display();
    let text = fs::read_to_string(file).map_err(|error| format!("cannot read {name}: {error}"))?;
    let not_a_report =
        || format!("{name} is not a talia-check-v1 report; write it with `talia check --json`");
    let mut fields: Fields =
        serde_json::from_str(&text).map_err(|error| {
            match serde_json::from_str::<serde::de::IgnoredAny>(&text) {
                Ok(_) => not_a_report(),
                Err(_) => format!("{name} is not JSON: {error}"),
            }
        })?;
    let format = fields
        .get("format")
        .and_then(|format| serde_json::from_str::<String>(format.get()).ok());
    let jobs = fields
        .get("jobs")
        .and_then(|jobs| serde_json::from_str::<Vec<serde_json::Value>>(jobs.get()).ok());
    let (Some("talia-check-v1"), Some(jobs)) = (format.as_deref(), jobs) else {
        return Err(not_a_report());
    };
    let scenarios = jobs
        .iter()
        .filter(|job| job.get("reason").and_then(|reason| reason.as_str()) != Some("not selected"))
        .filter_map(|job| job.get("scenario")?.as_str())
        .collect::<std::collections::BTreeSet<_>>()
        .len();
    if scenarios > 1
        || fields
            .get("graph")
            .is_some_and(|graph| graph.get() == "null")
    {
        fields.remove("graph");
    }
    if scenarios > 1 {
        fields.remove("graph_dir");
        fields.remove("graph_run");
    }
    Ok(fields)
}

pub(super) fn check_record(
    file: &Path,
    record: Option<Box<RawValue>>,
    files: &Files,
) -> Result<(), String> {
    let name = file.display();
    let record = record.ok_or_else(|| {
        format!(
            "{name} has no record of the model's source (`sources`); write it again with \
             `talia check --json`"
        )
    })?;
    let record: Vec<SourceFile> = serde_json::from_str(record.get())
        .map_err(|error| format!("the record `sources` of {name} cannot be read: {error}"))?;
    match source_record::difference(&record, files) {
        None => Ok(()),
        Some(why) => Err(format!(
            "{name} is the result of another version of the model: {why}. The page shows no \
             result from it; run the check again"
        )),
    }
}

fn folder_of_run(folder: &Path, run: &str, files: &Files) -> Result<bool, String> {
    #[derive(Deserialize)]
    struct Record {
        run: Option<String>,
        sources: Option<Box<RawValue>>,
    }
    let meta = folder.join(crate::graph_file::META_FILE);
    let text = fs::read_to_string(&meta)
        .map_err(|error| format!("cannot read {}: {error}", meta.display()))?;
    let record: Record = serde_json::from_str(&text)
        .map_err(|error| format!("{} is not a graph file: {error}", meta.display()))?;
    if record.run.as_deref() != Some(run) {
        return Ok(false);
    }
    check_record(&meta, record.sources, files).map(|()| true)
}

pub(super) fn read_report_file(
    file: &Path,
    graph_on_server: bool,
    files: &Files,
) -> Result<String, String> {
    let mut fields = read_fields(file, files)?;
    if graph_on_server {
        if fields.remove("graph").is_some() || fields.contains_key("graph_dir") {
            fields.insert("graph_kept".into(), raw(&true));
        }
    } else if fields
        .get("graph")
        .is_some_and(|graph| compact_len(graph.get()) > PAGE_GRAPH_LIMIT)
        || (!fields.contains_key("graph") && fields.contains_key("graph_dir"))
    {
        fields.remove("graph");
        fields.insert("graph_omitted".into(), raw(&"too_many_states"));
    }
    fields.insert("protocol".into(), raw(&PROTOCOL));
    fields.insert("cached".into(), raw(&true));
    fields.insert("report_file".into(), raw(&file.display().to_string()));
    Ok(json(&fields))
}

fn graph_folder(
    file: &Path,
    dir: &RawValue,
    run: Option<Box<RawValue>>,
    files: &Files,
) -> Result<PathBuf, String> {
    let dir: PathBuf = serde_json::from_str::<String>(dir.get())
        .map_err(|error| format!("graph_dir is not a path: {error}"))?
        .into();
    let run = run
        .and_then(|run| serde_json::from_str::<String>(run.get()).ok())
        .ok_or_else(|| {
            format!(
                "{} names a graph folder but no run (`graph_run`); write it again with \
                 `talia check --json --graph-dir`",
                file.display()
            )
        })?;
    let parent = file.parent().unwrap_or(Path::new(""));
    let mut tried: Vec<PathBuf> = Vec::new();
    for folder in [
        dir.is_relative().then(|| parent.join(&dir)),
        Some(dir.clone()),
        dir.file_name().map(|name| parent.join(name)),
    ]
    .into_iter()
    .flatten()
    {
        if tried.contains(&folder) || !folder.is_dir() {
            continue;
        }
        if folder_of_run(&folder, &run, files)? {
            return Ok(folder);
        }
        tried.push(folder);
    }
    Err(if tried.is_empty() {
        format!("the graph folder {} does not exist", dir.display())
    } else {
        let tried: Vec<String> = tried
            .iter()
            .map(|folder| folder.display().to_string())
            .collect();
        format!(
            "no graph folder of run {run} of {}: {} hold another run",
            file.display(),
            tried.join(", ")
        )
    })
}

fn compact_len(text: &str) -> usize {
    let (mut length, mut quoted, mut escaped) = (0, false, false);
    for byte in text.bytes() {
        if quoted {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                quoted = false;
            }
        } else if byte == b'"' {
            quoted = true;
        } else if matches!(byte, b' ' | b'\n' | b'\r' | b'\t') {
            continue;
        }
        length += 1;
    }
    length
}

impl KeptResults {
    pub(super) fn set_file(&self, file: Option<PathBuf>, revision: u64) {
        *self.file.lock().unwrap() = file.map(|file| (file, revision));
    }

    fn current_file(&self, revision: u64) -> Option<PathBuf> {
        let file = self.file.lock().unwrap();
        let (file, shown_for) = file.as_ref()?;
        (*shown_for == revision).then(|| file.clone())
    }

    pub(super) fn file_response(
        &self,
        revision: u64,
        graph_on_server: bool,
        files: &Files,
    ) -> Option<Result<String, String>> {
        let file = self.current_file(revision)?;
        Some(read_report_file(&file, graph_on_server, files))
    }

    pub(super) fn find(
        &self,
        revision: u64,
        selection: &plan::SelectionRequest,
        key: CheckKey,
    ) -> Option<Cached> {
        let entries = self.entries.lock().unwrap();
        entries
            .iter()
            .find(|entry| entry.revision == revision && entry.is(selection, key))
            .map(Entry::cached)
    }

    pub(super) fn holds_run(&self, revision: u64, run: u64) -> bool {
        let entries = self.entries.lock().unwrap();
        entries
            .iter()
            .any(|entry| entry.revision == revision && entry.run == run)
    }

    pub(super) fn newest(&self, revision: u64) -> Option<(plan::SelectionRequest, bool, Cached)> {
        let entries = self.entries.lock().unwrap();
        entries
            .iter()
            .rev()
            .find(|entry| entry.revision == revision)
            .map(|entry| {
                let found = entry.cached();
                (entry.selection.clone(), entry.key.graph, found)
            })
    }

    #[cfg(test)]
    pub(super) fn keep(
        &self,
        revision: u64,
        selection: &plan::SelectionRequest,
        key: CheckKey,
        report: &trace::Report,
    ) -> Option<u64> {
        self.keep_result(revision, selection, key, report, None)
    }

    pub(super) fn keep_result(
        &self,
        revision: u64,
        selection: &plan::SelectionRequest,
        key: CheckKey,
        report: &trace::Report,
        decision_flow: Option<decision::Flow>,
    ) -> Option<u64> {
        if report.stopped.is_some()
            || report.jobs.iter().any(|job| {
                matches!(
                    job.actual,
                    trace::Actual::Timeout | trace::Actual::ToolError
                )
            })
        {
            return None;
        }
        let run = self.runs.fetch_add(1, Ordering::Relaxed) + 1;
        let mut entries = self.entries.lock().unwrap();
        entries.retain(|entry| entry.revision == revision && !entry.is(selection, key));
        if entries.len() == LIMIT {
            entries.remove(0);
        }
        entries.push(Entry {
            run,
            revision,
            selection: selection.clone(),
            key,
            report: Arc::new(report.clone()),
            decision_flow,
            grid: GridSlot::default(),
            refinement: AnswerSlot::default(),
        });
        Some(run)
    }

    pub(super) fn refinement(
        &self,
        revision: u64,
        selection: &plan::SelectionRequest,
        run: Option<u64>,
    ) -> Option<(Arc<trace::Report>, AnswerSlot)> {
        let entries = self.entries.lock().unwrap();
        entries
            .iter()
            .rev()
            .filter(|entry| {
                entry.revision == revision
                    && run.is_none_or(|run| entry.run == run)
                    && &entry.selection == selection
            })
            .max_by_key(|entry| (entry.key.graph, entry.run))
            .map(|entry| (Arc::clone(&entry.report), Arc::clone(&entry.refinement)))
    }

    pub(super) fn grid(
        &self,
        revision: u64,
        selection: &plan::SelectionRequest,
        (file, run): (Option<bool>, Option<u64>),
        files: &Files,
    ) -> Option<Result<Arc<KeptGrid>, String>> {
        let found = if file == Some(true) {
            None
        } else {
            let entries = self.entries.lock().unwrap();
            entries
                .iter()
                .find(|entry| {
                    entry.revision == revision
                        && run.is_none_or(|run| entry.run == run)
                        && &entry.selection == selection
                        && entry.key.graph
                        && entry.report.graph.is_some()
                })
                .map(|entry| (Arc::clone(&entry.report), Arc::clone(&entry.grid)))
        };
        let made = match found {
            Some((report, slot)) => slot
                .get_or_init(|| {
                    KeptGrid::new(&json(&report.graph)).map(|grid| Some(Arc::new(grid)))
                })
                .clone(),
            None if file == Some(false) || run.is_some() => return None,
            None => {
                let (file, slot) = self.file_slot(revision)?;
                slot.get_or_init(|| {
                    let mut fields = read_fields(&file, files)?;
                    let grid = match (fields.remove("graph"), fields.remove("graph_dir")) {
                        (Some(graph), _) => KeptGrid::new(graph.get())?,
                        (None, Some(dir)) => {
                            let run = fields.remove("graph_run");
                            KeptGrid::from_folder(&graph_folder(&file, &dir, run, files)?)?
                        }
                        (None, None) => return Ok(None),
                    };
                    Ok(Some(Arc::new(grid)))
                })
                .clone()
            }
        };
        made.transpose()
    }

    fn file_slot(&self, revision: u64) -> Option<(PathBuf, GridSlot)> {
        let file = self.current_file(revision)?;
        let stamp: Stamp = fs::metadata(&file)
            .ok()
            .and_then(|metadata| Some((metadata.modified().ok()?, metadata.len())));
        let mut known = self.file_grid.lock().unwrap();
        let same = known
            .as_ref()
            .filter(|(at, _)| stamp.is_some() && *at == stamp)
            .map(|(_, slot)| Arc::clone(slot));
        let slot = same.unwrap_or_else(|| {
            let slot = GridSlot::default();
            *known = Some((stamp, Arc::clone(&slot)));
            slot
        });
        Some((file, slot))
    }
}

#[cfg(test)]
#[path = "kept_tests.rs"]
pub(super) mod tests;
