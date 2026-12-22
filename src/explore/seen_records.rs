use super::*;
use crate::explore::worker_panic::LockAny;

pub(in crate::explore) enum Kind {
    Deadlock,
    State(checks::Checked),
    Step {
        name: String,
        successor: EncodedState,
        label: u32,
    },
}

pub(in crate::explore) struct Record {
    pub(in crate::explore) key: (u32, i64, u8),
    pub(in crate::explore) id: usize,
    pub(in crate::explore) kind: Kind,
}

impl Record {
    pub(super) fn owned_bytes(&self) -> usize {
        match &self.kind {
            Kind::Deadlock => 0,
            Kind::State(checked) => checked
                .properties
                .capacity()
                .saturating_mul(std::mem::size_of::<String>())
                .saturating_add(
                    checked
                        .properties
                        .iter()
                        .fold(0usize, |sum, name| sum.saturating_add(name.capacity())),
                ),
            Kind::Step {
                name, successor, ..
            } => name.capacity().saturating_add(successor.allocated_bytes()),
        }
    }

    pub(in crate::explore) fn new(position: u32, t: Option<u32>, id: usize, kind: Kind) -> Self {
        let order = match kind {
            Kind::Deadlock => 0,
            Kind::State(_) => 1,
            Kind::Step { .. } => 2,
        };
        Self {
            key: (position, t.map_or(-1, i64::from), order),
            id,
            kind,
        }
    }
}

impl<'model> Search<'_, 'model> {
    pub(in crate::explore) fn record_stops(&self, record: &Record) -> bool {
        let stops = |name: &str| {
            self.options.stop_at_first
                && self.jobs.iter().any(|job| {
                    job.scenario == self.scenario
                        && job.property == name
                        && job.kind != "temporal"
                        && job.names.indexed_reach_parent(&job.property).is_none()
                })
        };
        match &record.kind {
            Kind::Deadlock => self.deadlock_job().is_some() && self.options.stop_at_first,
            Kind::State(checked) => {
                (!checked.structural && stops_structural(self))
                    || checked.properties.iter().any(|name| stops(name))
            }
            Kind::Step { name, .. } => stops(name),
        }
    }

    pub(in crate::explore) fn defer_record(&self, record: Record) {
        if self.record_stops(&record) {
            self.seen_disk.pending_stop.store(true, Ordering::Relaxed);
            self.note_stop_key(record.key.0, record.key.1);
        }
        self.seen_disk.files.lock_any().records.push(record);
    }

    pub(in crate::explore) fn replace_state_records(
        &self,
        changes: Vec<(usize, Option<checks::Checked>)>,
    ) {
        let mut files = self.seen_disk.files.lock_any();
        let ids: std::collections::HashSet<usize> = changes.iter().map(|(id, _)| *id).collect();
        files
            .records
            .retain(|record| !(matches!(record.kind, Kind::State(_)) && ids.contains(&record.id)));
        for (id, checked) in changes {
            if let Some(checked) = checked {
                files
                    .records
                    .push(Record::new(0, None, id, Kind::State(checked)));
            }
        }
        let stopping = files.records.iter().any(|record| self.record_stops(record));
        self.seen_disk
            .pending_stop
            .store(stopping, Ordering::Relaxed);
    }

    pub(in crate::explore) fn first_stopping_record(&self) -> Option<(u32, i64)> {
        let files = self.seen_disk.files.lock_any();
        files
            .records
            .iter()
            .filter(|record| self.record_stops(record))
            .map(|record| (record.key.0, record.key.1))
            .min()
    }

    pub(in crate::explore) fn record_count(&self) -> usize {
        self.seen_disk.files.lock_any().records.len()
    }

    pub(in crate::explore) fn retain_records(&self, keep: &mut dyn FnMut(&Record) -> bool) {
        self.seen_disk
            .files
            .lock()
            .unwrap()
            .records
            .retain(|record| keep(record));
    }

    pub(in crate::explore) fn map_records(&self, change: &mut dyn FnMut(&mut Record)) {
        for record in &mut self.seen_disk.files.lock_any().records {
            change(record);
        }
    }

    fn deadlock_job(&self) -> Option<&Job> {
        self.jobs.iter().find(|job| {
            job.scenario == self.scenario && !allows_deadlock(self.explorer.checked, &job.spec)
        })
    }

    pub(in crate::explore) fn record_deadlock(&self, id: usize, position: usize) {
        if self.seen_disk.is_on() || self.renum.is_some() {
            let position = self.record_position(id, position);
            self.defer_record(Record::new(position as u32, None, id, Kind::Deadlock));
            return;
        }
        let mut shared = self.shared.lock_any();
        self.apply_deadlock(&mut shared.graph, id);
    }

    fn apply_deadlock(&self, graph: &mut Graph<'model>, id: usize) {
        graph.deadlock.get_or_insert(id);
        if let Some(job) = self.deadlock_job() {
            self.stop_job(graph, job);
        }
    }

    pub(in crate::explore) fn record_checks(
        &self,
        id: usize,
        checked: Result<checks::Checked, RuntimeError>,
    ) {
        match checked {
            Err(error) => self.fail_kind(error, super::super::stop_trace::ErrorKind::Check, None),
            Ok(checked) => {
                if checked.structural && checked.properties.is_empty() {
                    return;
                }
                let mut shared = self.shared.lock_any();
                self.apply_checks(&mut shared.graph, id, checked);
            }
        }
    }

    fn apply_checks(&self, graph: &mut Graph<'model>, id: usize, checked: checks::Checked) {
        if !checked.structural {
            graph.structural_failure.get_or_insert(id);
            if let Some(job) = self
                .jobs
                .iter()
                .find(|job| job.scenario == self.scenario && job.kind == "structural")
            {
                self.stop_job(graph, job);
            }
        }
        let recording = !graph.stopped_always.is_empty();
        let mut properties_stopped = false;
        for name in checked.properties {
            if properties_stopped
                && !graph
                    .stopped_always
                    .contains_key(name.trim_end_matches('\0'))
            {
                continue;
            }
            if !search_setup::always_stop::publish(graph, &name) {
                continue;
            }
            let already_stopped = graph.stopped_job.is_some();
            graph.properties.entry(name.clone()).or_insert(id);
            if let Some(job) = self.jobs.iter().find(|job| {
                job.scenario == self.scenario
                    && job.property == name
                    && (!recording || job.kind != "temporal")
            }) {
                self.stop_job(graph, job);
                if !already_stopped && graph.stopped_job.is_some() {
                    if !recording {
                        break;
                    }
                    properties_stopped = true;
                }
            }
        }
    }

    pub(in crate::explore) fn apply_step(
        &self,
        graph: &mut Graph<'model>,
        name: &str,
        witness: StepWitness<'model>,
    ) {
        if !graph.step_properties.contains_key(name) {
            graph.step_properties.insert(name.to_string(), witness);
        }
        if let Some(job) = self
            .jobs
            .iter()
            .find(|job| job.scenario == self.scenario && job.property == name)
        {
            self.stop_job(graph, job);
        }
    }

    pub(in crate::explore) fn apply_records(&self, shared: &mut Shared<'model>) {
        let mut records = std::mem::take(&mut self.seen_disk.files.lock_any().records);
        if !records.is_empty() && self.seen_disk.pending_stop() && fault_now("records-lost") {
            records.clear();
        }
        self.seen_disk.pending_stop.store(false, Ordering::Relaxed);
        self.seen_disk.stop_key.store(0, Ordering::Relaxed);
        records.sort_by_key(|record| record.key);
        let graph = &mut shared.graph;
        let mut stopped_at: Option<(u32, i64)> = None;
        for record in records {
            let at = (record.key.0, record.key.1);
            if stopped_at.is_some_and(|stop| stop != at) {
                break;
            }
            let before = graph.stopped_job.is_some();
            match record.kind {
                Kind::Deadlock => self.apply_deadlock(graph, record.id),
                Kind::State(checked) => self.apply_checks(graph, record.id, checked),
                Kind::Step {
                    name,
                    successor,
                    label,
                } => {
                    let witness = StepWitness {
                        source: record.id,
                        successor: successor.decode_in(self.explorer),
                        label,
                    };
                    self.apply_step(graph, &name, witness);
                }
            }
            if !before && graph.stopped_job.is_some() {
                stopped_at = Some(at);
            }
        }
        if let Some(at) = stopped_at {
            self.note_stop_applied(shared, at);
        }
    }
}

fn stops_structural(search: &Search<'_, '_>) -> bool {
    search.options.stop_at_first
        && search
            .jobs
            .iter()
            .any(|job| job.scenario == search.scenario && job.kind == "structural")
}
