use super::*;
use talia::source_record::SourceFile;

#[derive(Args)]
pub(super) struct GraphArgs {
    /// Include the completed native graph when its JSON fits the graph size limit.
    #[arg(long)]
    pub(super) graph: bool,
    /// Write the completed native graph, of any size, to Parquet files in DIR, and name DIR
    /// in the report as `graph_dir` in place of `graph`.
    #[arg(long, value_name = "DIR", requires = "json")]
    pub(super) graph_dir: Option<PathBuf>,
    /// Record the SHA-256 hash of each source file in the report's `sources`, in place of its
    /// text, so that the report does not hold the model's source.
    #[arg(long = talia::source_record::NO_TEXT_FLAG, requires = "json")]
    pub(super) no_source_text: bool,
}

impl GraphArgs {
    pub(super) fn wanted(&self) -> bool {
        self.graph || self.graph_dir.is_some()
    }

    pub(super) fn limit(&self) -> Option<usize> {
        self.graph_dir
            .is_none()
            .then_some(talia::budget::GRAPH_JSON_LIMIT)
    }

    pub(super) fn finish(
        &self,
        report: &mut trace::Report,
        engine: &str,
        files: &[(String, String)],
    ) -> Finished {
        let sources = talia::source_record::record(
            files
                .iter()
                .map(|(name, text)| (name.as_str(), text.as_str())),
            !self.no_source_text,
        );
        let reason = |requested| {
            if self.wanted() {
                requested
            } else {
                "not_requested"
            }
        };
        if report.graph.is_none() && report.graph_omitted.is_none() {
            report.graph_omitted = Some(reason("incomplete").into());
        }
        if engine != "native" {
            report.graph = None;
            report.graph_omitted = Some(reason("engine").into());
        }
        let mut finished = Finished {
            sources,
            graph_run: None,
            write_error: None,
        };
        if let Some(dir) = &self.graph_dir
            && let Some(graph) = report.graph.take()
        {
            let run = talia::graph_file::run_id(&graph, &finished.sources);
            match talia::graph_file::write(dir, &graph, &finished.sources, &run) {
                Ok(()) => {
                    report.graph_dir = Some(dir.display().to_string());
                    finished.graph_run = Some(run);
                }
                Err(error) => {
                    report.graph_omitted = Some(if error == talia::graph_file::STOPPED {
                        stopped_graph()
                    } else {
                        "write_failed".into()
                    });
                    finished.write_error = Some(format!(
                        "the graph folder {} was not written: {error}",
                        dir.display()
                    ));
                }
            }
        } else if let Some(dir) = &self.graph_dir
            && matches!(
                report.graph_omitted.as_deref(),
                Some("memory_limit" | "interrupted")
            )
        {
            finished.write_error = Some(format!(
                "the graph folder {} was not written: the run stopped before its graph was made",
                dir.display()
            ));
        }
        finished
    }
}

pub(super) struct Finished {
    pub(super) sources: Vec<SourceFile>,
    pub(super) graph_run: Option<String>,
    pub(super) write_error: Option<String>,
}

impl Finished {
    pub(super) fn json(&self, json: String) -> String {
        let json = talia::source_record::with_sources(json, &self.sources);
        match &self.graph_run {
            Some(run) => talia::source_record::with_field(json, "graph_run", run),
            None => json,
        }
    }
}

fn stopped_graph() -> String {
    if trace::stopped_by_memory() {
        "memory_limit".into()
    } else {
        "interrupted".into()
    }
}
