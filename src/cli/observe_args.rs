use super::*;

/// What a run records about itself. Neither option changes a result or the TLA+ text.
#[derive(Args, Clone, Default)]
pub(super) struct ObserveArgs {
    /// Write a JSON profile (talia-profile-v1) of each phase to FILE: load, parse, check,
    /// lowering, each TLA+ emitter pass, print, and the native engine. Each phase has its
    /// time and exact node and byte counts. Times are informative; counts repeat exactly.
    #[arg(long, value_name = "FILE")]
    pub(super) profile: Option<PathBuf>,
    /// Write each rewrite of the TLA+ emitter to FILE as JSON lines (talia-emitter-log-v1):
    /// the rule, the source place, the node before and after, and for each pass a check that
    /// the log explains every change of the text.
    #[arg(long, value_name = "FILE")]
    pub(super) emitter_log: Option<PathBuf>,
}

impl ObserveArgs {
    pub(super) fn begin(&self, command: &str) -> Option<talia::observe::Session> {
        let session = (self.profile.is_some() || self.emitter_log.is_some())
            .then(|| talia::observe::begin(self.profile.is_some(), self.emitter_log.is_some()));
        if let (Some(session), Some(path)) = (&session, &self.profile) {
            talia::observe::keep_profile_for_last_resort(session, path, command);
        }
        session
    }

    pub(super) fn finish(
        &self,
        session: Option<talia::observe::Session>,
        command: &str,
    ) -> Result<(), String> {
        talia::observe::forget_profile_for_last_resort();
        talia::observe::end();
        let Some(session) = session else {
            return Ok(());
        };
        if let Some(path) = &self.profile {
            let json = session.profile_json(command);
            let text = serde_json::to_string_pretty(&json).map_err(|e| e.to_string())? + "\n";
            fs::write(path, text)
                .map_err(|error| format!("cannot write {}: {error}", path.display()))?;
            if let Some((phase, own, total)) = session.top() {
                eprintln!(
                    "profile: top phase {phase}, {:.1} ms of {:.1} ms ({})",
                    own as f64 / 1e6,
                    total as f64 / 1e6,
                    path.display()
                );
            }
        }
        if let Some(path) = &self.emitter_log {
            fs::write(path, session.logs().concat())
                .map_err(|error| format!("cannot write {}: {error}", path.display()))?;
        }
        Ok(())
    }
}

#[derive(Args, Clone, Default)]
pub(super) struct EngineLogArgs {
    /// Write the events of the run to FILE as JSON lines (talia-engine-log-v1): each level,
    /// spill, publication batch and liveness check of the native engine, and each child
    /// process and temporary folder that the run starts and ends.
    #[arg(long, value_name = "FILE")]
    pub(super) engine_log: Option<PathBuf>,
    /// Add to the engine log the counters that cost work on each state: the time of state
    /// encoding, the skipped and evaluated checks, and the hits of the action cache. They
    /// slow the search, so the times of the log are no longer those of a plain run.
    #[arg(long, requires = "engine_log")]
    pub(super) engine_log_counters: bool,
}

impl EngineLogArgs {
    pub(super) fn begin(&self) -> Result<(), String> {
        match &self.engine_log {
            Some(path) => talia::observe::begin_engine_log(path, "check", self.engine_log_counters),
            None => Ok(()),
        }
    }

    pub(super) fn finish(&self) -> Result<(), String> {
        let clean = talia::observe::account::check_at_exit();
        let written = talia::observe::end_engine_log();
        clean.and(written)
    }
}
