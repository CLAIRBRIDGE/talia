use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use talia::tla_input::cfg::{Cfg, Constant, Value};
use talia::tla_input::judge::{Options, Outcome, tlc_alone};

#[derive(Clone, Debug)]
pub(super) enum End {
    Invariant(String),
    Deadlock,
}

#[derive(Clone, Debug)]
pub(super) struct Replay {
    pub tla: PathBuf,
    pub cfg: Cfg,
    pub declare: Vec<String>,
    pub init: String,
    pub next: String,
    pub variables: Vec<String>,
    pub states: Vec<Vec<String>>,
    pub end: End,
}

pub(super) const MODULE: &str = "TaliaTraceCheck";
const STEP: &str = "taliaTraceStep";

impl Replay {
    pub(super) fn module(&self) -> String {
        let root = self.tla.file_stem().unwrap().to_string_lossy();
        let mut text = format!("---- MODULE {MODULE} ----\nEXTENDS {root}\n");
        if !self.declare.is_empty() {
            text.push_str(&format!("CONSTANTS {}\n", self.declare.join(", ")));
        }
        text.push_str(&format!("VARIABLE {STEP}\n"));
        let assign = |state: &[String], prime: &str| -> String {
            self.variables
                .iter()
                .zip(state)
                .map(|(variable, value)| format!(" /\\ {variable}{prime} = {value}"))
                .collect()
        };
        let first = self.states.first().map(Vec::as_slice).unwrap_or_default();
        text.push_str(&format!(
            "TaliaTraceInit == {STEP} = \"s1\"{} /\\ {}\n",
            assign(first, ""),
            self.init
        ));
        text.push_str("TaliaTraceNext ==\n");
        let mut steps: Vec<String> = self
            .states
            .iter()
            .enumerate()
            .skip(1)
            .map(|(index, state)| {
                format!(
                    "({STEP} = \"s{index}\" /\\ {STEP}' = \"s{}\"{} /\\ {})",
                    index + 1,
                    assign(state, "'"),
                    self.next
                )
            })
            .collect();
        let last = format!("{STEP} = \"s{}\"", self.states.len());
        if let End::Deadlock = self.end {
            steps.push(format!(
                "({last} /\\ ~(ENABLED {}) /\\ {STEP}' = \"dead\" /\\ UNCHANGED <<{}>>)",
                self.next,
                self.variables.join(", ")
            ));
        }
        if steps.is_empty() {
            let all: Vec<&str> = std::iter::once(STEP)
                .chain(self.variables.iter().map(String::as_str))
                .collect();
            steps.push(format!(
                "({STEP} = \"s0\" /\\ UNCHANGED <<{}>>)",
                all.join(", ")
            ));
        }
        for step in steps {
            text.push_str(&format!("    \\/ {step}\n"));
        }
        let end = match &self.end {
            End::Invariant(name) => format!("~({last} /\\ ~({name}))"),
            End::Deadlock => format!("{STEP} # \"dead\""),
        };
        text.push_str(&format!("TaliaTraceEnd == {end}\n====\n"));
        text
    }

    pub(super) fn cfg_text(&self) -> String {
        let mut cfg = self.cfg.clone();
        let place = talia::tla_input::Place::new(&cfg.file, 1, 1);
        let last = talia::tla_input::Place::new(&cfg.file, usize::MAX, 1);
        for name in &self.declare {
            cfg.constants.push(Constant::Value(
                name.clone(),
                Value::Model(name.clone()),
                last.clone(),
            ));
        }
        cfg.specification = None;
        cfg.init = Some(("TaliaTraceInit".into(), place.clone()));
        cfg.next = Some(("TaliaTraceNext".into(), place));
        cfg.symmetry = None;
        cfg.view = None;
        talia::tla_input::cfg::write(&cfg, &["TaliaTraceEnd"], &[], false)
    }

    pub(super) fn run(&self) -> Result<Outcome, String> {
        static SERIAL: AtomicUsize = AtomicUsize::new(0);
        let folder = std::env::temp_dir().join(format!(
            "talia-tlc-replay-{}-{}",
            std::process::id(),
            SERIAL.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).map_err(|error| error.to_string())?;
        let source = self.tla.parent().ok_or("a spec with no folder")?;
        for entry in std::fs::read_dir(source).map_err(|error| error.to_string())? {
            let path = entry.map_err(|error| error.to_string())?.path();
            if path.is_file() && path.extension().is_some_and(|ext| ext == "tla") {
                std::fs::copy(&path, folder.join(path.file_name().unwrap()))
                    .map_err(|error| error.to_string())?;
            }
        }
        let module = folder.join(format!("{MODULE}.tla"));
        std::fs::write(&module, self.module()).map_err(|error| error.to_string())?;
        let options = Options {
            talia: PathBuf::from(env!("CARGO_BIN_EXE_talia")),
            workers: 1,
            timeout: std::time::Duration::from_secs(120),
            tlc_heap_mb: 1024,
            force_isolated: false,
        };
        let launcher = super::super::judge_store::folder()
            .map(|_| Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/tlc-store.sh"));
        let outcome = tlc_alone(&module, &self.cfg_text(), &options, launcher.as_deref());
        let _ = std::fs::remove_dir_all(&folder);
        outcome
    }
}

pub(super) fn accepted(outcome: &Outcome) -> bool {
    outcome.verdict == "violated"
        && outcome
            .detail
            .contains("Invariant TaliaTraceEnd is violated")
}
