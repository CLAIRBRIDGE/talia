use super::*;

#[derive(Parser)]
#[command(
    name = "talia",
    about = ABOUT,
    disable_version_flag = true,
    help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}",
    after_help = "Use `talia <subcommand> --help` for command-specific usage."
)]
pub(super) struct Cli {
    #[arg(long, action = clap::ArgAction::SetTrue)]
    pub(super) version: bool,
    #[command(subcommand)]
    pub(super) command: Option<Command>,
}

#[derive(Subcommand)]
pub(super) enum Command {
    /// Setup installs the pinned TLC jar.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Setup(SetupArgs),
    /// Doctor reports the linked Z3 version and whether Java, TLC, Apalache and Lean are available.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Doctor,
    /// Upgrade installs a newer or selected published release side-by-side and updates the talia symlink.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Upgrade(UpgradeArgs),
    /// Initialize a Talia project in a directory.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Init(InitArgs),
    /// Add a Git dependency and update talia.lock.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Add(AddArgs),
    /// Remove unused dependencies and update talia.lock.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Tidy,
    /// Compile emits TLA+, isolated property configs, and a source manifest; --certify-translation gates publication on the scalar Lean certificate.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Compile(CompileArgs),
    /// Parse, check, and compile without writing artifacts.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Validate(ValidateArgs),
    /// Translate a TLA+ specification and its configuration into a Talia model.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Import(ImportArgs),
    /// Check runs every emitted job with the native engine by default, pinned TLC (--engine tlc), both with strict parity (--engine parity), or bounded Apalache, and reports source-level traces; --certify checks each counterexample trace with the Lean checker talia-ref; --certify-translation runs the scalar Lean certificate first.
    #[command(
        help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}",
        args_override_self = true
    )]
    Check(Box<CheckArgs>),
    /// Eval type-checks and evaluates a constant expression with the native evaluator.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Eval(EvalArgs),
    /// Fmt previews one file, checks a batch, or atomically rewrites it without requiring Python.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Fmt(FormatArgs),
    /// View emits a self-contained static state diagram or action data-flow fallback.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    View(ViewArgs),
    /// Serve hosts the live model and on-demand checks on 127.0.0.1, or on the address that --host names.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Serve(ServeArgs),
    /// Mcp gives agents the model and its checks over the Model Context Protocol on standard input and output.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Mcp(McpArgs),
    /// Lsp speaks the Language Server Protocol over standard input and output.
    #[command(help_template = "Usage: {usage}\n\n{about-with-newline}{all-args}")]
    Lsp,
}

#[derive(Args)]
pub(super) struct SetupArgs {
    /// Copy and verify an existing TLC jar.
    #[arg(long, value_name = "PATH")]
    pub(super) jar: Option<PathBuf>,
}

#[derive(Args)]
pub(super) struct UpgradeArgs {
    /// Check whether an update is available without modifying disk.
    #[arg(long)]
    pub(super) check: bool,
    /// Target a specific published version, with or without a leading `v` (for example `0.7.1` or `v0.7.1`).
    #[arg(long, value_name = "VERSION")]
    pub(super) version: Option<String>,
    /// Write the result as one JSON object instead of text.
    #[arg(long)]
    pub(super) json: bool,
}

#[derive(Args)]
pub(super) struct InitArgs {
    /// Directory to initialize; defaults to the current directory.
    #[arg(default_value = ".", value_name = "DIRECTORY")]
    pub(super) directory: PathBuf,
}

#[derive(Args)]
pub(super) struct AddArgs {
    /// Git URL, optionally followed by @<semver-tag> or @<commit-hash>.
    #[arg(required = true, value_name = "GIT-URL[@VERSION]")]
    pub(super) dependency: String,
}

#[derive(Clone, Copy, ValueEnum, PartialEq, Eq)]
pub(super) enum OptimizeArg {
    Auto,
    Off,
}

#[derive(Clone, Copy, ValueEnum)]
pub(super) enum Backend {
    Structured,
    Legacy,
}

#[derive(Args)]
pub(super) struct CompileArgs {
    /// Entry Talia source; dependencies are loaded through `use`.
    #[arg(required = true, value_name = "ENTRY")]
    pub(super) entry: PathBuf,
    /// New output directory; existing paths are refused.
    #[arg(long, required = true, value_name = "DIRECTORY")]
    pub(super) out: PathBuf,
    /// Generated TLA+ module name.
    #[arg(long, default_value = "Model", value_name = "NAME")]
    pub(super) module: String,
    #[arg(long, value_enum, default_value_t = Backend::Structured, hide = true)]
    pub(super) backend: Backend,
    /// Require the scalar Lean certificate of the translation before publishing artifacts.
    #[arg(long)]
    pub(super) certify_translation: bool,
    /// Disable constant temporal folding used to work around TLC 1.7.4.
    #[arg(long)]
    pub(super) no_fold_constant_eventually: bool,
    /// Keep double negations and negated temporal duals (disables a TLC 1.7.4 workaround).
    #[arg(long)]
    pub(super) no_simplify_temporal_negation: bool,
    #[command(flatten)]
    pub(super) facts: CompileFacts,
    #[command(flatten)]
    pub(super) observe: ObserveArgs,
}

#[derive(Args)]
pub(super) struct ValidateArgs {
    /// Entry Talia source; dependencies are loaded through `use`.
    #[arg(required = true, value_name = "ENTRY")]
    pub(super) entry: PathBuf,
    /// Generated TLA+ module name.
    #[arg(long, default_value = "Model", value_name = "NAME")]
    pub(super) module: String,
    #[arg(long, value_enum, default_value_t = Backend::Structured, hide = true)]
    pub(super) backend: Backend,
    /// Disable constant temporal folding used to work around TLC 1.7.4.
    #[arg(long)]
    pub(super) no_fold_constant_eventually: bool,
    /// Keep double negations and negated temporal duals (disables a TLC 1.7.4 workaround).
    #[arg(long)]
    pub(super) no_simplify_temporal_negation: bool,
}

#[derive(Clone, Copy, ValueEnum, PartialEq, Eq)]
pub(super) enum Engine {
    Tlc,
    Native,
    Apalache,
    Symbolic,
    Parity,
    ParitySymbolic,
}

impl Engine {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Tlc => "tlc",
            Self::Native => "native",
            Self::Apalache => "apalache",
            Self::Symbolic => "symbolic",
            Self::Parity => "parity",
            Self::ParitySymbolic => "parity-symbolic",
        }
    }
}

pub(super) fn visited_shards(value: &str) -> Result<usize, String> {
    let value = positive_usize(value)?;
    if value.is_power_of_two() && value <= talia::explore::MAX_VISITED_SHARDS {
        Ok(value)
    } else {
        Err(format!(
            "needs a power of two from 1 to {}",
            talia::explore::MAX_VISITED_SHARDS
        ))
    }
}

pub(super) fn eviction_threshold(value: &str) -> Result<f64, String> {
    let (low, high) = talia::memory::EVICTION_RANGE;
    match value.parse::<f64>() {
        Ok(ratio) if (low..=high).contains(&ratio) => Ok(ratio),
        _ => Err(format!("needs a ratio from {low:.2} to {high:.2}")),
    }
}

pub(super) fn positive_usize(value: &str) -> Result<usize, String> {
    let value = value
        .parse()
        .map_err(|_| "needs a positive integer".to_string())?;
    if value == 0 {
        Err("needs a positive integer".into())
    } else {
        Ok(value)
    }
}

pub(super) fn positive_budget(value: &str) -> Result<u64, String> {
    value
        .parse::<u64>()
        .ok()
        .filter(|n| *n > 0)
        .ok_or_else(|| "needs a positive integer".into())
}

pub(super) fn positive_u64(value: &str) -> Result<u64, String> {
    let value = value
        .parse()
        .map_err(|_| "needs positive integer seconds".to_string())?;
    if value == 0 {
        Err("needs positive integer seconds".into())
    } else {
        Ok(value)
    }
}

pub(super) fn host(value: &str) -> Result<std::net::IpAddr, String> {
    serve::parse_host(value)
}

pub(super) fn port(value: &str) -> Result<u16, String> {
    let value = value
        .parse()
        .map_err(|_| "needs an integer from 1 through 65535".to_string())?;
    if value == 0 {
        Err("needs an integer from 1 through 65535".into())
    } else {
        Ok(value)
    }
}

#[derive(Args)]
pub(super) struct CheckArgs {
    /// Entry Talia source; dependencies are loaded through `use`. A .tla entry is imported first.
    #[arg(required = true, value_name = "ENTRY")]
    pub(super) entry: PathBuf,
    /// The TLC model configuration of a .tla entry; by default the .cfg next to it.
    #[arg(long, value_name = "PATH")]
    pub(super) cfg: Option<PathBuf>,
    /// Select a scenario. Repeat to select a union.
    #[arg(long, value_name = "NAME")]
    pub(super) scenario: Vec<String>,
    /// Select a property. Repeat to select a union.
    #[arg(long, value_name = "NAME", conflicts_with = "inductive")]
    pub(super) property: Vec<String>,
    /// Prove a named invariant by induction (symbolic or Apalache engines).
    #[arg(long, value_name = "NAME")]
    pub(super) inductive: Option<String>,
    /// Checking engine.
    #[arg(long, value_enum, default_value_t = Engine::Native)]
    pub(super) engine: Engine,
    /// Native or TLC worker count.
    #[arg(long, value_parser = positive_usize, value_name = "N")]
    pub(super) workers: Option<usize>,
    /// Advanced: native visited-set shards, a power of two from 1 to 65536 (default 1024). More shards: less lock waiting with many workers. Fewer shards: less fixed memory.
    #[arg(long, value_parser = visited_shards, value_name = "N")]
    pub(super) visited_shards: Option<usize>,
    /// Advanced: the share of the memory limit at which the engine starts to move data to disk (default 0.75, from 0.10 to 0.95). The engine asks for the move when resident memory plus the merge that the move needs, which it predicts from the states its workers hold, passes this share; a lower ratio starts earlier and leaves more room for the work in progress. The first stop at the limit and the hard limit do not change. Speed, memory and disk only; results stay the same. The move starts at this share of the memory limit. With no `--memory-limit`, it starts at this share of RAM (of the cgroup limit when that is lower), and at this share of half of RAM for the native engine of a parity run.
    #[arg(long, value_parser = eviction_threshold, value_name = "RATIO")]
    pub(super) eviction_threshold: Option<f64>,
    /// Advanced: native recent-state sweep threshold in entries after the seen set moves to disk. Overrides the default memory budget; checked at batch joins. Smaller N writes more often and can save memory in exact mode; fingerprint mode keeps its allocation. Results stay the same.
    #[arg(long, value_parser = positive_usize, value_name = "N")]
    pub(super) recent_states: Option<usize>,
    /// Advanced: enable the disk fingerprint filter for up to N listed entries. Without this option the filter stays off.
    #[arg(long, value_parser = positive_usize, value_name = "N")]
    pub(super) seen_filter_entries: Option<usize>,
    /// Advanced: write and read the files of a search on disk with direct I/O (O_DIRECT, Linux), not through the page cache. Off by default. `--disable-opt direct-io` turns it off again and wins. Speed and I/O only: the verdict and the counts are the same.
    #[arg(long)]
    pub(super) direct_io: bool,
    /// Store new filter-No states during expansion (non-deterministic fingerprint search).
    #[arg(long, requires = "seen_filter_entries")]
    pub(super) seen_filter_direct: bool,
    /// Advanced: let the engine choose, before the search, the options that its model text can decide (today: the fingerprint scheme of a `--fingerprint` search; a `symmetric` spec uses the byte scheme). `auto` is the default; `off` keeps the fixed defaults. The choice is printed. Speed only: the verdict and the counts are the same.
    #[arg(long, value_enum, default_value_t = OptimizeArg::Auto, value_name = "MODE")]
    pub(super) optimize: OptimizeArg,
    /// Advanced: turn off one native optimization, to compare speed on a model or to work around a problem. Results do not change. Repeat to turn off more than one.
    #[arg(long, value_enum, value_name = "NAME")]
    pub(super) disable_opt: Vec<Optimization>,
    /// Turn on an experimental part: `tla-import` is required for a .tla entry.
    #[arg(long, value_enum, value_name = "NAME")]
    pub(super) experimental: Vec<Experimental>,
    #[command(flatten)]
    pub(super) facts: FactsArgs,
    /// Keep native reports repeatable across worker counts.
    #[arg(long)]
    pub(super) deterministic: bool,
    /// The default of the native search: keep a 128-bit fingerprint of each seen state; the
    /// report gives a reference calculation from the observed stored seen keys and names the
    /// hasher. It does not certify the run and is not the probability of a wrong result.
    /// Accepted for old scripts.
    #[arg(long, conflicts_with = "exact")]
    pub(super) fingerprint: bool,
    /// Native search: keep each seen state in full and compare full states, in place of
    /// fingerprints. No collision is possible; it takes more memory.
    #[arg(long)]
    pub(super) exact: bool,
    /// Stop native exploration after the first decided safety job.
    #[arg(long)]
    pub(super) stop_at_first: bool,
    /// Native only: the first event in search order decides each job, as on TLC.
    /// This can change results. By default native goes on after a deadlock.
    #[arg(long)]
    pub(super) tlc_parity: bool,
    /// Accept a result under a view that is not proved safe. The result stays
    /// marked "conditional on an unverified view" in the text and the JSON report.
    #[arg(long)]
    pub(super) unverified_view: bool,
    /// Check the model without the `view` of its specs, on every engine. For
    /// debugging a view; the results are the model's own.
    #[arg(long)]
    pub(super) no_view: bool,
    /// Test the constraint of the module of each instance: TLC in one more TLC run for
    /// each instance, Z3 and Apalache up to --length. A break gives a warning with the
    /// trace. The test changes no result and no exit code. A complete native search always
    /// tests it: on --engine native this flag changes nothing.
    #[arg(long = talia::trace::INSTANCE_CONSTRAINTS_FLAG)]
    pub(super) instance_constraints: bool,
    /// Total run memory budget in MB (default: 3/4 of the memory of the machine for every
    /// engine, half of that for each engine of a parity run; the memory is that of the cgroup
    /// when that is lower).
    ///
    /// With no flag, a native search starts to use disk at the budget and stops at 90% of the
    /// memory, and the run prints the limits of each engine when it starts.
    ///
    /// The native run or the active symbolic job stops when resident memory passes the limit. At the
    /// hard limit, the limit plus a quarter (at least plus 64 MB), Talia ends the run at once,
    /// and the report gives each job with no result as stopped. Memory is read every 10 ms: one
    /// large allocation can pass the hard limit before the run ends.
    #[arg(long, value_parser = positive_usize, value_name = "MB")]
    pub(super) memory_limit: Option<usize>,
    /// Total distinct states admitted across every native exploration.
    #[arg(long, value_parser = positive_budget, value_name = "N")]
    pub(super) max_states: Option<u64>,
    /// Total elapsed milliseconds for the check call.
    #[arg(long, value_parser = positive_budget, value_name = "N")]
    pub(super) max_millis: Option<u64>,
    #[command(flatten)]
    pub(super) graph_output: super::graph_args::GraphArgs,
    /// Number of native simulation behaviors.
    #[arg(long, value_parser = positive_usize, value_name = "N")]
    pub(super) simulate: Option<usize>,
    /// Native simulation depth.
    #[arg(long, value_name = "D")]
    pub(super) depth: Option<usize>,
    /// Native simulation random seed.
    #[arg(long, value_name = "S")]
    pub(super) seed: Option<u64>,
    /// Bounded symbolic computation length.
    #[arg(long, default_value_t = 10, value_name = "N")]
    pub(super) length: usize,
    /// Retain each native symbolic SMT-LIB job in this directory.
    #[arg(long, value_name = "DIRECTORY")]
    pub(super) save_smt: Option<PathBuf>,
    /// Emit talia-check-v1 JSON.
    #[arg(long)]
    pub(super) json: bool,
    /// Do not save the completed report to the local run cache read by `talia serve`.
    #[arg(long)]
    pub(super) no_save: bool,
    /// Color of the text report. `auto` colors on a terminal unless NO_COLOR is set. JSON never has color.
    #[arg(long, value_enum, value_name = "WHEN", default_value_t = clap::ColorChoice::Auto)]
    pub(super) color: clap::ColorChoice,
    /// Per-checker timeout in seconds.
    #[arg(long, value_parser = positive_u64, default_value_t = 60, value_name = "SECS")]
    pub(super) timeout: u64,
    /// Skip fairness-assumption dependency checks.
    #[arg(long)]
    pub(super) no_assumption_check: bool,
    /// Disable constant temporal folding used to work around TLC 1.7.4.
    #[arg(long)]
    pub(super) no_fold_constant_eventually: bool,
    /// Keep double negations and negated temporal duals (disables a TLC 1.7.4 workaround).
    #[arg(long)]
    pub(super) no_simplify_temporal_negation: bool,
    /// Require the scalar Lean certificate of the translation before checking.
    #[arg(long)]
    pub(super) certify_translation: bool,
    /// Check each counterexample trace of the report with the Lean checker talia-ref (next to
    /// talia, or TALIA_REF_BIN), once per run under --timeout. A rejected trace is a fault of
    /// Talia (exit 1); a trace out of the checker's coverage keeps its result, marked not checked.
    #[arg(long, conflicts_with = "no_source_text")]
    pub(super) certify: bool,
    #[command(flatten)]
    pub(super) observe: ObserveArgs,
    #[command(flatten)]
    pub(super) engine_log: EngineLogArgs,
}

#[derive(Args)]
pub(super) struct EvalArgs {
    /// Entry Talia source; dependencies are loaded through `use`.
    #[arg(required = true, value_name = "ENTRY")]
    pub(super) entry: PathBuf,
    /// Constant-level Talia expression to evaluate.
    #[arg(required = true, value_name = "EXPRESSION")]
    pub(super) expression: String,
    /// Select a configured case by scenario name.
    #[arg(long, value_name = "NAME")]
    pub(super) scenario: Option<String>,
    /// Write {"value": ..., "type": ...} using report value encoding.
    #[arg(long)]
    pub(super) json: bool,
}

#[derive(Args)]
pub(super) struct FormatArgs {
    /// Files or directories. With no path, read standard input.
    #[arg(value_name = "PATH")]
    pub(super) paths: Vec<String>,
    /// Check formatting without writing.
    #[arg(long, conflicts_with = "write")]
    pub(super) check: bool,
    /// Atomically rewrite changed files.
    #[arg(long, conflicts_with = "check")]
    pub(super) write: bool,
}

#[derive(Args)]
pub(super) struct ViewArgs {
    /// Entry Talia source; dependencies are loaded through `use`.
    #[arg(required = true, value_name = "ENTRY")]
    pub(super) entry: PathBuf,
    /// HTML destination. Without it, the model structure is printed as text.
    #[arg(long, value_name = "FILE")]
    pub(super) out: Option<PathBuf>,
    /// Resolve parameter-dependent keys for this scenario.
    #[arg(long, value_name = "NAME")]
    pub(super) scenario: Option<String>,
    /// Regenerate after source changes.
    #[arg(long)]
    pub(super) watch: bool,
    /// Text output only: show the whole delta of each state-machine edge, not just the writes to that machine's variable, and machines that only take computed values.
    #[arg(long)]
    pub(super) full: bool,
    /// Write one talia-view-v1 JSON object instead of the text view.
    #[arg(long, conflicts_with_all = ["out", "watch", "full"])]
    pub(super) json: bool,
    /// Explore the reachable states with the native engine and print them as a graph (text, or the `graph` field of --json).
    #[arg(long, conflicts_with_all = ["out", "watch", "full"])]
    pub(super) graph: bool,
    /// With --graph: highlight only this property. Repeat to select a union.
    #[arg(long, value_name = "NAME", requires = "graph")]
    pub(super) property: Vec<String>,
    /// With --graph: stop with an error above this many distinct states.
    #[arg(long, value_name = "N", requires = "graph", default_value_t = 200)]
    pub(super) max_states: usize,
}

#[derive(Clone, Copy, ValueEnum)]
pub(super) enum ServeEngine {
    Native,
    Tlc,
}

#[derive(Args)]
pub(super) struct ServeArgs {
    /// Entry Talia source; dependencies are loaded through `use`.
    #[arg(required = true, value_name = "ENTRY")]
    pub(super) entry: PathBuf,
    /// Local HTTP port.
    #[arg(long, value_parser = port, default_value_t = 4870, value_name = "N")]
    pub(super) port: u16,
    /// The address to listen on: an IP address of this machine, or localhost. Not a host name or a wildcard. On an
    /// address other than loopback every host that can reach it can use the workbench, which has no login.
    #[arg(long, value_parser = host, default_value = "127.0.0.1", value_name = "ADDR")]
    pub(super) host: std::net::IpAddr,
    /// Engine for full checks; on-save previews always use native.
    #[arg(long, value_enum, default_value_t = ServeEngine::Native)]
    pub(super) engine: ServeEngine,
    /// Accepted for the error of a .tla entry: serve reads the .tal file of `talia import`.
    #[arg(long, value_enum, value_name = "NAME")]
    pub(super) experimental: Vec<Experimental>,
    #[command(flatten)]
    pub(super) results: super::view_command::ServeResultArgs,
}

impl CheckArgs {
    pub(super) fn check_tlc_parity(&self) -> Result<(), String> {
        if self.tlc_parity && !matches!(self.engine, Engine::Native) {
            return Err("--tlc-parity applies only to --engine native".into());
        }
        if self.tlc_parity && (self.stop_at_first || self.simulate.is_some()) {
            return Err(
                "--tlc-parity cannot be combined with --stop-at-first or --simulate".into(),
            );
        }
        Ok(())
    }
}
