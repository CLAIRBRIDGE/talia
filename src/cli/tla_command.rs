use super::*;

#[derive(Args)]
pub(super) struct ImportArgs {
    /// The TLA+ module to import.
    #[arg(required = true, value_name = "SPEC.tla")]
    pub(super) entry: PathBuf,
    /// The TLC model configuration; by default the .cfg next to the module.
    #[arg(long, value_name = "PATH")]
    pub(super) cfg: Option<PathBuf>,
    /// New output directory for the .tal file; an existing path is refused. Without it,
    /// `Spec.tal` is written in the current directory, and an existing file is refused.
    #[arg(long, value_name = "DIRECTORY")]
    pub(super) out: Option<PathBuf>,
    /// Advanced: `tla-community-table` reads the TLA+ definitions of FiniteSetsExt Max and
    /// Min instead of using native Talia forms. Other community operators are unchanged.
    /// `tla-choose-points` evaluates a function defined by CHOOSE at each call instead of
    /// computing a map of keys with a witness.
    #[arg(long, value_enum, value_name = "NAME")]
    pub(super) disable_opt: Vec<Optimization>,
    /// Turn on an experimental part: `tla-import` is required to read a .tla file.
    #[arg(long, value_enum, value_name = "NAME")]
    pub(super) experimental: Vec<Experimental>,
}

/// A part of Talia that `--experimental NAME` turns on. Its results are not covered
/// by the guarantees of the release.
#[derive(Clone, Copy, ValueEnum, PartialEq, Eq)]
pub(super) enum Experimental {
    /// Import a TLA+ spec: `talia check Spec.tla` and `talia import Spec.tla`.
    TlaImport,
}

const TLA_IMPORT_WARNING: &str = concat!(
    "TLA+ import is experimental in this release. A result for an imported spec is not ",
    "covered by the guarantees of v",
    env!("CARGO_PKG_VERSION"),
    ". Compare it with TLC."
);

pub(super) fn tla_gate(
    entry: &Path,
    experimental: &[Experimental],
    command: &str,
) -> Result<bool, String> {
    let flag = experimental.contains(&Experimental::TlaImport);
    let path = entry.display();
    let run = if command == "serve" {
        "import"
    } else {
        command
    };
    match (is_tla(entry), flag) {
        (false, false) => Ok(false),
        (false, true) => Err("--experimental tla-import applies only to a .tla entry".into()),
        (true, false) => Err(format!(
            "error: {path} is a TLA+ file. TLA+ import is experimental in this release. \
             Run it with: talia {run} --experimental tla-import {path}"
        )),
        (true, true) if command == "serve" => Err(format!(
            "error: {path} is a TLA+ file. talia serve reads a .tal file. \
             Write it with: talia import --experimental tla-import {path}"
        )),
        (true, true) => {
            eprintln!("warning: {TLA_IMPORT_WARNING}");
            Ok(true)
        }
    }
}

fn tla_gate_json(entry: &Path) -> serde_json::Value {
    serde_json::json!({
        "kind": "experimental_tla_import",
        "message": TLA_IMPORT_WARNING,
        "source": {"file": entry.display().to_string(), "line": 1, "column": 1,
            "start": 0, "end": 0},
    })
}

fn import_switches(names: &[Optimization], tla: bool) -> Result<(), String> {
    for (switch, name, off) in [
        (
            Optimization::TlaCommunityTable,
            "tla-community-table",
            talia::tla_input::disable_community_table as fn(),
        ),
        (
            Optimization::TlaChoosePoints,
            "tla-choose-points",
            talia::tla_input::disable_choose_points,
        ),
    ] {
        if names.contains(&switch) {
            if !tla {
                return Err(format!("--disable-opt {name} applies only to a .tla entry"));
            }
            off();
        }
    }
    Ok(())
}

static TLA_NAMES: std::sync::OnceLock<String> = std::sync::OnceLock::new();

static TLA_WARNINGS: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();

pub(super) fn with_tla_names(mut json: String) -> String {
    if let Some(warnings) = TLA_WARNINGS.get().filter(|warnings| !warnings.is_empty())
        && let Some(key) = json.rfind("\"warnings\":")
        && let Some(open) = json[key..].find('[').map(|offset| key + offset + 1)
    {
        let empty = json[open..].trim_start().starts_with(']');
        let mut items = warnings.join(",");
        if !empty {
            items.push(',');
        }
        json.insert_str(open, &items);
    }
    match (TLA_NAMES.get(), json.rfind('}')) {
        (Some(names), Some(end)) => format!(
            "{},\"tla_names\":{names}{}",
            json[..end].trim_end(),
            &json[end..]
        ),
        _ => json,
    }
}

pub(super) struct ImportFolder {
    folder: PathBuf,
    pub(super) origins: String,
    file: PathBuf,
    kept: bool,
}

impl ImportFolder {
    pub(super) fn keep(mut self) -> PathBuf {
        self.kept = true;
        talia::observe::account::folder_kept(&self.folder);
        self.file.clone()
    }
}

impl Drop for ImportFolder {
    fn drop(&mut self) {
        if self.kept {
            return;
        }
        let removed = fs::remove_dir_all(&self.folder);
        talia::observe::account::folder_removed(&self.folder, removed.is_ok());
    }
}

pub(super) fn is_tla(path: &Path) -> bool {
    path.extension().is_some_and(|extension| extension == "tla")
}

pub(super) fn run_import(args: ImportArgs) -> Result<(), String> {
    tla_gate(&args.entry, &args.experimental, "import")?;
    if !is_tla(&args.entry) {
        return Err(format!(
            "{}: talia import reads a .tla file",
            args.entry.display()
        ));
    }
    if let Some(name) = args.disable_opt.iter().find(|name| !name.is_import()) {
        let name = name
            .to_possible_value()
            .map(|value| value.get_name().to_string());
        return Err(format!(
            "--disable-opt {} applies only to talia check",
            name.unwrap_or_default()
        ));
    }
    import_switches(&args.disable_opt, true)?;
    if let Some(out) = &args.out
        && out.exists()
    {
        return Err(format!(
            "{} exists; give a new directory to --out",
            out.display()
        ));
    }
    let import = talia::tla_input::import(&args.entry, args.cfg.as_deref())
        .map_err(|refusal| refusal.to_string())?;
    let path = match &args.out {
        Some(out) => {
            fs::create_dir_all(out)
                .map_err(|error| format!("cannot create {}: {error}", out.display()))?;
            out.join(&import.file_name)
        }
        None => PathBuf::from(&import.file_name),
    };
    if args.out.is_none() && path.exists() {
        return Err(format!(
            "{} exists; remove it or give a new directory to --out",
            path.display()
        ));
    }
    let text = format!("# warning: {TLA_IMPORT_WARNING}\n{}", import.text);
    fs::write(&path, text).map_err(|error| format!("cannot write {}: {error}", path.display()))?;
    for warning in &import.warnings {
        eprintln!("{}", warning.text());
    }
    for note in &import.notes {
        eprintln!("note: {note}");
    }
    println!("wrote {}", path.display());
    Ok(())
}

pub(super) fn import_for_check(args: &mut CheckArgs) -> Result<Option<ImportFolder>, String> {
    tla_gate(&args.entry, &args.experimental, "check")?;
    import_switches(&args.disable_opt, is_tla(&args.entry))?;
    if !is_tla(&args.entry) {
        if args.cfg.is_some() {
            return Err("--cfg applies only to a .tla entry".into());
        }
        return Ok(None);
    }
    if args.engine.name() == "parity" {
        return Ok(None);
    }
    let import = talia::tla_input::import(&args.entry, args.cfg.as_deref())
        .map_err(|refusal| refusal.to_string())?;
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|error| error.to_string())?
        .as_nanos();
    let folder = env::temp_dir().join(format!("talia-import-{}-{nanos}", process::id()));
    fs::create_dir(&folder)
        .map_err(|error| format!("cannot create {}: {error}", folder.display()))?;
    talia::observe::account::folder_made(&folder);
    for warning in &import.warnings {
        eprintln!("{}", warning.text());
    }
    for note in &import.notes {
        eprintln!("note: {note}");
    }
    let _ = TLA_NAMES.set(import.origin_json());
    let _ = TLA_WARNINGS.set(
        std::iter::once(tla_gate_json(&args.entry).to_string())
            .chain(
                import
                    .warnings
                    .iter()
                    .map(|warning| warning.json().to_string()),
            )
            .collect(),
    );
    let path = folder.join(&import.file_name);
    let guard = ImportFolder {
        folder: folder.clone(),
        origins: import.origin_text(),
        file: path.clone(),
        kept: false,
    };
    fs::write(&path, &import.text)
        .map_err(|error| format!("cannot write {}: {error}", path.display()))?;
    args.entry = path;
    Ok(Some(guard))
}

pub(super) fn run_tla_parity(args: &CheckArgs) -> Result<(bool, bool), String> {
    let options = talia::tla_input::judge::Options {
        talia: env::current_exe().map_err(|error| error.to_string())?,
        workers: args.workers.unwrap_or(1),
        timeout: Duration::from_secs(args.timeout),
        tlc_heap_mb: args.memory_limit.unwrap_or(3072),
        force_isolated: false,
    };
    let judgement = match talia::tla_input::judge::judge(&args.entry, args.cfg.as_deref(), &options)
    {
        Ok(judgement) => judgement,
        Err(talia::tla_input::judge::Failure::Refused(refusal)) => return Err(refusal.to_string()),
        Err(talia::tla_input::judge::Failure::Tool(message)) => {
            eprintln!("judge tool failure: {message}");
            return Ok((false, false));
        }
    };
    if args.json {
        let mut json = judgement.json(&args.entry);
        if let Some(warnings) = json["warnings"].as_array_mut() {
            warnings.insert(0, tla_gate_json(&args.entry));
        }
        println!("{json}");
    } else {
        print!("{}", judgement.text(&args.entry));
    }
    Ok((judgement.exit_code() == 0, false))
}
