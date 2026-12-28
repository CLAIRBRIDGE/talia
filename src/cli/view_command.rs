use super::*;

#[derive(Clone, Copy)]
pub(super) enum ViewRendering {
    Diagrams(usize),
    Fallback,
    Error,
}

pub(super) fn view_title(entry: &Path) -> String {
    entry
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("Talia model")
        .into()
}

pub(super) fn view_model(
    entry: &Path,
    scenario: Option<&str>,
) -> Result<(view::ModelView, ViewRendering, LoadedModel), String> {
    let loaded = load_model(entry, false)?;
    let scenario = scenario
        .map(|requested| {
            let candidates = loaded.authored.iter().filter_map(|declaration| {
                matches!(declaration.kind, talia::ast::DeclKind::Scenario { .. })
                    .then_some(declaration.name.as_str())
            });
            match loaded.checked.names.resolve(requested, candidates) {
                Ok(Some(name)) => Ok(name),
                Ok(None) => Err(format!("unknown scenario {requested}")),
                Err(choices) => Err(format!(
                    "ambiguous scenario {requested:?}; use one of: {}",
                    choices.join(", ")
                )),
            }
        })
        .transpose()?;
    let texts = loaded
        .sources
        .iter()
        .filter_map(|(name, bytes)| Some((name.as_str(), std::str::from_utf8(bytes).ok()?)))
        .collect::<Vec<_>>();
    let model = view::analyze_scenario(
        &loaded.checked,
        &loaded.authored,
        scenario.as_deref(),
        &texts,
    );
    let rendering = if model.diagrams.is_empty() {
        ViewRendering::Fallback
    } else {
        ViewRendering::Diagrams(model.diagrams.len())
    };
    Ok((model, rendering, loaded))
}

pub(super) fn view_source(
    entry: &Path,
    output: &Path,
    watch: bool,
    scenario: Option<&str>,
) -> Result<(ViewRendering, Option<Vec<PathBuf>>), String> {
    let title = view_title(entry);
    let generated = view_model(entry, scenario).map(|(model, rendering, loaded)| {
        (
            view::render(&model, &title, &loaded.source_names, watch),
            rendering,
            Some(loaded.watch_paths),
        )
    });
    let (html, rendering, paths) = match generated {
        Ok(generated) => generated,
        Err(error) if watch => {
            eprintln!("{error}");
            (
                view::render_error(
                    &title,
                    &[entry.to_string_lossy().into_owned()],
                    &error,
                    true,
                ),
                ViewRendering::Error,
                None,
            )
        }
        Err(error) => return Err(error),
    };
    fs::write(output, html)
        .map_err(|error| format!("cannot write {}: {error}", output.display()))?;
    Ok((rendering, paths))
}

pub(super) fn stamp(path: &Path) -> Option<(SystemTime, u64)> {
    let metadata = fs::metadata(path).ok()?;
    Some((metadata.modified().ok()?, metadata.len()))
}

pub(super) fn view_graph(
    args: &ViewArgs,
    model: &LoadedModel,
) -> Result<talia::explore::StateGraph, String> {
    let compilation =
        talia::backend::compile(&model.checked, "Model").map_err(|error| error.to_string())?;
    let selection = plan::SelectionRequest {
        scenario: args.scenario.clone().into_iter().collect(),
        property: args.property.clone(),
    };
    let selected = plan::select_jobs(&model.checked, &compilation.artifacts.jobs, &selection)?;
    let scenarios = selected
        .selected
        .iter()
        .map(|job| job.scenario.clone())
        .collect::<std::collections::BTreeSet<_>>();
    let mut scenarios = scenarios.into_iter();
    let (Some(scenario), None) = (scenarios.next(), scenarios.next()) else {
        let names = selected
            .selected
            .iter()
            .map(|job| job.scenario.as_str())
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        return Err(format!(
            "--graph needs one scenario; pass --scenario with one of: {}",
            names.join(", ")
        ));
    };
    talia::explore::state_graph(
        &compilation.source,
        &model.checked,
        &scenario,
        &selected.selected,
        args.max_states,
    )
}

pub(super) fn run_view(args: ViewArgs) -> Result<(), String> {
    if args
        .entry
        .extension()
        .and_then(|extension| extension.to_str())
        != Some("tal")
    {
        return Err(format!("expected .tal source: {}", args.entry.display()));
    }
    let Some(out) = args.out.clone() else {
        if args.watch {
            return Err("--watch needs --out <FILE>".into());
        }
        let (mut model, _, loaded) = view_model(&args.entry, args.scenario.as_deref())?;
        if args.graph {
            model.graph = Some(view_graph(&args, &loaded)?);
        }
        if args.json {
            println!("{}", view::json(&model, &loaded.source_names));
            return Ok(());
        }
        print!(
            "{}",
            view::text(&model, &view_title(&args.entry), args.full)
        );
        return Ok(());
    };
    if args.full {
        return Err("--full applies to text output; drop --out to print the text view".into());
    }
    if out.extension().and_then(|extension| extension.to_str()) != Some("html") {
        return Err("view output must use the .html extension".into());
    }
    if let Some(parent) = out.parent().filter(|parent| !parent.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|error| error.to_string())?;
    }
    let (rendering, paths) = view_source(&args.entry, &out, args.watch, args.scenario.as_deref())?;
    match rendering {
        ViewRendering::Diagrams(1) => println!("Rendered 1 diagram into {}", out.display()),
        ViewRendering::Diagrams(count) => {
            println!("Rendered {count} diagrams into {}", out.display())
        }
        ViewRendering::Fallback => {
            println!("Rendered action data-flow view into {}", out.display())
        }
        ViewRendering::Error => println!("Rendered error view into {}", out.display()),
    }
    if !args.watch {
        return Ok(());
    }
    let mut watched = match paths {
        Some(paths) => paths,
        None => load_model(&args.entry, false)?.watch_paths,
    };
    let mut stamps: Vec<_> = watched.iter().map(|path| stamp(path)).collect();
    loop {
        thread::sleep(Duration::from_millis(300));
        let current: Vec<_> = watched.iter().map(|path| stamp(path)).collect();
        if current != stamps {
            let (_, paths) = view_source(&args.entry, &out, true, args.scenario.as_deref())?;
            if let Some(paths) = paths {
                watched = paths;
            } else if let Ok(model) = load_model(&args.entry, false) {
                watched = model.watch_paths;
            }
            stamps = watched.iter().map(|path| stamp(path)).collect();
            println!("Regenerated {}", out.display());
        }
    }
}

pub(super) fn run_serve(args: ServeArgs) -> Result<(), String> {
    tla_gate(&args.entry, &args.experimental, "serve")?;
    if args
        .entry
        .extension()
        .and_then(|extension| extension.to_str())
        != Some("tal")
    {
        return Err(format!("expected .tal source: {}", args.entry.display()));
    }
    let engine = match args.engine {
        ServeEngine::Native => serve::Engine::Native,
        ServeEngine::Tlc => serve::Engine::Tlc,
    };
    let limits = (
        Duration::from_secs(args.results.timeout),
        args.results.memory_limit,
    );
    let report = match args.results.report {
        Some(path) => Some(path),
        None => {
            let cached = run_cache::lookup(&args.entry);
            if let Some(path) = &cached {
                eprintln!(
                    "Loaded last check result from cache ({}). Pass --report to override.",
                    path.display()
                );
            }
            cached
        }
    };
    serve::run_with_report(args.entry, (args.host, args.port), engine, report, limits)
}

/// Where the results of `talia serve` come from.
#[derive(clap::Args)]
pub(super) struct ServeResultArgs {
    /// Show the result in FILE, the output of `talia check --json --graph`, with no new search.
    #[arg(long, value_name = "FILE")]
    pub(super) report: Option<PathBuf>,
    /// Timeout of a full check in seconds.
    #[arg(long, value_parser = positive_u64, default_value_t = 60, value_name = "SECONDS")]
    pub(super) timeout: u64,
    /// Memory budget in MB of each native full check, as `talia check --memory-limit` takes it.
    #[arg(long, value_parser = positive_usize, value_name = "MB")]
    pub(super) memory_limit: Option<usize>,
}
