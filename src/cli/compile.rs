use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn run_compile(
    entry: PathBuf,
    module: String,
    backend: Backend,
    output: Option<PathBuf>,
    should_certify: bool,
    fold_constant_eventually: bool,
    simplify_temporal_negation: bool,
    facts: Option<CompileFacts>,
) -> Result<(), String> {
    if should_certify && !matches!(backend, Backend::Structured) {
        return Err("--certify-translation requires --backend structured; the legacy comparison backend is not certified".into());
    }
    let model = load_model(&entry, output.is_some())?;
    for warning in check::warnings(&model.checked) {
        eprintln!(
            "warning: {} ({}:{})",
            warning.message, warning.span.file, warning.span.line
        );
        if !warning.help.is_empty() {
            eprintln!("help: {}", warning.help);
        }
    }
    let mode = facts.map(|facts| facts.facts.mode()).unwrap_or_default();
    let options = talia::backend::CompileOptions {
        fold_constant_eventually,
        simplify_temporal_negation,
        tla_passes: talia::backend::TlaPasses::for_mode(mode),
        strict_tla: facts.is_some_and(|facts| facts.facts.strict_tla),
    };
    let mut ledger = None;
    let mut build = match backend {
        Backend::Legacy => talia::legacy::emit(&model.checked, &module),
        Backend::Structured => {
            let compilation = if facts.is_some_and(|facts| facts.apalache) {
                talia::backend::compile_apalache_with_options(
                    &model.checked,
                    &module,
                    None,
                    options,
                )
            } else {
                talia::backend::compile_with_options(&model.checked, &module, options)
            };
            compilation.map(|compilation| {
                if !facts.is_some_and(|facts| facts.apalache)
                    && let Some(refusal) = talia::backend::tlc_refusal(&compilation.source)
                {
                    eprintln!("warning: {refusal}");
                }
                ledger = Some(ledger_json(&compilation.target.ledger));
                compilation.artifacts
            })
        }
    }
    .map_err(|e| e.to_string())?;
    if output.is_none() {
        println!(
            "Validated {} declarations and {} checking jobs",
            model.checked.declarations.len(),
            build.jobs.len()
        );
        return Ok(());
    }
    let out = output.unwrap();
    if out.exists() {
        return Err(format!(
            "output already exists: {}; choose a new directory",
            out.display()
        ));
    }
    let build_manifest = build.manifest_with_sources(&model.sources);
    let certificate = if should_certify {
        let packet = certification::packet(&model.authored, &model.checked)?;
        let spec = build
            .declarations
            .iter()
            .find_map(|(source, target, _)| {
                model
                    .checked
                    .declarations
                    .iter()
                    .any(|declaration| {
                        declaration.name == *source
                            && matches!(declaration.kind, talia::ast::DeclKind::Spec { .. })
                    })
                    .then_some(target.clone())
            })
            .ok_or("certification internal error: missing generated spec name")?;
        build.source = certification::render::render_main(&packet, &module, &spec)?;
        for (line, name, _) in &mut build.mappings {
            let generated = if name == "init" {
                "Init"
            } else if name == "step" {
                "Next"
            } else if name
                == model
                    .checked
                    .declarations
                    .iter()
                    .find(|declaration| {
                        matches!(declaration.kind, talia::ast::DeclKind::Spec { .. })
                    })
                    .map(|declaration| declaration.name.as_str())
                    .unwrap_or("")
            {
                &spec
            } else {
                continue;
            };
            if let Some(index) = build
                .source
                .lines()
                .position(|source_line| source_line.starts_with(&format!("{generated} == ")))
            {
                *line = index + 1;
            }
        }
        let build_manifest = build.manifest_with_sources(&model.sources);
        let mut artifacts = vec![
            (format!("{module}.tla"), build.source.as_bytes().to_vec()),
            ("manifest.json".into(), build_manifest.as_bytes().to_vec()),
        ];
        artifacts.extend(
            build
                .modules
                .iter()
                .map(|(name, source)| (format!("{name}.tla"), source.as_bytes().to_vec())),
        );
        artifacts.extend(
            build
                .jobs
                .iter()
                .map(|job| (format!("{}.cfg", job.name), job.config.as_bytes().to_vec())),
        );
        Some((certify_packet(&model, &packet, artifacts)?, build_manifest))
    } else {
        None
    };
    let build_manifest = certificate
        .as_ref()
        .map(|(_, manifest)| manifest.clone())
        .unwrap_or(build_manifest);
    if let Some(parent) = out.parent().filter(|parent| !parent.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|error| error.to_string())?;
    }
    fs::create_dir(&out)
        .map_err(|error| format!("cannot create output directory {}: {error}", out.display()))?;
    fs::write(out.join(format!("{module}.tla")), &build.source).map_err(|e| e.to_string())?;
    for (name, source) in &build.modules {
        fs::write(out.join(format!("{name}.tla")), source).map_err(|e| e.to_string())?;
    }
    for job in &build.jobs {
        fs::write(out.join(format!("{}.cfg", job.name)), &job.config).map_err(|e| e.to_string())?;
    }
    fs::write(out.join("manifest.json"), build_manifest).map_err(|e| e.to_string())?;
    if let (Some(ledger), true) = (
        &ledger,
        facts.is_some_and(|f| f.facts.emitter_facts.is_some()),
    ) {
        fs::write(out.join("ledger.json"), ledger).map_err(|e| e.to_string())?;
    }
    if let Some((certificate, _)) = &certificate {
        certificate.copy_to(&out.join("certificate"))?;
    }
    println!(
        "Compiled {} sources into {} ({} checking jobs{})",
        model.source_names.len(),
        out.display(),
        build.jobs.len(),
        certificate
            .as_ref()
            .map_or("", |_| ", Lean-certified scalar Next")
    );
    Ok(())
}

fn ledger_json(ledger: &talia::backend::tla::Ledger) -> String {
    let entries = ledger
        .entries
        .iter()
        .map(|fact| {
            serde_json::json!({
                "rule": fact.rule,
                "class": fact.class.name(),
                "file": fact.origin.file,
                "line": fact.origin.line,
                "column": fact.origin.column,
            })
        })
        .collect::<Vec<_>>();
    let mode = match ledger.mode {
        talia::backend::EmitterFacts::Off => "off",
        talia::backend::EmitterFacts::Facts => "facts",
        talia::backend::EmitterFacts::NoProofs => "no-proofs",
    };
    serde_json::to_string_pretty(&serde_json::json!({ "mode": mode, "entries": entries }))
        .unwrap_or_default()
        + "\n"
}
