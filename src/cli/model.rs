use super::*;

pub(super) struct LoadedModel {
    pub(super) authored: Vec<talia::ast::Decl>,
    pub(super) checked: check::Checked,
    pub(super) sources: Vec<(String, Vec<u8>)>,
    pub(super) source_names: Vec<String>,
    pub(super) watch_paths: Vec<PathBuf>,
    pub(super) files: Vec<(String, String)>,
}

pub(super) fn without_views(model: &mut LoadedModel, no_view: bool) -> Vec<String> {
    if !no_view {
        return Vec::new();
    }
    check::drop_views(&mut model.checked)
        .into_iter()
        .map(|(spec, view)| {
            format!("view {view} (spec {spec}): not applied, by request (--no-view)")
        })
        .collect()
}

pub(super) fn load_model(entry: &Path, fetch_missing: bool) -> Result<LoadedModel, String> {
    talia::ledger_scope!(Model);
    let provider = if fetch_missing {
        modules::DiskProvider::new_fetching(entry)?
    } else {
        modules::DiskProvider::new(entry)?
    };
    let mut span = talia::observe::span("load");
    let project = modules::load(&provider, provider.entry()).map_err(|error| error.to_string())?;
    if let Some(span) = &mut span {
        span.count("sources", project.sources.len() as u64);
        span.count("declarations", project.declarations.len() as u64);
    }
    drop(span);
    let sources = project.source_bindings();
    let source_names = project
        .sources
        .iter()
        .map(|source| source.name.clone())
        .collect();
    let watch_paths = project.watch_paths();
    let files = project
        .sources
        .iter()
        .filter(|source| !source.builtin)
        .map(|source| (source.name.clone(), source.text.clone()))
        .collect();
    let names = project.names;
    let declarations = project.declarations;
    let authored = declarations.clone();
    let mut span = talia::observe::span("check");
    let checked =
        check::check_with_names(declarations, names).map_err(|error| error.to_string())?;
    if let Some(span) = &mut span {
        span.count("declarations_out", checked.declarations.len() as u64);
    }
    drop(span);
    Ok(LoadedModel {
        authored,
        checked,
        sources,
        source_names,
        watch_paths,
        files,
    })
}

pub(super) fn certify_packet(
    model: &LoadedModel,
    packet: &certification::ir::Packet,
    artifacts: Vec<(String, Vec<u8>)>,
) -> Result<certification::Certificate, String> {
    certification::check(
        &packet.json(),
        &certification::configured_lean(),
        certification::Bindings {
            sources: model.sources.clone(),
            artifacts,
        },
    )
}
