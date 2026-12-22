use super::*;

fn tla_passes(switch: &str) -> backend::TlaPasses {
    let mut passes = backend::TlaPasses::default();
    let pass = match switch {
        "default" => return passes,
        "tla-constant-hoist" => &mut passes.constant_hoist,
        "tla-membership" => &mut passes.membership,
        "tla-let-share" => &mut passes.let_share,
        "tla-simplify" => &mut passes.simplify,
        "tla-range-proof" => &mut passes.range_proof,
        "tla-inline-args" => &mut passes.inline_state_args,
        _ => panic!("not an emitter switch: {switch}"),
    };
    *pass = false;
    passes
}

#[derive(PartialEq)]
pub(super) struct Emitted {
    pub(super) warnings: Vec<String>,
    pub(super) text: String,
}

pub(super) fn emit(model: &str, switch: &str) -> Result<Emitted, String> {
    let provider = modules::DiskProvider::new(std::path::Path::new(model))?;
    let project = modules::load(&provider, provider.entry()).map_err(|error| error.to_string())?;
    let checked = check::check_with_names(project.declarations, project.names)
        .map_err(|error| error.to_string())?;
    let options = backend::CompileOptions {
        tla_passes: tla_passes(switch),
        ..Default::default()
    };
    let build = backend::compile_with_options(&checked, "Model", options)
        .map_err(|error| error.to_string())?
        .artifacts;
    let mut seen = BTreeSet::new();
    let warnings = build
        .unforced
        .iter()
        .filter(|(_, place)| seen.insert((place.file.clone(), place.start, place.end)))
        .map(|(kind, place)| format!("{kind:?} {}:{}:{}", place.file, place.line, place.column))
        .collect();
    let mut text = build.source.clone();
    for (name, module) in &build.modules {
        text.push_str(&format!("\n---- {name}\n{module}"));
    }
    for job in &build.jobs {
        text.push_str(&format!("\n---- {}\n{}", job.json(), job.config));
    }
    Ok(Emitted { warnings, text })
}

pub(super) fn emitter_differences(models: &[&str]) -> (Vec<String>, BTreeSet<&'static str>) {
    let mut wrong = vec![];
    let mut acting = BTreeSet::new();
    for model in models {
        let default = emit(model, "default");
        for switch in EMITTER {
            let with = emit(model, switch);
            match (&default, &with) {
                (Ok(default), Ok(with)) => {
                    if default.warnings != with.warnings {
                        wrong.push(format!(
                            "{model} --disable-opt {switch}: warnings {:?} became {:?}",
                            default.warnings, with.warnings
                        ));
                    }
                    if default.text != with.text {
                        acting.insert(*switch);
                    }
                }
                (Err(default), Err(with)) if default == with => {}
                _ => wrong.push(format!(
                    "{model} --disable-opt {switch}: compile {:?} became {:?}",
                    default.as_ref().err(),
                    with.as_ref().err()
                )),
            }
        }
    }
    (wrong, acting)
}
