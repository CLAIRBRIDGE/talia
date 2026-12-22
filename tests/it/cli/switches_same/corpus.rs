use super::*;

fn tal_files(folder: &std::path::Path, files: &mut Vec<String>) {
    let Ok(entries) = std::fs::read_dir(folder) else {
        return;
    };
    let mut entries = entries
        .map(|entry| entry.unwrap().path())
        .collect::<Vec<_>>();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            tal_files(&path, files);
        } else if path.extension().is_some_and(|extension| extension == "tal") {
            files.push(path.to_string_lossy().into_owned());
        }
    }
}

pub(super) fn models() -> Vec<String> {
    let mut files = vec![];
    tal_files("tests/fixtures".as_ref(), &mut files);
    tal_files("tests/self".as_ref(), &mut files);
    let mut ports = vec![];
    tal_files("examples/public/ports".as_ref(), &mut ports);
    files.extend(
        ports
            .into_iter()
            .filter(|file| file.ends_with("/model.tal")),
    );
    files
}

fn guarded(model: &str, switch: &str) -> Result<Emitted, String> {
    std::panic::catch_unwind(|| emit(model, switch)).unwrap_or_else(|_| Err("panic".into()))
}

#[test]
#[ignore = "every model of the repository: run by name"]
fn corpus() {
    let models = models();
    let lines = parallel(&models, |model| {
        let Ok(default) = guarded(model, "default") else {
            return vec![serde_json::json!({ "model": model, "compiles": false })];
        };
        EMITTER
            .iter()
            .map(|switch| {
                let with = guarded(model, switch);
                serde_json::json!({
                    "model": model,
                    "compiles": true,
                    "switch": switch,
                    "error": with.as_ref().err(),
                    "text_changed": with.as_ref().is_ok_and(|with| with.text != default.text),
                    "warnings_default": default.warnings,
                    "warnings_switch": with.as_ref().ok().map(|with| &with.warnings),
                })
            })
            .collect()
    });
    let mut wrong = 0;
    for line in lines.iter().flatten() {
        println!("SWITCHSAME {line}");
        let same = line["compiles"] == false
            || (line["error"].is_null() && line["warnings_default"] == line["warnings_switch"]);
        wrong += usize::from(!same);
    }
    assert_eq!(wrong, 0, "{wrong} model and switch pairs differ");
}
