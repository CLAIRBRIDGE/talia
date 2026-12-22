use super::judge::{Options, Outcome, PINNED, SERIAL, run};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::Ordering,
};

pub(super) fn tlc(
    tla: &Path,
    cfg_text: &str,
    folder: &Path,
    options: &Options,
    judge: &str,
) -> Result<Outcome, String> {
    tlc_with(tla, cfg_text, folder, options, judge, None)
}

pub(super) fn tlc_with(
    tla: &Path,
    cfg_text: &str,
    folder: &Path,
    options: &Options,
    judge: &str,
    launcher: Option<&Path>,
) -> Result<Outcome, String> {
    let (java, mut jar) = if crate::test_hook!(os "JUDGE_RUNNER").is_some() {
        ("java".into(), PathBuf::from("runner.jar"))
    } else {
        crate::trace::discover()?
    };
    if judge == PINNED {
        match std::env::var_os("TALIA_TLC_PINNED").filter(|value| !value.is_empty()) {
            Some(path) => jar = PathBuf::from(path),
            None => {
                return Ok(Outcome {
                    verdict: "error".into(),
                    states: None,
                    detail: "no judge: the import needs the pinned 1.8 build of TLC (TALIA_TLC_PINNED is not set)".into(),
                });
            }
        }
    }
    let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
    let run_folder = folder.join(format!("tlc-{serial}"));
    fs::create_dir(&run_folder).map_err(|error| error.to_string())?;
    let original = fs::canonicalize(tla).map_err(|error| error.to_string())?;
    let source = original.parent().ok_or("a module with no folder")?;
    for entry in fs::read_dir(source).map_err(|error| error.to_string())? {
        let path = entry.map_err(|error| error.to_string())?.path();
        if path.is_file() && path.extension().is_some_and(|ext| ext == "tla") {
            let name = path.file_name().ok_or("a module with no name")?;
            fs::copy(&path, run_folder.join(name)).map_err(|error| error.to_string())?;
        }
    }
    let library = super::sources::library_folder();
    for name in
        super::sources::shipped_names().filter(|name| !["Bags", "Randomization"].contains(name))
    {
        let file = format!("{name}.tla");
        let in_library = library
            .as_ref()
            .is_some_and(|folder| folder.join(&file).is_file());
        let java = super::java_out::MODULES.contains(&name);
        let wanted = if java {
            names_module(&run_folder, name)
        } else {
            !in_library
        };
        if !run_folder.join(&file).exists() && wanted {
            let text = super::sources::shipped(name).unwrap_or_default();
            fs::write(run_folder.join(&file), text).map_err(|error| error.to_string())?;
        }
    }
    let module = PathBuf::from(original.file_name().ok_or("a module with no name")?);
    let config = PathBuf::from("judge.cfg");
    fs::write(run_folder.join(&config), cfg_text).map_err(|error| error.to_string())?;
    let mut command = match launcher {
        Some(launcher) => {
            let mut command = Command::new(launcher);
            command.env("TALIA_TLA_JUDGE_JAVA", &java);
            command
        }
        None => Command::new(java),
    };
    command
        .current_dir(&run_folder)
        .arg(crate::tooling::java_stack_argument())
        .arg(format!("-Xmx{}m", options.tlc_heap_mb))
        .arg("-XX:+UseParallelGC")
        .arg(format!("-Djava.io.tmpdir={}", run_folder.display()))
        .args(library_argument())
        .arg("-cp")
        .arg(jar)
        .args([
            "tlc2.TLC",
            "-workers",
            &options.workers.to_string(),
            "-seed",
            "1",
            "-fp",
            "0",
        ])
        .arg("-metadir")
        .arg(run_folder.join("states"))
        .arg("-config")
        .arg(&config)
        .arg(&module);
    let (code, output, errors) = run(&mut command, "Java/TLC", options.timeout)?;
    let states = output
        .lines()
        .filter_map(|line| {
            line.split(" distinct states found")
                .next()
                .filter(|_| line.contains(" distinct states found"))
        })
        .filter_map(|head| head.rsplit(", ").next())
        .filter_map(|count| count.trim().replace(',', "").parse::<u64>().ok())
        .next_back();
    let lines: Vec<&str> = output.lines().collect();
    let error_at = lines
        .iter()
        .position(|line| line.starts_with("Error:") || line.contains("Exception"));
    let mut first_error = error_at
        .map(|at| lines[at..lines.len().min(at + 6)].join("\n"))
        .unwrap_or_default();
    for line in lines
        .iter()
        .skip(error_at.unwrap_or(lines.len()))
        .copied()
        .chain(errors.lines())
        .filter(|line| {
            (line.contains("line ") || line.contains("Line "))
                && (line.contains("of module ") || line.contains(" in "))
        })
    {
        if !first_error.contains(line) {
            first_error.push('\n');
            first_error.push_str(line);
        }
    }
    if let Some(line) = output
        .lines()
        .chain(errors.lines())
        .find(|line| memory_line(line))
    {
        first_error.push('\n');
        first_error.push_str(line);
    }
    Ok(parse(code, states, &first_error, &errors))
}

fn parse(code: Option<i32>, states: Option<u64>, first_error: &str, errors: &str) -> Outcome {
    let first_error = first_error.to_string();
    match code {
        None => Outcome {
            verdict: "timeout".into(),
            states: None,
            detail: String::new(),
        },
        Some(-1) => Outcome {
            verdict: "signal".into(),
            states: None,
            detail: "TLC was ended by a signal".into(),
        },
        Some(0) => Outcome {
            verdict: "holds".into(),
            states,
            detail: String::new(),
        },
        Some(11) => Outcome {
            verdict: "deadlock".into(),
            states: None,
            detail: first_error,
        },
        Some(12) | Some(13) => Outcome {
            verdict: "violated".into(),
            states: None,
            detail: first_error,
        },
        Some(10) if first_error.contains("Assumption line") && first_error.contains("is false") => {
            Outcome {
                verdict: "violated".into(),
                states: None,
                detail: first_error,
            }
        }
        Some(151)
            if first_error.contains("The invariant of")
                && first_error.contains("is equal to FALSE") =>
        {
            Outcome {
                verdict: "violated".into(),
                states: None,
                detail: first_error,
            }
        }
        Some(other) => Outcome {
            verdict: "error".into(),
            states: None,
            detail: format!(
                "TLC exit {other}:\n{first_error}\n{}",
                errors.lines().next().unwrap_or_default()
            ),
        },
    }
}

pub(super) fn memory_report(detail: &str) -> bool {
    detail.lines().any(memory_line)
}

fn memory_line(line: &str) -> bool {
    line.starts_with("java.lang.OutOfMemoryError:")
        || line == "java.lang.OutOfMemoryError"
        || line.strip_prefix("Exception in thread \"").is_some_and(|rest| {
            rest.split_once("\" ").is_some_and(|(_, error)| {
                error.starts_with("java.lang.OutOfMemoryError:")
                    || error == "java.lang.OutOfMemoryError"
            })
        })
        || [
            "Error: Java ran out of memory.  Running Java with a larger memory allocation",
            "Error: Java ran out of memory during liveness checking.  Running Java with a larger memory",
            "Error: Out Of Memory. There are probably too many initial states.",
        ]
        .contains(&line)
}

#[cfg(test)]
#[path = "judge/tlc_tests.rs"]
mod tests;

fn library_argument() -> Option<String> {
    super::sources::library_folder().map(|folder| format!("-DTLA-Library={}", folder.display()))
}

fn names_module(folder: &Path, module: &str) -> bool {
    let Ok(entries) = fs::read_dir(folder) else {
        return false;
    };
    entries.flatten().any(|entry| {
        let path = entry.path();
        path.extension().is_some_and(|ext| ext == "tla")
            && fs::read_to_string(&path).is_ok_and(|text| {
                text.split(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .any(|word| word == module)
            })
    })
}
