use super::*;

pub(super) fn discover(path: &Path, output: &mut Vec<PathBuf>) -> Result<(), String> {
    if path.is_dir() {
        let mut children = fs::read_dir(path)
            .map_err(|error| format!("{}: {error}", path.display()))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|error| format!("{}: {error}", path.display()))?;
        children.sort_by_key(|entry| entry.path());
        for child in children {
            let child = child.path();
            let metadata = fs::symlink_metadata(&child)
                .map_err(|error| format!("{}: {error}", child.display()))?;
            if metadata.file_type().is_dir() {
                discover(&child, output)?;
            } else if metadata.file_type().is_file()
                && child.extension().and_then(|extension| extension.to_str()) == Some("tal")
            {
                output.push(child);
            }
        }
    } else {
        output.push(path.to_path_buf());
    }
    Ok(())
}

pub(super) fn replace_file(path: &Path, before: &[u8], after: &[u8]) -> Result<(), String> {
    let metadata =
        fs::symlink_metadata(path).map_err(|error| format!("{}: {error}", path.display()))?;
    if metadata.file_type().is_symlink() {
        return Err(format!("refusing to replace symlink: {}", path.display()));
    }
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("talia");
    let temporary = loop {
        let serial = TEMPORARY_SERIAL.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!(".{name}.fmt-{}-{serial}", process::id()));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(mut file) => {
                if let Err(error) = file.write_all(after) {
                    let _ = fs::remove_file(&candidate);
                    return Err(format!("{}: {error}", path.display()));
                }
                break candidate;
            }
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(format!("{}: {error}", path.display())),
        }
    };
    let result = (|| {
        fs::set_permissions(&temporary, metadata.permissions())
            .map_err(|error| format!("{}: {error}", path.display()))?;
        if fs::read(path).map_err(|error| format!("{}: {error}", path.display()))? != before {
            return Err(format!("file changed while formatting: {}", path.display()));
        }
        fs::rename(&temporary, path).map_err(|error| format!("{}: {error}", path.display()))
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    result
}

pub fn run(names: Vec<String>, check: bool, write: bool) -> Result<bool, String> {
    if names.is_empty() {
        if write {
            return Err("--write requires a file or directory".into());
        }
        let mut bytes = Vec::new();
        io::stdin()
            .read_to_end(&mut bytes)
            .map_err(|error| error.to_string())?;
        let original = String::from_utf8(bytes).map_err(|error| error.to_string())?;
        let formatted = format_checked("<stdin>", &original).map_err(|error| error.to_string())?;
        if !check {
            io::stdout()
                .write_all(formatted.as_bytes())
                .map_err(|error| error.to_string())?;
        }
        return Ok(original == formatted);
    }

    let mut paths = Vec::new();
    for name in names {
        discover(Path::new(&name), &mut paths)?;
    }
    paths.sort();
    paths.dedup();
    if paths.is_empty() {
        return Err("no .tal files found".into());
    }
    if !check && !write && paths.len() != 1 {
        return Err("use --check or --write for multiple files".into());
    }

    let mut prepared = Vec::new();
    for path in paths {
        if path.extension().and_then(|extension| extension.to_str()) != Some("tal") {
            return Err(format!("expected a .tal file: {}", path.display()));
        }
        if write
            && fs::symlink_metadata(&path)
                .map_err(|error| format!("{}: {error}", path.display()))?
                .file_type()
                .is_symlink()
        {
            return Err(format!("refusing to replace symlink: {}", path.display()));
        }
        let original = fs::read(&path).map_err(|error| format!("{}: {error}", path.display()))?;
        let original_source = std::str::from_utf8(&original)
            .map_err(|error| format!("{}: {error}", path.display()))?;
        let formatted = format_checked(&path.display().to_string(), original_source)
            .map_err(|error| error.to_string())?
            .into_bytes();
        prepared.push((path, original, formatted));
    }

    let mut unchanged = true;
    for (path, original, formatted) in prepared {
        if write && original != formatted {
            replace_file(&path, &original, &formatted)?;
            println!("Formatted: {}", path.display());
        } else if check && original != formatted {
            println!("Needs formatting: {}", path.display());
        } else if !check && !write {
            io::stdout()
                .write_all(&formatted)
                .map_err(|error| error.to_string())?;
        }
        unchanged &= original == formatted;
    }
    Ok(unchanged || !check)
}
