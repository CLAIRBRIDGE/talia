use super::tools::text;
use super::*;
use std::path::Path;

pub(super) const MAX_BYTES: u64 = 4 << 20;

pub(super) fn root(root: Option<&Path>, entry: Option<&Path>) -> Result<PathBuf, String> {
    let folder = match (root, entry) {
        (Some(root), _) => root.to_path_buf(),
        (None, Some(entry)) => entry
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .map_or_else(|| PathBuf::from("."), Path::to_path_buf),
        (None, None) => PathBuf::from("."),
    };
    let canonical = folder
        .canonicalize()
        .map_err(|error| format!("cannot use {} as the root: {error}", folder.display()))?;
    if canonical.is_dir() {
        Ok(canonical)
    } else {
        Err(format!("the root {} is not a folder", folder.display()))
    }
}

pub(super) fn resolve(root: &Path, given: &str) -> Result<PathBuf, String> {
    if given.is_empty() {
        return Err("path must name a .tal file".into());
    }
    let requested = root.join(given);
    let outside = || {
        format!(
            "{given:?} is outside the root {}: open takes only files under it",
            root.display()
        )
    };
    let canonical = match requested.canonicalize() {
        Ok(canonical) => canonical,
        Err(_) if !where_it_would_be(root, given).starts_with(root) => return Err(outside()),
        Err(_) => {
            return Err(format!(
                "there is no file at {given:?} under the root {}",
                root.display()
            ));
        }
    };
    if !canonical.starts_with(root) {
        return Err(outside());
    }
    let metadata = std::fs::metadata(&canonical).map_err(|_| format!("cannot read {given:?}"))?;
    if !metadata.is_file() {
        return Err(format!("{given:?} is not a regular file"));
    }
    if canonical
        .extension()
        .and_then(|extension| extension.to_str())
        != Some("tal")
    {
        return Err(format!(
            "{given:?} is not a .tal file: open takes only .tal files"
        ));
    }
    if metadata.len() > MAX_BYTES {
        return Err(format!(
            "{given:?} has {} bytes; open takes files of at most {MAX_BYTES} bytes",
            metadata.len()
        ));
    }
    Ok(canonical)
}

fn where_it_would_be(root: &Path, given: &str) -> PathBuf {
    use std::path::Component;
    let mut place = root.to_path_buf();
    let mut exists = true;
    for part in Path::new(given).components() {
        match part {
            Component::RootDir | Component::Prefix(_) => place = PathBuf::from(part.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                place.pop();
            }
            Component::Normal(name) => place.push(name),
        }
        if exists {
            match place.canonicalize() {
                Ok(canonical) => place = canonical,
                Err(_) => exists = false,
            }
        }
    }
    place
}

pub(super) fn call(session: &Session, arguments: &serde_json::Map<String, Value>) -> Value {
    if let Some(field) = arguments.keys().find(|field| field.as_str() != "path") {
        return text(format!("open has no argument {field:?}"), true);
    }
    let Some(given) = arguments.get("path").and_then(Value::as_str) else {
        return text("open needs path, the path of a .tal file".into(), true);
    };
    let path = match resolve(&session.root, given) {
        Ok(path) => path,
        Err(message) => return text(message, true),
    };
    match session.app.open(path) {
        Ok(body) => {
            *session.last_check.lock().unwrap() = None;
            *session.selected.lock().unwrap() = None;
            match index::model_index(&body) {
                Some(mut index) => {
                    index["opened"] = Value::String(given.to_string());
                    index["url"] = Value::String(session.page.clone());
                    text(index.to_string(), false)
                }
                None => text(body, true),
            }
        }
        Err(diagnostics) => text(diagnostics, true),
    }
}

pub(super) fn no_model(session: &Session) -> Value {
    text(
        format!(
            "No model is open. Call open with the path of a .tal file under {} first.",
            session.root.display()
        ),
        true,
    )
}
