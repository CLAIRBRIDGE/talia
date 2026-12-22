use std::path::{Path, PathBuf};

pub fn specifications() -> Option<PathBuf> {
    let path = std::env::var_os("TALIA_TLA_EXAMPLES").filter(|path| !path.is_empty())?;
    let path = PathBuf::from(path);
    Some(resolve(&path).unwrap_or_else(|error| {
        panic!(
            "TALIA_TLA_EXAMPLES must name the Examples checkout or its specifications directory ({}): {error}",
            path.display()
        )
    }))
}

fn resolve(path: &Path) -> std::io::Result<PathBuf> {
    let path = path.canonicalize()?;
    let nested = path.join("specifications");
    let path = if nested.is_dir() { nested } else { path };
    if !path.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::NotADirectory,
            path.display().to_string(),
        ));
    }
    Ok(path)
}

#[cfg(test)]
#[test]
fn checkout_and_specifications_resolve_to_the_same_directory() {
    let root = std::env::temp_dir().join(format!("talia-examples-path-{}", std::process::id()));
    let specifications = root.join("specifications");
    std::fs::create_dir_all(&specifications).unwrap();
    assert_eq!(
        resolve(&root).unwrap(),
        specifications.canonicalize().unwrap()
    );
    assert_eq!(resolve(&root).unwrap(), resolve(&specifications).unwrap());
    assert!(resolve(&root.join("missing")).is_err());
    let file = specifications.join("not-a-directory");
    std::fs::write(&file, "").unwrap();
    assert!(resolve(&file).is_err());
    std::fs::remove_dir_all(root).unwrap();
}
