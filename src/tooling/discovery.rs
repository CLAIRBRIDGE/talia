use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JavaStatus {
    pub path: PathBuf,
    pub version: String,
    pub major: u32,
}

pub fn cache_dir() -> Result<PathBuf, String> {
    #[cfg(windows)]
    {
        let root = env::var_os("LOCALAPPDATA").filter(|value| !value.is_empty()).ok_or(
            "LOCALAPPDATA is not set; set it to a writable directory, then run `talia setup` again",
        )?;
        Ok(PathBuf::from(root).join("talia"))
    }
    #[cfg(not(windows))]
    {
        if let Some(root) = env::var_os("XDG_CACHE_HOME").filter(|value| !value.is_empty()) {
            return Ok(PathBuf::from(root).join("talia"));
        }
        let home = env::var_os("HOME")
            .filter(|value| !value.is_empty())
            .ok_or("HOME is not set; set HOME or XDG_CACHE_HOME, then run `talia setup` again")?;
        Ok(PathBuf::from(home).join(".cache/talia"))
    }
}

pub fn cache_jar() -> Result<PathBuf, String> {
    Ok(cache_dir()?.join(TLC_JAR_NAME))
}

pub(crate) fn tlc_jar_path() -> Result<PathBuf, String> {
    match env::var_os("TALIA_TLC_JAR") {
        Some(path) => Ok(PathBuf::from(path)),
        None => cache_jar(),
    }
}

pub fn missing_jar_message(path: Option<&Path>) -> String {
    let location = path
        .map(|path| format!(" at {}", path.display()))
        .unwrap_or_default();
    format!(
        "TLC jar not found{location}. Run `talia setup` (online) or `talia setup --jar <path>` (offline), or set TALIA_TLC_JAR."
    )
}

pub(super) fn executable_names(name: &str, windows: bool, path_ext: Option<&str>) -> Vec<String> {
    if !windows || Path::new(name).extension().is_some() {
        return vec![name.into()];
    }
    path_ext
        .unwrap_or(".COM;.EXE;.BAT;.CMD")
        .split(';')
        .filter(|extension| !extension.is_empty())
        .map(|extension| {
            let separator = if extension.starts_with('.') { "" } else { "." };
            format!("{name}{separator}{extension}")
        })
        .collect()
}

pub(super) fn find_executable_in(
    name: &str,
    search_path: Option<&std::ffi::OsStr>,
    windows: bool,
    path_ext: Option<&str>,
) -> Option<PathBuf> {
    let path = Path::new(name);
    let candidates = executable_names(name, windows, path_ext);
    if path.components().count() > 1 {
        return candidates
            .into_iter()
            .map(PathBuf::from)
            .find(|candidate| candidate.is_file())
            .map(|candidate| fs::canonicalize(&candidate).unwrap_or(candidate));
    }
    search_path.and_then(|paths| {
        env::split_paths(&paths)
            .flat_map(|directory| {
                candidates
                    .clone()
                    .into_iter()
                    .map(move |candidate| directory.join(candidate))
            })
            .find(|candidate| candidate.is_file())
            .map(|candidate| fs::canonicalize(&candidate).unwrap_or(candidate))
    })
}

pub fn find_executable(name: &str) -> Option<PathBuf> {
    let path_ext = env::var("PATHEXT").ok();
    find_executable_in(
        name,
        env::var_os("PATH").as_deref(),
        cfg!(windows),
        path_ext.as_deref(),
    )
}

pub(super) fn parse_java_version(output: &str) -> Option<(String, u32)> {
    let marker = output.find("version")?;
    let rest = output[marker + "version".len()..].trim_start();
    let version = if let Some(quoted) = rest.strip_prefix('"') {
        quoted.split('"').next()?.to_string()
    } else {
        rest.split_whitespace().next()?.to_string()
    };
    let mut numbers = version.split('.');
    let first = numbers.next()?.parse::<u32>().ok()?;
    let major = if first == 1 {
        numbers.next()?.parse().ok()?
    } else {
        first
    };
    Some((version, major))
}

pub fn java_status() -> Result<JavaStatus, String> {
    let homebrew = PathBuf::from("/opt/homebrew/opt/openjdk/bin/java");
    let configured = env::var_os("TALIA_JAVA").filter(|value| !value.is_empty());
    let path = if let Some(configured) = configured {
        let configured = configured.to_string_lossy();
        find_executable(&configured).ok_or_else(|| {
            format!(
                "Java not found at {} (from TALIA_JAVA). Set TALIA_JAVA to a Java 11 or newer executable.",
                Path::new(configured.as_ref()).display()
            )
        })?
    } else if homebrew.is_file() {
        homebrew
    } else {
        find_executable("java")
            .ok_or("Java not found. Install Java 11 or newer and ensure `java` is on PATH.")?
    };
    let text = trace::tool_output(
        &path,
        &["-version".into()],
        std::time::Duration::from_secs(5),
        &format!("Java version probe at {}", path.display()),
    )?;
    let (version, major) = parse_java_version(&text).ok_or_else(|| {
        format!(
            "cannot read the Java version from {}. Install Java 11 or newer and ensure `java` is on PATH.",
            path.display()
        )
    })?;
    Ok(JavaStatus {
        path,
        version,
        major,
    })
}
