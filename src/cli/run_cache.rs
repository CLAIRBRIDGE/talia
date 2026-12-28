use super::*;
use std::time::UNIX_EPOCH;
use talia::source_record::SourceFile;

const ENV_DIR: &str = "TALIA_RUN_CACHE_DIR";
const MAX_ENTRIES: usize = 32;
const MAX_TOTAL_BYTES: u64 = 16 * 1024 * 1024;
const MAX_FILE_BYTES: usize = 4 * 1024 * 1024;

pub(super) fn save(entry: &Path, report_json: &str) {
    let Some(dir) = cache_dir() else {
        return;
    };
    save_in(&dir, entry, report_json, MAX_ENTRIES, MAX_TOTAL_BYTES);
}

pub(super) fn lookup(entry: &Path) -> Option<PathBuf> {
    let dir = cache_dir()?;
    lookup_in(&dir, entry)
}

fn cache_dir() -> Option<PathBuf> {
    if let Some(dir) = env::var_os(ENV_DIR).filter(|value| !value.is_empty()) {
        return Some(PathBuf::from(dir));
    }
    if let Some(xdg) = env::var_os("XDG_CACHE_HOME").filter(|value| !value.is_empty()) {
        return Some(PathBuf::from(xdg).join("talia").join("runs"));
    }
    let home = env::var_os("HOME")
        .or_else(|| env::var_os("USERPROFILE"))
        .filter(|value| !value.is_empty())?;
    Some(
        PathBuf::from(home)
            .join(".cache")
            .join("talia")
            .join("runs"),
    )
}

fn entry_file(dir: &Path, entry: &Path) -> PathBuf {
    let canonical = fs::canonicalize(entry).unwrap_or_else(|_| entry.to_path_buf());
    let hash = certification::checksum(canonical.to_string_lossy().as_bytes());
    dir.join(format!("{}.json", &hash[..32]))
}

fn save_in(dir: &Path, entry: &Path, report_json: &str, max_entries: usize, max_bytes: u64) {
    if report_json.len() > MAX_FILE_BYTES {
        return;
    }
    if fs::create_dir_all(dir).is_err() {
        return;
    }
    let target = entry_file(dir, entry);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let tmp = dir.join(format!(".tmp-{}-{nanos}.json", process::id()));
    if fs::write(&tmp, report_json.as_bytes()).is_err() {
        let _ = fs::remove_file(&tmp);
        return;
    }
    if fs::rename(&tmp, &target).is_err() {
        let _ = fs::remove_file(&tmp);
        return;
    }
    prune_dir(dir, &target, max_entries, max_bytes);
}

fn prune_dir(dir: &Path, keep: &Path, max_entries: usize, max_bytes: u64) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut files: Vec<(PathBuf, bool, SystemTime, u64)> = Vec::new();
    for item in entries.flatten() {
        let path = item.path();
        let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        if name.starts_with('.') || !name.ends_with(".json") {
            continue;
        }
        let Ok(meta) = item.metadata() else {
            continue;
        };
        if !meta.is_file() {
            continue;
        }
        let modified = meta.modified().unwrap_or(UNIX_EPOCH);
        let pinned = path == keep;
        files.push((path, pinned, modified, meta.len()));
    }
    // Pin the just-written entry first, then sort newest mtime first.
    files.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| b.2.cmp(&a.2)));
    let mut kept_count = 0usize;
    let mut kept_bytes = 0u64;
    for (path, pinned, _, size) in files {
        let fits = kept_count < max_entries && kept_bytes.saturating_add(size) <= max_bytes;
        if pinned || fits {
            kept_count += 1;
            kept_bytes = kept_bytes.saturating_add(size);
        } else {
            let _ = fs::remove_file(path);
        }
    }
}

fn lookup_in(dir: &Path, entry: &Path) -> Option<PathBuf> {
    let target = entry_file(dir, entry);
    if !target.is_file() {
        return None;
    }
    let provider = modules::DiskProvider::new(entry).ok()?;
    let project = modules::load(&provider, provider.entry()).ok()?;
    let current: Vec<(&str, &str)> = project
        .sources
        .iter()
        .filter(|source| !source.builtin)
        .map(|source| (source.name.as_str(), source.text.as_str()))
        .collect();
    if current.is_empty() {
        return None;
    }
    let text = fs::read_to_string(&target).ok()?;
    let value: serde_json::Value = serde_json::from_str(&text).ok()?;
    if value.get("format").and_then(|v| v.as_str()) != Some("talia-check-v1") {
        return None;
    }
    if !value.get("jobs").is_some_and(|v| v.is_array()) {
        return None;
    }
    let sources: Vec<SourceFile> = serde_json::from_value(value.get("sources")?.clone()).ok()?;
    if talia::source_record::difference(&sources, &current).is_some() {
        return None;
    }
    Some(target)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_dir(name: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        let path =
            env::temp_dir().join(format!("talia-run-cache-{}-{name}-{nanos}", process::id()));
        fs::create_dir_all(&path).unwrap();
        path
    }

    fn sample_report(entry: &Path, text: &str) -> String {
        let sources =
            talia::source_record::record([(entry.to_string_lossy().as_ref(), text)], true);
        talia::source_record::with_sources(
            r#"{"format":"talia-check-v1","jobs":[{"property":"ok","actual":"Holds"}]}"#.into(),
            &sources,
        )
    }

    #[test]
    fn save_lookup_and_source_change_invalidation() {
        let dir = temp_dir("roundtrip");
        let cache = dir.join("cache");
        let model = dir.join("m.tal");
        let v1 = "state x: 0..1\ninit { x = 0 }\naction tick { next { x' = x } }\nstep { choose { tick } }\nspec main { allow Deadlock }\n";
        fs::write(&model, v1).unwrap();

        assert!(lookup_in(&cache, &model).is_none());
        let report = sample_report(&model, v1);
        save_in(&cache, &model, &report, MAX_ENTRIES, MAX_TOTAL_BYTES);
        let found = lookup_in(&cache, &model).expect("cached report matches");
        assert!(found.starts_with(&cache));

        // Editing the model invalidates the cache lookup.
        let v2 = v1.replace("0..1", "0..2");
        fs::write(&model, &v2).unwrap();
        assert!(lookup_in(&cache, &model).is_none());

        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn skips_oversized_reports_and_evicts_oldest_entries() {
        let dir = temp_dir("lru");
        let cache = dir.join("cache");
        let m1 = dir.join("a.tal");
        let m2 = dir.join("b.tal");
        let m3 = dir.join("c.tal");
        let body = "state x: 0..1\ninit { x = 0 }\naction tick { next { x' = x } }\nstep { choose { tick } }\nspec main { allow Deadlock }\n";
        for path in [&m1, &m2, &m3] {
            fs::write(path, body).unwrap();
        }

        // Oversized report is not saved.
        let huge = "x".repeat(MAX_FILE_BYTES + 1);
        save_in(&cache, &m1, &huge, 2, MAX_TOTAL_BYTES);
        assert!(lookup_in(&cache, &m1).is_none());

        // Bounded entry count evicts the oldest entry.
        save_in(&cache, &m1, &sample_report(&m1, body), 2, MAX_TOTAL_BYTES);
        thread::sleep(Duration::from_millis(15));
        save_in(&cache, &m2, &sample_report(&m2, body), 2, MAX_TOTAL_BYTES);
        thread::sleep(Duration::from_millis(15));
        save_in(&cache, &m3, &sample_report(&m3, body), 2, MAX_TOTAL_BYTES);
        assert!(lookup_in(&cache, &m1).is_none(), "oldest entry evicted");
        assert!(lookup_in(&cache, &m2).is_some());
        assert!(lookup_in(&cache, &m3).is_some());

        // Bounded total byte cap keeps only the newest entry when budget fits just one.
        let r3 = sample_report(&m3, body);
        save_in(&cache, &m3, &r3, 32, r3.len() as u64);
        assert!(lookup_in(&cache, &m2).is_none(), "evicted by byte cap");
        assert!(lookup_in(&cache, &m3).is_some());

        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn corrupt_cache_file_is_ignored() {
        let dir = temp_dir("corrupt");
        let cache = dir.join("cache");
        let model = dir.join("m.tal");
        let body = "state x: 0..1\ninit { x = 0 }\naction tick { next { x' = x } }\nstep { choose { tick } }\nspec main { allow Deadlock }\n";
        fs::write(&model, body).unwrap();
        fs::create_dir_all(&cache).unwrap();
        fs::write(entry_file(&cache, &model), "{not valid json").unwrap();
        assert!(lookup_in(&cache, &model).is_none());
        fs::remove_dir_all(&dir).unwrap();
    }
}
