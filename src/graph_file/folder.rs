use super::{META_FILE, STATES_FILE, STEPS_FILE};
use crate::budget::Graph;
use crate::hash::Sha256;
use crate::source_record::SourceFile;
use std::{
    fs, io,
    path::{Path, PathBuf},
};

const FILES: [&str; 3] = [STATES_FILE, STEPS_FILE, META_FILE];

struct HashWriter(Sha256);

impl io::Write for HashWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.update(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub fn run_id(graph: &Graph, sources: &[SourceFile]) -> String {
    let mut writer = HashWriter(Sha256::new());
    writer.0.update(b"talia-graph-run-v1\0");
    let _ = serde_json::to_writer(&mut writer, &graph.variables);
    writer.0.update(b"\0");
    let _ = serde_json::to_writer(&mut writer, &graph.paths);
    writer.0.update(b"\0");
    let _ = serde_json::to_writer(&mut writer, &graph.values);
    writer.0.update(b"\0");
    let _ = serde_json::to_writer(&mut writer, &graph.initial);
    writer.0.update(b"\0");
    let _ = serde_json::to_writer(&mut writer, &graph.actions);
    writer.0.update(b"\0");
    let _ = serde_json::to_writer(&mut writer, sources);
    writer.0.update(b"\0");
    writer.0.update(&(graph.states.len() as u64).to_be_bytes());
    for row in &graph.states {
        writer.0.update(&(row.len() as u64).to_be_bytes());
        for cell in row {
            match cell {
                Some(index) => {
                    writer.0.update(&[1]);
                    writer.0.update(&index.to_be_bytes());
                }
                None => writer.0.update(&[0]),
            }
        }
    }
    writer.0.update(&(graph.edges.len() as u64).to_be_bytes());
    for edge in &graph.edges {
        for part in edge {
            writer.0.update(&(*part as u64).to_be_bytes());
        }
    }
    writer.0.checksum()[..16].to_string()
}

pub(super) fn replace(
    dir: &Path,
    write: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<(), String> {
    if dir.exists() && !only_graph_files(dir)? {
        return Err(format!(
            "{} exists and is not a graph folder; name a new folder",
            dir.display()
        ));
    }
    let new = sibling(dir, "new")?;
    remove(&new)?;
    fs::create_dir_all(&new)
        .map_err(|error| format!("cannot create {}: {error}", new.display()))?;
    if let Err(error) = write(&new) {
        let _ = remove(&new);
        return Err(error);
    }
    let old = sibling(dir, "old")?;
    if dir.exists() {
        remove(&old)?;
        fs::rename(dir, &old)
            .map_err(|error| format!("cannot move {} away: {error}", dir.display()))?;
    }
    if let Err(error) = fs::rename(&new, dir) {
        let _ = fs::rename(&old, dir);
        let _ = remove(&new);
        return Err(format!("cannot write {}: {error}", dir.display()));
    }
    remove(&old)
}

fn sibling(dir: &Path, part: &str) -> Result<PathBuf, String> {
    let mut name = dir
        .file_name()
        .ok_or_else(|| format!("{} names no folder", dir.display()))?
        .to_os_string();
    name.push(format!(".talia-{part}-{}", std::process::id()));
    Ok(dir.with_file_name(name))
}

fn only_graph_files(dir: &Path) -> Result<bool, String> {
    let cannot = |error: io::Error| format!("cannot read {}: {error}", dir.display());
    for entry in fs::read_dir(dir).map_err(cannot)? {
        let entry = entry.map_err(cannot)?;
        let file = entry.file_type().map_err(cannot)?.is_file();
        if !file || !FILES.iter().any(|name| entry.file_name() == *name) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn remove(dir: &Path) -> Result<(), String> {
    if !dir.exists() {
        return Ok(());
    }
    for name in FILES {
        match fs::remove_file(dir.join(name)) {
            Err(error) if error.kind() != io::ErrorKind::NotFound => {
                return Err(format!(
                    "cannot remove {}: {error}",
                    dir.join(name).display()
                ));
            }
            _ => {}
        }
    }
    fs::remove_dir(dir).map_err(|error| format!("cannot remove {}: {error}", dir.display()))
}
