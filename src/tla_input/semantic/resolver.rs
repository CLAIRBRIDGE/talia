use super::{ResolverKind, ResolverProfile, SourceEntry, SourceOrigin};
use crate::tla_input::files;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    sync::Arc,
};

#[derive(Clone)]
pub(super) struct Selected {
    pub identity: String,
    pub path: String,
    pub bytes: Arc<[u8]>,
    pub origin: SourceOrigin,
    pub block: Option<String>,
    pub external_stem: Option<String>,
}

#[derive(Default)]
pub(super) struct Resolver {
    frozen: BTreeMap<String, Arc<[u8]>>,
    paths: BTreeMap<PathBuf, String>,
}

impl Resolver {
    pub fn file(&mut self, path: &Path, origin: SourceOrigin) -> Result<Option<Selected>, String> {
        let identity = if let Some(identity) = self.paths.get(path) {
            identity.clone()
        } else {
            let canonical = match fs::canonicalize(path) {
                Ok(path) => path,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
                Err(error) => {
                    return Err(format!(
                        "Cannot read source file {}: {error}",
                        path.display()
                    ));
                }
            };
            let identity = canonical.display().to_string();
            self.paths.insert(path.to_path_buf(), identity.clone());
            identity
        };
        let bytes = if let Some(bytes) = self.frozen.get(&identity) {
            bytes.clone()
        } else {
            let bytes: Arc<[u8]> = fs::read(path)
                .map_err(|error| format!("Cannot read source file {}: {error}", path.display()))?
                .into();
            self.frozen.insert(identity.clone(), bytes.clone());
            bytes
        };
        Ok(Some(Selected {
            identity,
            path: path.display().to_string(),
            bytes,
            origin,
            block: None,
            external_stem: path.file_stem().map(|s| s.to_string_lossy().into_owned()),
        }))
    }

    fn entry(
        &mut self,
        entry: &SourceEntry,
        name: &str,
        origin: SourceOrigin,
    ) -> Result<Option<Selected>, String> {
        match entry {
            SourceEntry::Directory(folder) => {
                self.file(&folder.join(format!("{name}.tla")), origin)
            }
            SourceEntry::Resources { modules, .. } => {
                let Some(resource) = modules.iter().find(|r| r.name == name) else {
                    return Ok(None);
                };
                let bytes = self
                    .frozen
                    .entry(resource.identity.clone())
                    .or_insert_with(|| resource.bytes.clone())
                    .clone();
                Ok(Some(Selected {
                    identity: resource.identity.clone(),
                    path: resource.identity.clone(),
                    bytes,
                    origin,
                    block: None,
                    external_stem: Some(name.into()),
                }))
            }
        }
    }

    pub fn find(
        &mut self,
        profile: &ResolverProfile,
        name: &str,
        owner: &Selected,
    ) -> Result<Option<Selected>, String> {
        let local = profile.specification_folder.join(format!("{name}.tla"));
        if let Some(selected) = self.file(&local, SourceOrigin::SpecificationFolder)? {
            return Ok(Some(selected));
        }
        if profile.kind == ResolverKind::RetainedPinned
            && std::str::from_utf8(&owner.bytes).is_ok_and(|text| files::holds_module(text, name))
        {
            return Ok(Some(Selected {
                block: Some(name.into()),
                origin: SourceOrigin::PinnedLaterBlock,
                external_stem: None,
                ..owner.clone()
            }));
        }
        for (index, entry) in profile.libraries.iter().enumerate() {
            let origin = if profile
                .overlays
                .iter()
                .any(|o| o.library_index == index && o.module == name)
            {
                SourceOrigin::Overlay(entry_identity(entry))
            } else {
                SourceOrigin::Library(entry_identity(entry))
            };
            if let Some(selected) = self.entry(entry, name, origin)? {
                return Ok(Some(selected));
            }
        }
        if let Some(selected) = self.entry(
            &profile.standard_archive.entry,
            name,
            SourceOrigin::StandardArchive(profile.standard_archive.revision.clone()),
        )? {
            return Ok(Some(selected));
        }
        for entry in &profile.classpath {
            if let Some(selected) =
                self.entry(entry, name, SourceOrigin::Classpath(entry_identity(entry)))?
            {
                return Ok(Some(selected));
            }
        }
        Ok(None)
    }
}

fn entry_identity(entry: &SourceEntry) -> String {
    match entry {
        SourceEntry::Directory(path) => path.display().to_string(),
        SourceEntry::Resources { identity, .. } => identity.clone(),
    }
}

pub(super) fn lexical_view(text: &str, block: Option<&str>) -> String {
    let Some(selected) = files::module_text(text, block) else {
        return text.into();
    };
    text.split('\n')
        .zip(selected.split('\n'))
        .map(|(original, selected)| {
            if selected.is_empty() {
                " ".repeat(original.len())
            } else {
                original.into()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}
