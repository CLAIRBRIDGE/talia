use std::{path::PathBuf, sync::Arc};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolverKind {
    Main,
    RetainedPinned,
    Unsupported(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SourceOrigin {
    SpecificationFolder,
    Library(String),
    StandardArchive(String),
    Classpath(String),
    Overlay(String),
    PinnedLaterBlock,
}

#[derive(Clone, Debug)]
pub struct Resource {
    pub name: String,
    pub identity: String,
    pub bytes: Arc<[u8]>,
}

impl Resource {
    pub fn new(name: &str, identity: &str, bytes: &[u8]) -> Self {
        Self {
            name: name.into(),
            identity: identity.into(),
            bytes: bytes.into(),
        }
    }
}

#[derive(Clone, Debug)]
pub enum SourceEntry {
    Directory(PathBuf),
    Resources {
        identity: String,
        modules: Vec<Resource>,
    },
}

#[derive(Clone, Debug)]
pub struct StandardArchive {
    pub revision: String,
    pub entry: SourceEntry,
}

impl StandardArchive {
    pub fn reference() -> Self {
        macro_rules! resource {
            ($name:literal) => {
                Resource::new(
                    $name,
                    concat!("reference:5a47802/StandardModules/", $name, ".tla"),
                    include_bytes!(concat!(
                        "../../../libraries/tla/reference-5a47802/",
                        $name,
                        ".tla"
                    )),
                )
            };
        }
        Self {
            revision: "5a47802".into(),
            entry: SourceEntry::Resources {
                identity: "reference:5a47802/StandardModules".into(),
                modules: vec![
                    resource!("Naturals"),
                    resource!("Integers"),
                    resource!("Sequences"),
                    resource!("FiniteSets"),
                    resource!("TLC"),
                    resource!("Bags"),
                    resource!("Randomization"),
                    resource!("RealTime"),
                    resource!("Reals"),
                    resource!("Toolbox"),
                ],
            },
        }
    }
}

#[derive(Clone, Debug)]
pub struct OverrideClass {
    pub module: String,
    pub class_identity: String,
    pub byte_digest: Option<String>,
    pub support_boundary: Option<String>,
}

#[derive(Clone, Debug)]
pub struct SourceOverlay {
    pub module: String,
    pub resource: String,
    pub byte_digest: String,
    pub library_index: usize,
}

#[derive(Clone, Debug)]
pub struct ResolverProfile {
    pub kind: ResolverKind,
    pub specification_folder: PathBuf,
    pub libraries: Vec<SourceEntry>,
    pub standard_archive: StandardArchive,
    pub classpath: Vec<SourceEntry>,
    pub override_classes: Vec<OverrideClass>,
    pub overlays: Vec<SourceOverlay>,
    pub companion_archives: Vec<String>,
}

impl ResolverProfile {
    pub fn local(kind: ResolverKind, folder: PathBuf, standard_archive: StandardArchive) -> Self {
        Self {
            kind,
            specification_folder: folder,
            standard_archive,
            libraries: Vec::new(),
            classpath: Vec::new(),
            override_classes: Vec::new(),
            overlays: Vec::new(),
            companion_archives: Vec::new(),
        }
    }

    pub fn import(folder: PathBuf) -> Self {
        Self::import_with(folder, crate::tla_input::sources::library_folder())
    }

    pub fn import_with(folder: PathBuf, library: Option<PathBuf>) -> Self {
        let mut profile = Self::local(
            ResolverKind::RetainedPinned,
            folder,
            StandardArchive::reference(),
        );
        if let Some(library) = library {
            profile.libraries.push(SourceEntry::Directory(library));
        }
        profile.append_shipped_overlay();
        profile.override_classes = super::support::builtin_classes();
        profile
    }

    pub fn append_shipped_overlay(&mut self) {
        let library_index = self.libraries.len();
        let modules = super::super::sources::shipped_names()
            .map(|name| {
                let text = super::super::sources::shipped(name).unwrap();
                let identity = format!("<talia>/{name}.tla");
                self.overlays.push(SourceOverlay {
                    module: name.into(),
                    resource: identity.clone(),
                    byte_digest: crate::hash::checksum(text.as_bytes()),
                    library_index,
                });
                Resource::new(name, &identity, text.as_bytes())
            })
            .collect();
        self.libraries.push(SourceEntry::Resources {
            identity: "shipped-overlay".into(),
            modules,
        });
    }
}
