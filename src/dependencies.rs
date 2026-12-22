use crate::hash;

use serde::{Deserialize, Serialize};

use std::{
    collections::BTreeMap,
    env, fs,
    path::{Component, Path, PathBuf},
};

use toml_edit::{Document, Item, Table, Value};

#[cfg(feature = "native")]
use std::collections::BTreeSet;

#[cfg(feature = "native")]
use toml_edit::InlineTable;

pub const LOCK_FILE: &str = "talia.lock";

const CACHE_MARKER: &str = ".talia-content-hash";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dependency_paths_and_escaping_symlinks_are_rejected() {
        assert!(validate_archive_path("../escape.tal").is_err());
        assert!(validate_archive_path("lib/../../escape.tal").is_err());
        assert!(validate_archive_path("/absolute.tal").is_err());
        assert!(validate_symlink("lib/link", b"../../escape").is_err());
        assert!(validate_symlink("lib/link", b"../inside.tal").is_ok());
    }

    #[test]
    fn manifests_parse_dependencies() {
        let manifest = Manifest::parse(
            "talia.toml",
            "[project]\nname = \"app\"\nminimum-talia-version = \"0.1.0\"\n\n[dependencies]\nzseq = { git = \"file:///work/zseq\", version = \"v1.2.0\" }\n",
        )
        .unwrap();
        assert_eq!(manifest.name, "app");
        assert_eq!(manifest.dependencies["zseq"].version, "v1.2.0");
    }

    #[test]
    fn release_semver_sorts_above_prerelease() {
        assert!(Semver::parse("v1.2.0").unwrap() > Semver::parse("1.2.0-rc.1").unwrap());
        assert!(Semver::parse("1.10.0").unwrap() > Semver::parse("1.9.9").unwrap());
    }
}

mod archive;
mod cache;
mod manifest;
mod project;
mod repository;
mod resolve;
mod version;

#[cfg(feature = "native")]
use archive::extract;
use archive::hash_directory;
pub use archive::validate_archive_path;
#[cfg(test)]
use archive::validate_symlink;
pub use cache::CachedPackage;
pub use cache::LockFile;
pub use cache::LockedPackage;
pub use cache::cache_dir;
pub use cache::locked_packages;
pub use manifest::Dependency;
pub use manifest::Manifest;
#[cfg(feature = "native")]
use manifest::package_name;
#[cfg(feature = "native")]
use manifest::strip_comment;
#[cfg(feature = "native")]
pub use project::add;
#[cfg(feature = "native")]
pub use project::find_project_root;
#[cfg(feature = "native")]
pub use project::tidy;
#[cfg(feature = "native")]
use repository::fetch_locked_package;
#[cfg(feature = "native")]
use repository::fetch_repository;
#[cfg(feature = "native")]
use repository::git_output;
#[cfg(feature = "native")]
use repository::highest_semver_tag;
#[cfg(feature = "native")]
use repository::manifest_at;
#[cfg(feature = "native")]
use repository::resolve_commit;
#[cfg(feature = "native")]
use resolve::resolve;
#[cfg(any(feature = "native", test))]
use version::Semver;
#[cfg(feature = "native")]
use version::commit_version;
use version::compare_versions;
use version::locked_satisfies;

#[cfg(feature = "native")]
mod blob_reader;
