#[cfg(feature = "native")]
use super::*;

#[cfg(feature = "native")]
#[derive(Clone)]
struct ResolvedPackage {
    locked: LockedPackage,
    manifest: Manifest,
}

#[cfg(feature = "native")]
pub(super) fn resolve(root: &Manifest) -> Result<LockFile, String> {
    let root_requirements = root.dependencies.clone();
    let mut requirements = root_requirements.clone();
    let mut memo = BTreeMap::<(String, String), std::sync::Arc<ResolvedPackage>>::new();
    let mut repositories = BTreeMap::new();
    for _ in 0..100 {
        let mut packages = BTreeMap::new();
        for (name, dependency) in &requirements {
            let key = (dependency.git.clone(), dependency.version.clone());
            let package = if let Some(package) = memo.get(&key) {
                package.clone()
            } else {
                if !repositories.contains_key(&dependency.git) {
                    repositories.insert(dependency.git.clone(), fetch_repository(&dependency.git)?);
                }
                let repository = &repositories[&dependency.git];
                let commit = resolve_commit(repository, &dependency.version)?;
                let package_manifest = manifest_at(repository, &commit)?;
                if package_manifest.name != *name {
                    return Err(format!(
                        "dependency {name} declares project name {}",
                        package_manifest.name
                    ));
                }
                let content_hash = extract(repository, &commit)?;
                let package = std::sync::Arc::new(ResolvedPackage {
                    locked: LockedPackage {
                        name: name.clone(),
                        git: dependency.git.clone(),
                        version: dependency.version.clone(),
                        commit,
                        content_hash,
                    },
                    manifest: package_manifest,
                });
                memo.insert(key, package.clone());
                package
            };
            packages.insert(name.clone(), package);
        }
        let mut next = root_requirements.clone();
        for package in packages.values() {
            for (name, dependency) in &package.manifest.dependencies {
                merge_requirement(&mut next, name, dependency)?;
            }
        }
        if next == requirements {
            return Ok(LockFile {
                version: 1,
                packages: packages
                    .into_values()
                    .map(|package| package.locked.clone())
                    .collect(),
            });
        }
        requirements = next;
    }
    Err("dependency resolution did not converge".into())
}

#[cfg(feature = "native")]
fn merge_requirement(
    requirements: &mut BTreeMap<String, Dependency>,
    name: &str,
    candidate: &Dependency,
) -> Result<(), String> {
    let Some(current) = requirements.get(name) else {
        requirements.insert(name.to_string(), candidate.clone());
        return Ok(());
    };
    if current.git != candidate.git {
        return Err(format!(
            "dependency {name} is requested from both {} and {}",
            current.git, candidate.git
        ));
    }
    match (
        Semver::parse(&current.version),
        Semver::parse(&candidate.version),
    ) {
        (Some(current_version), Some(candidate_version)) => {
            if candidate_version > current_version {
                requirements.insert(name.to_string(), candidate.clone());
            }
            Ok(())
        }
        (None, None) if current.version == candidate.version => Ok(()),
        _ => Err(format!(
            "dependency {name} has incompatible requirements {} and {}",
            current.version, candidate.version
        )),
    }
}
