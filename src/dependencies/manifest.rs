use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dependency {
    pub git: String,
    pub version: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    pub name: String,
    pub minimum_talia_version: String,
    pub dependencies: BTreeMap<String, Dependency>,
}

impl Manifest {
    pub fn parse(name: &str, text: &str) -> Result<Self, String> {
        let document = text
            .parse::<Document>()
            .map_err(|error| format!("{name}: {error}"))?;
        for (key, _) in document.iter() {
            if !matches!(key, "project" | "dependencies") {
                return Err(format!("{name}: unknown manifest key [{key}]"));
            }
        }
        let project = document
            .get("project")
            .and_then(Item::as_table)
            .ok_or_else(|| format!("{name}: missing manifest table [project]"))?;
        for (key, _) in project.iter() {
            if !matches!(key, "name" | "minimum-talia-version") {
                return Err(format!("{name}: unknown manifest key {key}"));
            }
        }
        let project_name = manifest_string(name, project, "name")?;
        let minimum = manifest_string(name, project, "minimum-talia-version")?;
        let mut dependencies = BTreeMap::new();
        if let Some(dependency_item) = document.get("dependencies") {
            let table = dependency_item
                .as_table()
                .ok_or_else(|| format!("{name}: dependencies must be a table"))?;
            for (dependency_name, item) in table.iter() {
                if !package_name(dependency_name) {
                    return Err(format!(
                        "{name}: dependency name {dependency_name} is not an identifier"
                    ));
                }
                let inline = item
                    .as_value()
                    .and_then(Value::as_inline_table)
                    .ok_or_else(|| {
                        format!(
                            "{name}: dependency {dependency_name} must be {{ git = \"...\", version = \"...\" }}"
                        )
                    })?;
                for (key, _) in inline.iter() {
                    if !matches!(key, "git" | "version") {
                        return Err(format!(
                            "{name}: unknown dependency key {key} for {dependency_name}"
                        ));
                    }
                }
                let git = inline.get("git").and_then(Value::as_str).ok_or_else(|| {
                    format!("{name}: dependency {dependency_name} is missing git")
                })?;
                let version = inline
                    .get("version")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        format!("{name}: dependency {dependency_name} is missing version")
                    })?;
                dependencies.insert(
                    dependency_name.to_string(),
                    Dependency {
                        git: git.to_string(),
                        version: version.to_string(),
                    },
                );
            }
        }
        let current = env!("CARGO_PKG_VERSION");
        if compare_versions(current, &minimum).is_lt() {
            return Err(format!(
                "{name}: Talia {current} is below required minimum Talia {minimum}"
            ));
        }
        Ok(Self {
            name: project_name,
            minimum_talia_version: minimum,
            dependencies,
        })
    }

    pub fn read(path: &Path) -> Result<Self, String> {
        let text =
            fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
        Self::parse(&path.to_string_lossy(), &text)
    }
}

fn manifest_string(name: &str, table: &Table, key: &str) -> Result<String, String> {
    table
        .get(key)
        .and_then(Item::as_value)
        .and_then(Value::as_str)
        .map(str::to_string)
        .ok_or_else(|| format!("{name}: missing manifest key {key}"))
}

#[cfg(feature = "native")]
pub(super) fn strip_comment(line: &str) -> &str {
    let mut quoted = false;
    let mut escaped = false;
    for (index, character) in line.char_indices() {
        if escaped {
            escaped = false;
        } else if quoted && character == '\\' {
            escaped = true;
        } else if character == '"' {
            quoted = !quoted;
        } else if character == '#' && !quoted {
            return &line[..index];
        }
    }
    line
}

pub(super) fn package_name(value: &str) -> bool {
    let mut characters = value.chars();
    characters
        .next()
        .is_some_and(|character| character.is_ascii_alphabetic() || character == '_')
        && characters.all(|character| character.is_ascii_alphanumeric() || character == '_')
}
