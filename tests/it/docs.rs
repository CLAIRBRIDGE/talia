use crate::support;

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};
use support::{markdown_files, talia_blocks};
use talia::parser;

static TEMP_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("talia-docs-{}-{nanos}-{id}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn every_talia_documentation_block_is_checked() {
    let temporary = TempDir::new();
    let mut complete = 0;
    let mut fragments = 0;
    let mut skipped = 0;
    for path in markdown_files() {
        for block in talia_blocks(&path) {
            match block.kind.as_str() {
                "" => {
                    complete += 1;
                    let file = temporary.0.join(format!("complete-{complete}.tal"));
                    fs::write(&file, &block.code).unwrap();
                    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
                        .arg("validate")
                        .arg(&file)
                        .output()
                        .unwrap();
                    assert!(
                        output.status.success(),
                        "complete block at {}:{} failed validation:\n{}{}",
                        block.source.display(),
                        block.line,
                        String::from_utf8_lossy(&output.stdout),
                        String::from_utf8_lossy(&output.stderr)
                    );
                }
                "fragment" => {
                    fragments += 1;
                    let wrapped = format!(
                        "{}\n\ntype __DocMarker {{\n  __DocValue\n}}\n\nstate __doc_state: Bool\ninit {{ __doc_state = False }}\nstep {{ next {{}} }}\nspec __doc_spec {{}}\n",
                        block.code
                    );
                    parser::parse(
                        &format!("{}:{}", block.source.display(), block.line),
                        &wrapped,
                    )
                    .unwrap_or_else(|error| panic!("fragment failed to parse: {error}"));
                }
                kind if kind.starts_with("skip=") && kind.len() > "skip=".len() => {
                    skipped += 1;
                }
                kind => panic!(
                    "unknown talia fence kind {kind:?} at {}:{}",
                    block.source.display(),
                    block.line
                ),
            }
        }
    }
    assert!(
        complete > 0,
        "reference docs need a complete validated model"
    );
    eprintln!(
        "checked documentation blocks: {complete} complete, {fragments} fragments, {skipped} skipped"
    );
}

const SECTIONS: [(&str, &str); 16] = [
    ("setup", "Setup"),
    ("doctor", "Doctor"),
    ("upgrade", "Upgrade"),
    ("init", "Init"),
    ("add", "Git dependencies"),
    ("tidy", "Git dependencies"),
    ("compile", "Compile"),
    ("validate", "Validate"),
    ("import", "Import"),
    ("check", "Check"),
    ("eval", "Eval"),
    ("fmt", "Format"),
    ("view", "View"),
    ("serve", "Serve"),
    ("mcp", "MCP"),
    ("lsp", "LSP"),
];

fn help_text(args: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(args)
        .output()
        .unwrap();
    assert!(output.status.success(), "talia {}", args.join(" "));
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn listed_commands(help: &str) -> Vec<String> {
    help.lines()
        .skip_while(|line| line.trim() != "Commands:")
        .skip(1)
        .take_while(|line| !line.trim().is_empty())
        .filter_map(|line| line.split_whitespace().next())
        .filter(|name| *name != "help")
        .map(str::to_string)
        .collect()
}

fn long_flags(text: &str) -> Vec<String> {
    text.split(|character: char| character.is_whitespace() || matches!(character, ',' | '`' | '|'))
        .map(|word| {
            word.chars()
                .take_while(|character| character.is_ascii_alphanumeric() || *character == '-')
                .collect::<String>()
        })
        .filter(|flag| {
            flag.len() > 2
                && flag.starts_with("--")
                && !matches!(flag.as_str(), "--help" | "--version")
        })
        .collect()
}

fn listed_flags(help: &str) -> Vec<String> {
    help.lines()
        .map(str::trim_start)
        .filter(|line| line.starts_with('-') && !line.starts_with("- "))
        .flat_map(|line| long_flags(line.split("  ").next().unwrap_or("")))
        .collect()
}

fn section<'a>(docs: &'a str, title: &str) -> &'a str {
    let heading = format!("\n## {title}\n");
    let start = docs
        .find(&heading)
        .unwrap_or_else(|| panic!("docs/reference/cli.md has no section {title}"))
        + heading.len();
    let end = docs[start..]
        .find("\n## ")
        .map_or(docs.len(), |offset| start + offset);
    &docs[start..end]
}

fn claimed_flags(section: &str, command: &str) -> Vec<String> {
    let usage = format!("talia {command}");
    section
        .lines()
        .filter_map(|line| {
            if let Some(row) = line.strip_prefix("| `--") {
                Some(format!("--{}", row.split('`').next().unwrap_or("")))
            } else if line.starts_with(&usage) {
                Some(line.to_string())
            } else {
                None
            }
        })
        .flat_map(|text| long_flags(&text))
        .collect()
}

fn contains_word(text: &str, word: &str) -> bool {
    text.match_indices(word).any(|(at, _)| {
        !text[at + word.len()..]
            .chars()
            .next()
            .is_some_and(|next| next.is_ascii_alphanumeric() || next == '-' || next == '_')
    })
}

#[test]
fn help_commands_and_flags_are_documented() {
    let docs =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/reference/cli.md"))
            .unwrap();
    let commands = listed_commands(&help_text(&["--help"]));
    let expected = SECTIONS.map(|(command, _)| command);
    assert_eq!(commands, expected, "the subcommands of talia --help");
    let mut flags = 0;
    for (command, title) in SECTIONS {
        let text = section(&docs, title);
        assert!(
            contains_word(text, &format!("talia {command}")),
            "the section {title} of docs/reference/cli.md does not name talia {command}"
        );
        let help = help_text(&[command, "--help"]);
        assert!(
            listed_commands(&help).is_empty(),
            "talia {command} has subcommands; this test reads only flags"
        );
        let own = listed_flags(&help);
        for flag in &own {
            assert!(
                contains_word(text, flag),
                "help flag {flag} of talia {command} is missing from the section {title} of docs/reference/cli.md"
            );
            flags += 1;
        }
        for flag in claimed_flags(text, command) {
            assert!(
                own.contains(&flag),
                "the section {title} of docs/reference/cli.md lists {flag}, which talia {command} --help does not have"
            );
        }
    }
    assert!(
        flags >= 50,
        "unexpectedly few flags in the help texts: {flags}"
    );
}

#[test]
fn every_subcommand_has_long_and_short_help() {
    for (command, _) in SECTIONS {
        for flag in ["--help", "-h"] {
            let output = Command::new(env!("CARGO_BIN_EXE_talia"))
                .args([command, flag])
                .output()
                .unwrap();
            let text = format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(output.status.success(), "talia {command} {flag}: {text}");
            assert!(
                text.starts_with(&format!("Usage: talia {command}")),
                "talia {command} {flag}: {text}"
            );
        }
    }
}

#[test]
fn skill_docs_mirror_matches_learn_and_reference_docs() {
    fn collect(root: &Path, current: &Path, files: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(current).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                collect(root, &path, files);
            } else {
                files.push(path.strip_prefix(root).unwrap().to_path_buf());
            }
        }
    }

    let repo = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mirror = repo.join("skills/talia/references/docs");
    assert!(
        mirror.is_dir(),
        "missing skills/talia/references/docs; run `bun scripts/ci/sync_skill_docs.ts`"
    );

    let mut expected = Vec::new();
    for (section, dir_rel) in [("learn", "docs/learn"), ("reference", "docs/reference")] {
        let dir = repo.join(dir_rel);
        let mut section_files = Vec::new();
        collect(&dir, &dir, &mut section_files);
        for rel in section_files {
            expected.push((Path::new(section).join(&rel), dir.join(rel)));
        }
    }
    expected.sort_by(|a, b| a.0.cmp(&b.0));

    let mut actual = Vec::new();
    collect(&mirror, &mirror, &mut actual);
    actual.sort();

    let expected_rels: Vec<&PathBuf> = expected.iter().map(|(rel, _)| rel).collect();
    let actual_rels: Vec<&PathBuf> = actual.iter().collect();
    assert_eq!(
        actual_rels, expected_rels,
        "skills/talia/references/docs file list drifted from docs/{{learn,reference}}; run `bun scripts/ci/sync_skill_docs.ts`"
    );

    for (rel, source_path) in &expected {
        let source = fs::read(source_path).unwrap();
        let copy = fs::read(mirror.join(rel)).unwrap();
        assert_eq!(
            copy,
            source,
            "skills/talia/references/docs/{} differs from {}; run `bun scripts/ci/sync_skill_docs.ts`",
            rel.display(),
            source_path.display()
        );
    }
}
