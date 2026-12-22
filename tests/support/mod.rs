#![allow(dead_code)]
use std::{
    fs,
    path::{Path, PathBuf},
};
use talia::{ast::*, check, emit, parser};

pub fn skip_without(tool: &str, available: bool, test: &str) -> bool {
    talia::test_tools::skip_without(tool, available, test)
}

pub fn skip_when_denied(denied: bool, test: &str, reason: &str) -> bool {
    talia::test_tools::skip_when_denied(denied, test, reason)
}

pub fn skip_optional(tool: &str, available: bool, test: &str) -> bool {
    talia::test_tools::skip_optional(tool, available, test)
}

pub fn test_name() -> String {
    let thread = std::thread::current();
    let name = thread
        .name()
        .filter(|name| *name != "main")
        .expect("support::test_name runs on the thread of a test");
    name.replace("::", ".")
}

pub fn test_folder(area: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(area)
        .join(test_name())
}

pub fn remove_kept_import(stderr: &[u8]) {
    let stderr = String::from_utf8_lossy(stderr);
    let kept = stderr
        .lines()
        .filter_map(|line| line.strip_prefix("note: the import stays at "))
        .filter_map(|rest| rest.split("; ").next());
    for file in kept {
        let Some(folder) = Path::new(file).parent() else {
            continue;
        };
        let named = folder
            .file_name()
            .is_some_and(|name| name.to_string_lossy().starts_with("talia-import-"));
        if named {
            fs::remove_dir_all(folder).unwrap();
        }
    }
}

pub const GATE_WARNING: &str = concat!(
    "warning: TLA+ import is experimental in this release. A result for an imported spec is ",
    "not covered by the guarantees of v",
    env!("CARGO_PKG_VERSION"),
    ". Compare it with TLC."
);

pub fn tla_flag(entry: impl AsRef<Path>) -> &'static [&'static str] {
    if entry
        .as_ref()
        .extension()
        .is_some_and(|extension| extension == "tla")
    {
        &["--experimental", "tla-import"]
    } else {
        &[]
    }
}

pub fn tla_args<'a>(args: &[&'a str]) -> Vec<&'a str> {
    let mut all = args.to_vec();
    all.extend_from_slice(args.get(1).map_or(&[][..], tla_flag));
    all
}

pub fn without_gate(stderr: &str) -> String {
    let rest = stderr
        .strip_prefix(GATE_WARNING)
        .map_or(stderr, |rest| rest.strip_prefix('\n').unwrap_or(rest));
    assert!(
        !rest.contains(GATE_WARNING),
        "the experimental warning is not the first line, or it is printed twice:\n{stderr}"
    );
    rest.to_string()
}

pub fn parse_file(relative: &str) -> Vec<Decl> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(relative);
    parser::parse(relative, &fs::read_to_string(path).unwrap()).unwrap()
}

pub fn fixture(name: &str) -> Vec<Decl> {
    parse_file(&format!("tests/compiler/fixtures/{name}.tal"))
}

pub fn compile(declarations: Vec<Decl>) -> Result<emit::Build> {
    emit::emit(&check::check(declarations)?, "Model")
}

pub fn build_fixture(name: &str) -> emit::Build {
    compile(fixture(name)).unwrap()
}

pub fn simple() -> Vec<Decl> {
    let mut declarations = parse_file("examples/public/drafts/simple.tal");
    declarations.extend(parse_file("examples/public/drafts/simple-execution.tal"));
    declarations
}

pub fn reject_fixture(name: &str, message: &str) {
    let error = compile(fixture(&format!("invalid/{name}")))
        .map(|_| ())
        .expect_err(name);
    assert!(error.message.contains(message), "{name}: {error}");
}

#[derive(Debug)]
pub struct Block {
    pub source: PathBuf,
    pub line: usize,
    pub kind: String,
    pub code: String,
}

pub const REQUIRED_REFERENCES: [&str; 3] = [
    "docs/reference/cli.md",
    "docs/reference/grammar.md",
    "docs/reference/language.md",
];

pub fn markdown_files() -> Vec<PathBuf> {
    fn collect(path: &Path, skip_dir_name: Option<&str>, files: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(path).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                if skip_dir_name.is_some_and(|name| path.file_name() == Some(name.as_ref())) {
                    continue;
                }
                collect(&path, skip_dir_name, files);
            } else if matches!(
                path.extension().and_then(|value| value.to_str()),
                Some("md" | "mdx")
            ) {
                files.push(path);
            }
        }
    }

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = vec![root.join("README.md")];
    collect(&root.join("docs"), None, &mut files);
    collect(&root.join("skills"), Some("docs"), &mut files);
    for required in REQUIRED_REFERENCES {
        assert!(
            files.contains(&root.join(required)),
            "missing required reference {required}"
        );
    }
    files.sort();
    files
}

pub fn talia_blocks(path: &Path) -> Vec<Block> {
    let text = fs::read_to_string(path).unwrap();
    let mut blocks = Vec::new();
    let mut current: Option<(usize, usize, String, String)> = None;
    for (index, line) in text.lines().enumerate() {
        let trimmed = line.trim_start();
        if let Some(info) = trimmed.strip_prefix("```talia") {
            assert!(current.is_none(), "nested fence in {}", path.display());
            current = Some((
                index + 1,
                line.len() - trimmed.len(),
                info.trim().to_string(),
                String::new(),
            ));
        } else if trimmed == "```" {
            if let Some((line, _, kind, code)) = current.take() {
                blocks.push(Block {
                    source: path.to_path_buf(),
                    line,
                    kind,
                    code,
                });
            }
        } else if let Some((_, indent, _, code)) = &mut current {
            let prefix = " ".repeat(*indent);
            code.push_str(line.strip_prefix(&prefix).unwrap_or(line));
            code.push('\n');
        }
    }
    assert!(
        current.is_none(),
        "unterminated fence in {}",
        path.display()
    );
    blocks
}
