use crate::support;

use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
};
use support::{markdown_files, talia_blocks};
use talia::{
    backend, check,
    format::{format_checked, format_source},
    modules, parser,
};

static TEMPORARY_SERIAL: AtomicU64 = AtomicU64::new(0);

#[test]
fn coalesce_mix_warns_and_formats_idempotently() {
    let source = "state value: Int?\ninit { value = None }\nstep { next {} }\ninvariant arithmetic { (value ?? 1 + 2) == 3 }\ninvariant chain { (None ?? value ?? 3) == 3 }\nspec main {}\n";
    let checked = check::check(parser::parse("coalesce.tal", source).unwrap()).unwrap();
    let warnings = check::warnings(&checked);
    assert_eq!(warnings.len(), 1);
    assert_eq!(
        warnings[0].message,
        "+ binds tighter than ??; write value ?? (1 + 2)"
    );
    assert!(warnings[0].help.is_empty());
    let formatted = format_checked("coalesce.tal", source).unwrap();
    assert!(formatted.contains("invariant arithmetic { (value ?? (1 + 2)) == 3 }"));
    assert!(formatted.contains("invariant chain { (None ?? value ?? 3) == 3 }"));
    assert_eq!(
        format_checked("coalesce.tal", &formatted).unwrap(),
        formatted
    );
    let checked = check::check(parser::parse("coalesce.tal", &formatted).unwrap()).unwrap();
    assert!(check::warnings(&checked).is_empty());
}

#[test]
fn generated_when_else_membership_guard_is_already_canonical() {
    let path = "tests/fixtures/formatter/when-else-membership.tal";
    let source = fs::read_to_string(path).unwrap();
    let checked = check::check(parser::parse(path, &source).unwrap()).unwrap();
    assert!(check::warnings(&checked).is_empty());

    let formatted = format_checked(path, &source).unwrap();
    assert!(formatted.contains("when s in {0, 1}"));
    assert!(!formatted.contains("when s notin"));
    assert_eq!(format_checked(path, &formatted).unwrap(), formatted);

    let authored =
        "const xs = {1}\nconst own = !(2 in xs)\nstate s: Int\ninit { s = 0 }\nstep { next {} }\n";
    let checked = check::check(parser::parse("authored-notin.tal", authored).unwrap()).unwrap();
    let warnings = check::warnings(&checked);
    assert_eq!(warnings.len(), 1);
    assert_eq!(warnings[0].message, "write 2 notin xs");
}

#[test]
fn when_membership_guards_format_without_rewriting_the_generated_else_guard() {
    for (name, condition) in [
        ("simple", "B0 in values"),
        ("conditional", "(if ready { B0 } else { A0 }) in values"),
        ("nested", "(B0 in values) in flags"),
        ("comparison", "([False] == [False]) in flags"),
    ] {
        let source = format!(
            "type Kind {{\n  A0\n  B0\n}}\nconst ready = True\nconst values = {{A0, B0}}\nconst flags = {{False}}\nstate value: Kind\ninit {{ value = A0 }}\naction advance {{ when ({condition}) {{ next {{}} }} else {{ next {{}} }} }}\nstep {{ advance }}\n"
        );
        let formatted = format_checked(&format!("when-{name}.tal"), &source).unwrap();
        assert!(formatted.contains("when"), "{formatted}");
        assert!(formatted.contains(" in "), "{formatted}");
        assert!(!formatted.contains(" notin "), "{formatted}");
        assert_eq!(
            format_checked(&format!("when-{name}.tal"), &formatted).unwrap(),
            formatted
        );
    }
}

#[test]
fn instance_meaning_guard_compares_formatted_text_to_the_original() {
    let source = "use abstract\nconst values = {1}\nstate value: Int\ninit { value = 1 }\ninst target = abstract() maps {\n  value = !(value in values)\n}\nstep { next {} }\n";
    let formatted = format_checked("instance-original-meaning.tal", source).unwrap();
    assert!(
        formatted.contains("value = value notin values"),
        "{formatted}"
    );
    assert_eq!(
        format_checked("instance-original-meaning.tal", &formatted).unwrap(),
        formatted
    );
}

#[test]
fn ambiguous_coalesce_mix_is_an_error_and_fmt_never_rewrites_it() {
    let source = "state o: Int?\nstate d: Int\nstate root: Int\ninit { o = None\nd = 0\nroot = 0 }\nstep { next {} }\ninvariant bad { o ?? d == root }\nspec main {}\n";
    let error = check::check(parser::parse("ambiguous-coalesce.tal", source).unwrap())
        .map(|_| ())
        .unwrap_err();
    assert_eq!(
        error.message,
        "o ?? d == root is ambiguous; write (o ?? d) == root or o ?? (d == root)"
    );
    let format_error = format_checked("ambiguous-coalesce.tal", source).unwrap_err();
    assert!(format_error.to_string().contains(&error.message));
}

fn talia_files(path: &Path, output: &mut Vec<PathBuf>) {
    let mut children = fs::read_dir(path)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect::<Vec<_>>();
    children.sort();
    for child in children {
        let name = child
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("");
        if child.is_dir() {
            let generated_corpus =
                child
                    .strip_prefix(env!("CARGO_MANIFEST_DIR"))
                    .is_ok_and(|path| {
                        path == Path::new("tests/generated/corpus")
                            || path == Path::new("perf/results")
                    });
            if !matches!(
                name,
                ".git" | ".tools" | "target" | "artifacts" | "dist" | "private"
            ) && !generated_corpus
            {
                talia_files(&child, output);
            }
        } else if child.extension().and_then(|extension| extension.to_str()) == Some("tal") {
            output.push(child);
        }
    }
}

const INTENTIONALLY_INVALID_FILES: &[&str] = &[
    "tests/fixtures/eval/unbound.tal",
    "tests/generated/reference/r5_checker_1113/ifw.tal",
];

const INTENTIONALLY_NON_CANONICAL_FILES: &[&str] = &[
    "tests/fixtures/contracts/let_fixed_primes.tal",
    "tests/fixtures/contracts/notin.tal",
    "tests/fixtures/contracts/prime_values.tal",
    "tests/fixtures/correctness/c28-parenthesized.tal",
    "tests/fixtures/correctness/c28_paren_abstract.tal",
    "tests/self/parallel_search/search.tal",
    "tests/self/worker_pool/pool.tal",
];

fn excluded_from_corpus(root: &Path, path: &Path) -> bool {
    let relative = path.strip_prefix(root).unwrap();
    relative.starts_with("tests/compiler/fixtures/invalid")
        || relative.starts_with("tests/compiler/fixtures/grammar")
        || INTENTIONALLY_INVALID_FILES
            .iter()
            .any(|candidate| relative == Path::new(candidate))
}

fn temporary_directory() -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "talia-format-test-{}-{}",
        std::process::id(),
        TEMPORARY_SERIAL.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&path).unwrap();
    path
}

#[test]
fn every_repository_talia_file_is_canonical() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiler_cases: serde_json::Value =
        serde_json::from_str(include_str!("../compiler/cases.json")).unwrap();
    let compiler_outcomes = compiler_cases
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|case| {
            case["sources"]
                .as_array()
                .unwrap()
                .iter()
                .map(|source| (source.as_str().unwrap(), case["outcome"].as_str().unwrap()))
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    let mut paths = Vec::new();
    talia_files(root, &mut paths);
    let excluded = paths
        .iter()
        .filter(|path| excluded_from_corpus(root, path))
        .cloned()
        .collect::<Vec<_>>();
    paths.retain(|path| !excluded_from_corpus(root, path));
    assert!(
        paths.len() >= 100,
        "unexpectedly small .tal corpus: {}",
        paths.len()
    );

    for path in &paths {
        let source = fs::read_to_string(path).unwrap();
        let label = path.display().to_string();
        let rust = format_checked(&label, &source).unwrap();
        assert_eq!(
            format_checked(&label, &rust).unwrap(),
            rust,
            "not idempotent for {}",
            path.display()
        );
        let relative = path.strip_prefix(root).unwrap().to_str().unwrap();
        if INTENTIONALLY_NON_CANONICAL_FILES.contains(&relative) {
            assert_ne!(
                rust, source,
                "warning fixture lost its warnings: {relative}"
            );
        } else {
            assert_eq!(rust, source, "not canonical for {}", path.display());
        }
    }

    for path in excluded {
        let source = fs::read_to_string(&path).unwrap();
        let label = path.display().to_string();
        let result = parser::parse(&label, &source)
            .and_then(check::check)
            .and_then(|checked| backend::compile(&checked, "FormatExcluded").map(|_| ()));
        let relative = path.strip_prefix(root).unwrap().to_str().unwrap();
        if INTENTIONALLY_INVALID_FILES.contains(&relative) {
            assert!(
                result.is_err(),
                "reviewed exclusion unexpectedly checks: {}",
                path.display()
            );
            continue;
        }
        if let Some(outcome) = compiler_outcomes.get(relative) {
            assert_eq!(
                result.is_ok(),
                *outcome == "accept",
                "excluded fixture disagrees with its compiler corpus outcome: {relative}"
            );
        } else {
            assert!(
                result.is_err(),
                "uncatalogued excluded fixture unexpectedly compiles: {relative}"
            );
        }
    }
}

fn project(files: &[(&str, &str)], entry: &str) -> modules::Project {
    let provider = modules::FileMapProvider::new(
        files
            .iter()
            .map(|(name, source)| ((*name).to_string(), (*source).to_string()))
            .collect(),
    )
    .unwrap();
    modules::load(&provider, entry).unwrap()
}

fn inserted_offsets(before: &str, after: &str) -> Vec<usize> {
    let (mut left, mut right) = (0, 0);
    let mut offsets = Vec::new();
    while right < after.len() {
        if left < before.len() && before.as_bytes()[left] == after.as_bytes()[right] {
            left += 1;
            right += 1;
        } else {
            assert!(matches!(after.as_bytes()[right], b'(' | b')'));
            offsets.push(left);
            right += 1;
        }
    }
    assert_eq!(left, before.len());
    offsets
}

fn instance_expression_meaning(source: &str) -> Vec<String> {
    let module = parser::parse_module("meaning.tal", source).unwrap();
    module
        .instances
        .iter()
        .flat_map(|instance| {
            instance
                .index
                .iter()
                .map(|(_, value)| value)
                .chain(instance.arguments.iter().map(|(_, value)| value))
                .chain(instance.mappings.iter().map(|(_, value)| value))
        })
        .map(check::expression_key)
        .collect()
}

#[test]
fn instance_arguments_and_mappings_share_checker_and_formatter_precedence() {
    let abstract_source = "param flag: Bool\nstate value: Bool\ninit { value = flag }\nstep { next {} }\nspec behavior {}\n";
    let source = "use abstract\nconst a = True\nconst b = True\nconst c = False\nstate value: Bool\ninit { value = False }\ninst target = abstract(flag = a && b || c) maps {\n  value = a || b && c\n}\nstep { next {} }\nspec main { refines target }\n";
    let loaded = project(
        &[("concrete.tal", source), ("abstract.tal", abstract_source)],
        "concrete.tal",
    );
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let warnings = check::warnings(&checked)
        .into_iter()
        .filter(|warning| warning.kind == check::CheckWarningKind::NonCanonicalPrecedence)
        .collect::<Vec<_>>();
    assert_eq!(warnings.len(), 2);
    assert_eq!(
        warnings
            .iter()
            .map(|warning| &source[warning.span.start..warning.span.end])
            .collect::<Vec<_>>(),
        ["a && b || c", "a || b && c"]
    );

    let formatted = format_checked("concrete.tal", source).unwrap();
    assert!(formatted.contains("flag = (a && b) || c"), "{formatted}");
    assert!(formatted.contains("value = a || (b && c)"), "{formatted}");
    assert_eq!(
        format_checked("concrete.tal", &formatted).unwrap(),
        formatted
    );
    let insertions = inserted_offsets(source, &formatted);
    assert_eq!(insertions.len(), 4);
    assert!(insertions.iter().all(|offset| {
        warnings
            .iter()
            .any(|warning| warning.span.start <= *offset && *offset <= warning.span.end)
    }));

    let before = instance_expression_meaning(source);
    let loaded = project(
        &[
            ("concrete.tal", &formatted),
            ("abstract.tal", abstract_source),
        ],
        "concrete.tal",
    );
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    assert!(
        check::warnings(&checked)
            .into_iter()
            .all(|warning| warning.kind != check::CheckWarningKind::NonCanonicalPrecedence)
    );
    assert_eq!(before, instance_expression_meaning(&formatted));
}

#[test]
fn indexed_instance_domains_are_formatted_with_other_instance_expressions() {
    let source = "use abstract\nconst aa = {True}\nconst bb = {False}\nconst cc = Some(aa)\nstate value: Bool\ninit { value = False }\ninst targets[i in cc ?? aa union bb] = abstract(flag = True)\nstep { next {} }\nspec main {}\n";
    let formatted = format_checked("concrete.tal", source).unwrap();
    assert!(
        formatted.contains("targets[i in cc ?? (aa union bb)]"),
        "{formatted}"
    );
    assert_eq!(
        format_checked("concrete.tal", &formatted).unwrap(),
        formatted
    );
    assert_eq!(
        instance_expression_meaning(source),
        instance_expression_meaning(&formatted)
    );
}

#[test]
fn every_warning_rewrite_reaches_instance_syntax() {
    let source = "use abstract\nconst a = True\nconst b = True\nconst c = False\nstate cells[0..1]: Bool\ninit { cells |-> False }\ninst target = abstract(flag = a && b || c, fallback = None ?? 1 + 2) maps {\n  membership = !(cells[0] in {True})\n  next_value = cells[0]'\n}\nstep { next {} }\nspec main {}\n";
    let formatted = format_checked("instance-rewrites.tal", source).unwrap();
    for expected in [
        "flag = (a && b) || c",
        "fallback = None ?? (1 + 2)",
        "membership = cells[0] notin set.of(True)",
        "next_value = cells'[0]",
    ] {
        assert!(
            formatted.contains(expected),
            "missing {expected}:\n{formatted}"
        );
    }
    assert_eq!(
        format_checked("instance-rewrites.tal", &formatted).unwrap(),
        formatted
    );
}

fn meaning(source: &str) -> Option<String> {
    let mut declarations = parser::parse("meaning", source).ok()?;
    check::canonicalize_warning_syntax(&mut declarations).ok()?;
    let debug = format!("{declarations:?}");
    let mut parts = debug.split("Span { file: \"meaning\"");
    let mut output = parts.next().unwrap().to_string();
    for part in parts {
        output.push_str(&part[part.find(" }").unwrap() + 2..]);
    }
    Some(output)
}

#[test]
fn plain_format_rejects_old_quantifier_syntax() {
    let error = format_checked(
        "legacy-quantifier.tal",
        "const value = all(item in items | item > 0)\n",
    )
    .unwrap_err()
    .to_string();
    assert!(!error.is_empty());
}

#[test]
fn recursive_clauses_are_indented_and_round_trip() {
    let source = "fn close(current: Set(Int), universe: Set(Int)) -> Set(Int)\nrequires current subseteq universe\ndecreases set.size(universe - current)\n{ current }\n";
    let expected = "fn close(current: Set(Int), universe: Set(Int)) -> Set(Int)\n  requires current subseteq universe\n  decreases set.size(universe - current)\n{ current }\n";
    let formatted = format_checked("recursion.tal", source).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(
        format_checked("recursion.tal", &formatted).unwrap(),
        expected
    );
}

#[test]
fn pick_aligns_like_any_other_value_and_round_trips() {
    let source = "const nodes = {1, 2, 3}\nconst leader = pick {node in nodes | node > 1}\nconst any_node = pick nodes\n";
    let expected = include_str!("../fixtures/formatter/pick.tal");
    let formatted = format_checked("pick.tal", source).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(format_checked("pick.tal", &formatted).unwrap(), expected);
}

#[test]
fn derived_declarations_align_and_round_trip() {
    let source = "derived short=count+1\nderived longer_name=count*2\n";
    let expected = "derived short       = count+1\nderived longer_name = count*2\n";
    let formatted = format_source(source).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(format_source(&formatted).unwrap(), expected);
}

fn assert_formatting_keeps_meaning(label: &str, source: &str) -> bool {
    let Some(before) = meaning(source) else {
        let error = format_checked(label, source).expect_err(label);
        assert!(error.to_string().starts_with(label), "{label}: {error}");
        return false;
    };
    let once = format_checked(label, source).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(
        meaning(&once).as_ref(),
        Some(&before),
        "meaning changed: {label}"
    );
    assert_eq!(
        format_checked(label, &once).unwrap(),
        once,
        "not idempotent: {label}"
    );
    true
}

#[test]
fn block_bodies_are_indented_by_structure_and_keep_meaning() {
    let before = include_str!("../fixtures/formatter/block-indentation.before");
    let expected = include_str!("../fixtures/formatter/block-indentation.after");
    let formatted = format_checked("block-indentation.before", before).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(meaning(&formatted), meaning(before));
    assert_eq!(
        format_checked("block-indentation.after", &formatted).unwrap(),
        formatted
    );
}

#[test]
fn formatting_preserves_parsed_meaning_of_every_repository_file_and_doc_block() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut paths = Vec::new();
    talia_files(root, &mut paths);
    let (mut parsed, mut rejected) = (0, 0);
    for path in &paths {
        let source = fs::read_to_string(path).unwrap();
        if assert_formatting_keeps_meaning(&path.display().to_string(), &source) {
            parsed += 1;
        } else {
            rejected += 1;
        }
    }
    let mut blocks = 0;
    for path in markdown_files() {
        for block in talia_blocks(&path) {
            if block.kind.starts_with("skip=") {
                continue;
            }
            let label = format!("{}:{}", block.source.display(), block.line);
            assert!(
                assert_formatting_keeps_meaning(&label, &block.code),
                "documentation block does not parse: {label}"
            );
            blocks += 1;
        }
    }
    assert!(parsed >= 100, "unexpectedly small parsed corpus: {parsed}");
    assert!(
        blocks >= 20,
        "unexpectedly few documentation blocks: {blocks}"
    );
    eprintln!(
        "formatted {parsed} files and {blocks} doc blocks; {rejected} files rejected unchanged"
    );
}

#[test]
fn paxos_formatting_and_meaning_fit_worker_stack() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/paxos-view.tal");
    let source = fs::read_to_string(&path).unwrap();
    for stack_size in [1024 * 1024, 2 * 1024 * 1024] {
        let path = path.clone();
        let source = source.clone();
        thread::Builder::new()
            .name(format!("paxos-format-{stack_size}"))
            .stack_size(stack_size)
            .spawn(move || {
                assert!(assert_formatting_keeps_meaning(
                    &path.display().to_string(),
                    &source
                ));
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

#[test]
fn unparseable_input_is_diagnosed_and_left_untouched() {
    let directory = temporary_directory();
    let valid = directory.join("valid.tal");
    let invalid = directory.join("invalid.tal");
    let broken = "init {\n  long_name=1\n  x =\n}\n";
    fs::write(&valid, "init {\n  long_name=1\n  x=2\n}\n").unwrap();
    fs::write(&invalid, broken).unwrap();
    let before = fs::read(&valid).unwrap();
    let binary = env!("CARGO_BIN_EXE_talia");
    for mode in ["--write", "--check"] {
        let output = Command::new(binary)
            .arg("fmt")
            .arg(mode)
            .arg(&valid)
            .arg(&invalid)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{mode}: {stderr}");
        assert!(
            stderr.contains(&format!("{}:4:1", invalid.display())),
            "{stderr}"
        );
        assert!(stderr.contains("expected"), "{stderr}");
        assert!(output.stdout.is_empty(), "{mode} reported progress");
        assert_eq!(fs::read(&valid).unwrap(), before);
        assert_eq!(fs::read_to_string(&invalid).unwrap(), broken);
    }

    let mut child = Command::new(binary)
        .arg("fmt")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(broken.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("<stdin>:4:1"));
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn native_cli_checks_previews_and_atomically_writes() {
    let directory = temporary_directory();
    let path = directory.join("sample.tal");
    fs::write(&path, "init {\n  long_name=1\n  x=2\n}\n").unwrap();

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o640)).unwrap();
    }

    let binary = env!("CARGO_BIN_EXE_talia");
    let check = Command::new(binary)
        .args(["fmt", "--check"])
        .arg(&path)
        .output()
        .unwrap();
    assert_eq!(check.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&check.stdout).contains("Needs formatting:"));

    let preview = Command::new(binary).arg("fmt").arg(&path).output().unwrap();
    assert!(preview.status.success());
    assert_eq!(
        preview.stdout,
        b"init {\n  long_name = 1\n  x         = 2\n}\n"
    );

    let invalid = directory.join("invalid.tal");
    fs::write(&invalid, "next {").unwrap();
    let before = fs::read(&path).unwrap();
    let rejected = Command::new(binary)
        .args(["fmt", "--write"])
        .arg(&path)
        .arg(&invalid)
        .output()
        .unwrap();
    assert_eq!(rejected.status.code(), Some(2));
    assert_eq!(fs::read(&path).unwrap(), before);
    fs::remove_file(invalid).unwrap();

    let write = Command::new(binary)
        .args(["fmt", "--write"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(write.status.success());
    assert_eq!(fs::read(&path).unwrap(), preview.stdout);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fs::metadata(&path).unwrap().permissions().mode() & 0o777,
            0o640
        );
    }

    let check = Command::new(binary)
        .args(["fmt", "--check"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(check.status.success());
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(unix)]
#[test]
fn native_cli_refuses_to_write_through_a_symlink() {
    use std::os::unix::fs::symlink;

    let directory = temporary_directory();
    let target = directory.join("target.tal");
    let link = directory.join("link.tal");
    fs::write(&target, "init {\n  x=0\n}\n").unwrap();
    symlink(&target, &link).unwrap();
    let before = fs::read(&target).unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["fmt", "--write"])
        .arg(&link)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("refusing to replace symlink"));
    assert_eq!(fs::read(&target).unwrap(), before);
    fs::remove_dir_all(directory).unwrap();
}
