use crate::support;

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::{
        Mutex,
        atomic::{AtomicU64, Ordering},
    },
    time::{Duration, SystemTime, UNIX_EPOCH},
};
use talia::{backend, check, explore, modules, parser, symbolic, trace};

static TEMP_ID: AtomicU64 = AtomicU64::new(0);
static APALACHE_LOCK: Mutex<()> = Mutex::new(());

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "talia-apalache-test-{}-{nanos}-{id}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_files(paths: &[&str]) -> (check::Checked, backend::Compilation) {
    let mut declarations = Vec::new();
    for path in paths {
        let source = fs::read_to_string(path).unwrap();
        declarations.extend(parser::parse(path, &source).unwrap());
    }
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn compile_files_apalache(paths: &[&str]) -> (check::Checked, backend::Compilation) {
    let mut declarations = Vec::new();
    for path in paths {
        let source = fs::read_to_string(path).unwrap();
        declarations.extend(parser::parse(path, &source).unwrap());
    }
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    (checked, compilation)
}

fn compile_texts(sources: &[(&str, &str)]) -> (check::Checked, backend::Compilation) {
    let declarations = sources
        .iter()
        .flat_map(|(path, source)| parser::parse(path, source).unwrap())
        .collect();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn compile_texts_apalache(sources: &[(&str, &str)]) -> (check::Checked, backend::Compilation) {
    let declarations = sources
        .iter()
        .flat_map(|(path, source)| parser::parse(path, source).unwrap())
        .collect();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    (checked, compilation)
}

fn compile_module_fixture_apalache(path: &str) -> (check::Checked, backend::Compilation) {
    let source = fs::read_to_string(path).unwrap();
    let provider =
        modules::FileMapProvider::new(BTreeMap::from([(path.to_string(), source)])).unwrap();
    let loaded = modules::load(&provider, path).unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    (checked, compilation)
}

fn apalache() -> Option<PathBuf> {
    trace::discover_apalache().ok()
}

fn lock_apalache() -> std::sync::MutexGuard<'static, ()> {
    APALACHE_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn apalache_path_env() -> Option<std::ffi::OsString> {
    let java_dir = std::env::var_os("TALIA_JAVA")
        .filter(|value| !value.is_empty())
        .and_then(|value| PathBuf::from(value).parent().map(Path::to_path_buf))
        .filter(|dir| !dir.as_os_str().is_empty())
        .or_else(|| {
            std::env::var_os("JAVA_HOME")
                .filter(|value| !value.is_empty())
                .map(|home| PathBuf::from(home).join("bin"))
        })?;
    let mut dirs = vec![java_dir];
    if let Some(existing) = std::env::var_os("PATH") {
        dirs.extend(std::env::split_paths(&existing));
    }
    std::env::join_paths(dirs).ok()
}

fn typechecks(binary: &Path, name: &str, compilation: &backend::Compilation) {
    let temporary = TempDir::new();
    fs::write(temporary.0.join("Model.tla"), &compilation.artifacts.source).unwrap();
    let mut command = Command::new(binary);
    command
        .args(["typecheck", "Model.tla"])
        .current_dir(&temporary.0);
    if let Some(path) = apalache_path_env() {
        command.env("PATH", path);
    }
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{name} failed Snowcat:\n{}\n{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        compilation.artifacts.source
    );
}

fn uses_pick(model: &backend::core::Model) -> bool {
    model.expressions.iter().any(|expression| {
        matches!(
            expression.kind,
            backend::core::ExprKind::Builtin(backend::core::Builtin::SetPick, _)
        )
    })
}

#[test]
fn pick_is_rejected_at_the_pick() {
    let path = "tests/compiler/fixtures/valid/pick-long-form.tal";
    let source = fs::read_to_string(path).unwrap();
    let declarations = parser::parse(path, &source).unwrap();
    let checked = check::check(declarations).unwrap();
    let error = backend::compile_apalache(&checked, "Model", Some(1))
        .map(|_| ())
        .expect_err("Apalache must reject pick");
    assert_eq!(
        error.message,
        "pick is not supported on the Apalache engine yet"
    );
    assert_eq!((error.span.line, error.span.column), (1, 40));
    assert_eq!(&source[error.span.start..error.span.start + 4], "set.");
}

#[test]
fn recursive_fixture_is_unrolled_without_recursive_tla_operators() {
    let path = "tests/compiler/fixtures/valid/recursion-decreases.tal";
    let source = fs::read_to_string(path).unwrap();
    let declarations = parser::parse(path, &source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    assert!(compilation.artifacts.source.contains("def_bits__unroll_0"));
    assert!(!compilation.artifacts.source.contains("RECURSIVE def_bits"));
}

#[test]
fn an_unrolled_argument_that_reads_its_parameter_twice_is_named_once_per_level() {
    for (path, call, levels) in [
        (
            "tests/compiler/fixtures/valid/recursion-decreases.tal",
            "def_bits__unroll_",
            8,
        ),
        (
            "tests/fixtures/contracts/recursion_list_six.tal",
            "def_sum__unroll_",
            7,
        ),
    ] {
        let (_, compilation) = compile_files_apalache(&[path]);
        let source = &compilation.artifacts.source;
        let named = source
            .match_indices(call)
            .filter(|(at, _)| !source[..*at].ends_with('\n'))
            .filter(|(at, _)| {
                let rest = &source[at + call.len()..];
                rest.find('(')
                    .is_some_and(|open| rest[open + 1..].starts_with("local_generated_"))
            })
            .count();
        assert_eq!(named, levels, "{path}: {source}");
    }
    let fib = "fn fib(n: Int) -> Int {\n  if n <= 1 { n } else { fib(n - 1) + fib(n - 2) }\n}\n\
        state x: Int\ninit { x = 0 }\nstep { next { x' = x } }\ninvariant p { fib(7) >= 0 }\n\
        spec main {}\n";
    let (_, compilation) = compile_texts_apalache(&[("fib.tal", fib)]);
    let source = &compilation.artifacts.source;
    assert!(source.contains("def_fib__unroll_0("), "{source}");
    assert!(!source.contains("LET"), "{source}");
}

fn check_recursive_list_fixture(path: &str, length: usize) {
    let (checked, ordinary) = compile_files(&[path]);
    let native = explore::check(&ordinary.source, &checked, &ordinary.artifacts.jobs);
    let compilation = backend::compile_apalache(&checked, "Model", Some(length)).unwrap();
    let apalache = trace::check_apalache(
        &compilation.artifacts,
        &checked,
        length,
        Duration::from_secs(120),
    )
    .unwrap();
    assert_eq!(outcome(&native, "correct"), trace::Actual::Holds);
    assert_eq!(outcome(&native, "wrong"), trace::Actual::Counterexample);
    assert!(matches!(
        outcome(&apalache, "correct"),
        trace::Actual::BoundedHolds | trace::Actual::Holds
    ));
    assert_eq!(outcome(&apalache, "wrong"), trace::Actual::Counterexample);
}

fn check_contract(fixture: &str) -> trace::Report {
    let path = format!("tests/fixtures/contracts/{fixture}.tal");
    let (checked, compilation) = compile_files_apalache(&[&path]);
    trace::check_apalache(
        &compilation.artifacts,
        &checked,
        3,
        Duration::from_secs(120),
    )
    .unwrap()
}

fn outcome(report: &trace::Report, property: &str) -> trace::Actual {
    report
        .jobs
        .iter()
        .find(|job| job.property == property)
        .unwrap()
        .actual
        .clone()
}

#[test]
fn declared_ranges_emit_apalache_int_types_and_checks() {
    let (_, compilation) = compile_files_apalache(&["tests/fixtures/contracts/range_holds.tal"]);
    let source = &compilation.artifacts.source;
    for expected in [
        "CONSTANTS\n\\* @type: Int;\nv_limit",
        "VARIABLES\n\\* @type: Int;\nv_count,",
        "\\* @type: Int -> Int;\nv_level",
        "TaliaRange_v_limit == ((1 <= v_limit) /\\ (v_limit <= 5))",
        "(0 <= v_count)",
        "(v_count <= v_limit)",
    ] {
        assert!(source.contains(expected), "missing {expected}");
    }
    let checks = &compilation.artifacts.runtime_checks;
    for expected in [
        "count is outside its declared range",
        "level is outside its declared range",
    ] {
        assert!(
            checks.iter().any(|check| check.message.contains(expected)),
            "missing {expected}: {source}"
        );
    }
    assert!(source.contains("talia__runtime__invariant_"));
}

mod tool_apalache;
mod tool_apalache_inductive;
mod tool_apalache_inductive_specs;
mod tool_apalache_inductive_strings;
mod tool_apalache_inductive_types;
