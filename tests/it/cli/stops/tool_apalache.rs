use super::*;

use std::{collections::BTreeMap, sync::Mutex};

static TOOLS: Mutex<()> = Mutex::new(());

const APALACHE_WRAPPER: &str = r#"#!/bin/sh
if [ -n "$FAKE_APALACHE_ON" ] && grep -qs "$FAKE_APALACHE_ON" ./*.cfg; then
  case "$FAKE_APALACHE" in
    sleep) exec sleep 600 ;;
    oom) echo 'java.lang.OutOfMemoryError: Java heap space'; exit 1 ;;
    exit99) echo 'The outcome is: NoError'; exit 99 ;;
  esac
fi
exec "$REAL_APALACHE" "$@"
"#;

const Z3_WRAPPER: &str = r#"#!/bin/sh
[ -n "$FAKE_Z3_ON" ] || exec "$REAL_Z3" "$@"
exec 3>&1
stopped=
while IFS= read -r line; do
  if [ -z "$stopped" ]; then
    case "$line" in
      *"$FAKE_Z3_ON"*) stopped=1 ;;
      "(exit)") printf '%s\n' "$line"; exit 0 ;;
      *) printf '%s\n' "$line"; continue ;;
    esac
  fi
  case "$line" in
    "(check-sat)") echo unknown >&3 ;;
    "(get-info :reason-unknown)")
      case "$FAKE_Z3" in
        timeout) echo '(:reason-unknown "timeout")' >&3 ;;
        *) echo '(:reason-unknown "incomplete quantifiers")' >&3 ;;
      esac ;;
    "(exit)") exit 0 ;;
  esac
done | "$REAL_Z3" "$@"
"#;

fn table_model(bad: Option<&str>, live: Option<&str>) -> String {
    let expect = |property: &str, expect: Option<&str>| {
        expect.map_or(String::new(), |expect| {
            format!("  expect {expect} for {property}\n")
        })
    };
    format!(
        "state x: Int\ninit {{ x = 0 }}\naction go {{\n  require x < 4\n  next {{ x' = x + 1 }}\n}}\naction stay {{\n  require x == 4\n  next {{}}\n}}\nstep {{\n  choose {{\n    go\n    stay\n  }}\n}}\ninvariant good {{ x <= 4 }}\ninvariant zzbad {{ x + 700001 < 700003 }}\ntemporal zzlive {{ eventually {{ x == 900913 }} }}\nspec main {{\n  check good, zzlive\n{}}}\nspec bad {{\n  check zzbad\n{}}}\n",
        expect("zzlive", live),
        expect("zzbad", bad),
    )
}

fn deadlock_model(limit: u32, stuck: &str) -> String {
    format!(
        "state x: Int\ninit {{ x = 0 }}\naction one {{\n  require x == 0\n  next {{ x' = 1 }}\n}}\naction skip {{\n  require x != 1 && x < 5\n  next {{ x' = x + 2 }}\n}}\nstep {{\n  choose {{\n    one\n    skip\n  }}\n}}\ninvariant small {{ x < {limit} }}\nspec stuck {{\n{stuck}}}\nspec free {{\n  allow Deadlock\n}}\n"
    )
}

type Stop = Option<(&'static str, &'static str)>;

struct Run {
    exit: Option<i32>,
    actual: BTreeMap<(String, String), String>,
    definite: Value,
    inconclusive: Value,
    text: String,
}

fn fallback_z3() -> Option<PathBuf> {
    std::env::var_os("TALIA_TEST_Z3_FALLBACK")
        .map(PathBuf::from)
        .or_else(|| talia::symbolic::solver::configured_program().ok().flatten())
}

fn parity_symbolic(
    directory: &Path,
    source: &str,
    apalache: Stop,
    z3: Stop,
    extra: &[&str],
) -> Run {
    let real_apalache = talia::trace::discover_apalache().unwrap();
    let apalache_wrapper = directory.join("apalache-wrap");
    write_executable(&apalache_wrapper, APALACHE_WRAPPER);
    let path = model(directory, "model.tal", source);
    let (apalache_on, apalache_mode) = apalache.unwrap_or_default();
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    if let Some((z3_on, z3_mode)) = z3 {
        let z3_wrapper = directory.join("z3-wrap");
        write_executable(&z3_wrapper, Z3_WRAPPER);
        command
            .env("TALIA_Z3", &z3_wrapper)
            .env("REAL_Z3", fallback_z3().unwrap())
            .env("FAKE_Z3_ON", z3_on)
            .env("FAKE_Z3", z3_mode);
    }
    let output = command
        .env("TMPDIR", directory)
        .env("XDG_CACHE_HOME", directory)
        .env("TALIA_APALACHE", &apalache_wrapper)
        .env("REAL_APALACHE", &real_apalache)
        .env("FAKE_APALACHE_ON", apalache_on)
        .env("FAKE_APALACHE", apalache_mode)
        .args(["check", "--engine", "parity-symbolic", "--json"])
        .args(["--memory-limit", "4096", "--length", "6"])
        .args(extra)
        .arg(&path)
        .output()
        .unwrap();
    let text = text(&output);
    let report: Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|error| panic!("{error}: {text}"));
    let actual = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["reason"] != "not selected")
        .map(|job| {
            (
                (
                    job["engine"].as_str().unwrap().to_string(),
                    format!(
                        "{}/{}",
                        job["spec"].as_str().unwrap(),
                        job["property"].as_str().unwrap()
                    ),
                ),
                job["actual"].as_str().unwrap().to_string(),
            )
        })
        .collect();
    Run {
        exit: output.status.code(),
        actual,
        definite: report["comparison"]["definite_count"].clone(),
        inconclusive: report["comparison"]["inconclusive_count"].clone(),
        text,
    }
}

struct Expect {
    exit: i32,
    definite: u64,
    inconclusive: u64,
    actual: &'static [(&'static str, &'static str, &'static str)],
}

fn check_row(
    name: &str,
    run: &Run,
    expect: &Expect,
    also: &[(&str, &str, &str)],
    failures: &mut Vec<String>,
) {
    let mut wrong = Vec::new();
    if run.exit != Some(expect.exit) {
        wrong.push(format!("exit {:?}, expected {}", run.exit, expect.exit));
    }
    if run.definite != expect.definite {
        wrong.push(format!(
            "definite_count {}, expected {}",
            run.definite, expect.definite
        ));
    }
    if run.inconclusive != expect.inconclusive {
        wrong.push(format!(
            "inconclusive_count {}, expected {}",
            run.inconclusive, expect.inconclusive
        ));
    }
    for (engine, property, actual) in expect.actual.iter().chain(also) {
        let got = run.actual.get(&(engine.to_string(), property.to_string()));
        if got.map(String::as_str) != Some(*actual) {
            wrong.push(format!("{engine}:{property} is {got:?}, expected {actual}"));
        }
    }
    eprintln!(
        "{name}: exit {:?}, definite {}, inconclusive {}, {:?}",
        run.exit, run.definite, run.inconclusive, run.actual
    );
    if !wrong.is_empty() {
        failures.push(format!("{name}: {}\n{}", wrong.join("; "), run.text));
    }
}

fn tools_found(test: &str) -> bool {
    !support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test)
        && !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
}

const CE: &str = "Counterexample";
const BH: &str = "BoundedHolds";
const TO: &str = "Timeout";
const TE: &str = "ToolError";
const NC: &str = "NotChecked";

type Row = (
    &'static [(&'static str, &'static str, &'static str)],
    Expect,
);

#[test]
fn parity_symbolic_repros_fail() {
    if !tools_found("parity_symbolic_repros_fail") {
        return;
    }
    let _guard = TOOLS.lock().unwrap_or_else(|error| error.into_inner());
    let temporary = TempDir::new("ps-repros");
    let mut failures = Vec::new();
    let hidden = parity_symbolic(
        &temporary.0,
        include_str!("../../../self/stops/repros/ps_hidden.tal"),
        Some(("zzbadzz", "sleep")),
        None,
        &["--timeout", "30"],
    );
    let expect = Expect {
        exit: 1,
        definite: 2,
        inconclusive: 2,
        actual: &[
            ("symbolic", "a/zzbadzz", CE),
            ("apalache", "a/zzbadzz", TO),
            ("apalache", "a/<structural>", TO),
            ("symbolic", "b/good", BH),
            ("apalache", "b/good", BH),
        ],
    };
    check_row("ps_hidden", &hidden, &expect, &[], &mut failures);
    let temporal = parity_symbolic(
        &temporary.0,
        include_str!("../../../self/stops/repros/ps_temporal.tal"),
        None,
        None,
        &["--timeout", "60"],
    );
    let expect = Expect {
        exit: 1,
        definite: 2,
        inconclusive: 0,
        actual: &[
            ("symbolic", "main/reaches_nine", CE),
            ("apalache", "main/reaches_nine", NC),
            ("symbolic", "main/good", BH),
            ("apalache", "main/good", BH),
        ],
    };
    check_row("ps_temporal", &temporal, &expect, &[], &mut failures);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn parity_symbolic_apalache_deadlock() {
    if !tools_found("parity_symbolic_apalache_deadlock") {
        return;
    }
    let _guard = TOOLS.lock().unwrap_or_else(|error| error.into_inner());
    let temporary = TempDir::new("ps-deadlock");
    let mut failures = Vec::new();
    let free: &[(&str, &str, &str)] = &[
        ("symbolic", "free/small", BH),
        ("apalache", "free/small", BH),
        ("symbolic", "free/<structural>", BH),
        ("apalache", "free/<structural>", BH),
    ];
    let rows: [(&str, u32, &str, Row); 3] = [
        (
            "md_expected",
            100,
            "  expect Deadlock for small\n",
            (
                &[
                    ("symbolic", "stuck/small", BH),
                    ("apalache", "stuck/small", "Deadlock"),
                    ("apalache", "stuck/<structural>", "Deadlock"),
                ],
                Expect {
                    exit: 1,
                    definite: 2,
                    inconclusive: 0,
                    actual: &[],
                },
            ),
        ),
        (
            "md_unexpected",
            100,
            "",
            (
                &[
                    ("symbolic", "stuck/small", BH),
                    ("apalache", "stuck/small", "Deadlock"),
                ],
                Expect {
                    exit: 1,
                    definite: 2,
                    inconclusive: 0,
                    actual: &[],
                },
            ),
        ),
        (
            "first_event",
            5,
            "  expect Deadlock for small\n",
            (
                &[
                    ("symbolic", "stuck/small", CE),
                    ("apalache", "stuck/small", CE),
                    ("apalache", "stuck/<structural>", "Deadlock"),
                    ("symbolic", "free/small", CE),
                    ("apalache", "free/small", CE),
                ],
                Expect {
                    exit: 1,
                    definite: 3,
                    inconclusive: 0,
                    actual: &[],
                },
            ),
        ),
    ];
    for (name, limit, stuck, (actual, expect)) in &rows {
        let run = parity_symbolic(
            &temporary.0,
            &deadlock_model(*limit, stuck),
            None,
            None,
            &["--timeout", "60"],
        );
        let free = if *limit == 5 { &free[2..] } else { free };
        let also = [&actual[..], free].concat();
        check_row(name, &run, expect, &also, &mut failures);
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn z3_fails_expect_deadlock_alone_and_beside_apalache() {
    if !tools_found("z3_fails_expect_deadlock_alone_and_beside_apalache") {
        return;
    }
    let _guard = TOOLS.lock().unwrap_or_else(|error| error.into_inner());
    let temporary = TempDir::new("z3-deadlock");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/contracts/deadlock.tal");
    let check = |engine: &str, json: bool| {
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .env("TMPDIR", &temporary.0)
            .env("XDG_CACHE_HOME", &temporary.0)
            .args([
                "check",
                "--engine",
                engine,
                "--length",
                "6",
                "--timeout",
                "60",
            ])
            .args(["--memory-limit", "4096"])
            .args(json.then_some("--json"))
            .arg(&fixture)
            .output()
            .unwrap()
    };
    let line = "valid_phase: expected Deadlock; Z3 does not check deadlocks";
    for engine in ["symbolic", "parity-symbolic"] {
        let human = check(engine, false);
        assert_eq!(human.status.code(), Some(1), "{engine}: {}", text(&human));
        assert!(text(&human).contains(line), "{engine}: {}", text(&human));
        let output = check(engine, true);
        assert_eq!(output.status.code(), Some(1), "{engine}: {}", text(&output));
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        let job = |side: &str| {
            report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|job| job["engine"] == side && job["property"] == "valid_phase")
                .unwrap_or_else(|| panic!("{engine}: no {side} job: {}", text(&output)))
                .clone()
        };
        let z3 = job("symbolic");
        assert_eq!(z3["actual"], "BoundedHolds", "{engine}: {z3}");
        assert_eq!(z3["matched"], false, "{engine}: {z3}");
        if engine == "parity-symbolic" {
            let apalache = job("apalache");
            assert_eq!(apalache["actual"], "Deadlock", "{apalache}");
            assert_eq!(apalache["matched"], true, "{apalache}");
        }
    }
}

#[test]
fn parity_symbolic_apalache_step_error() {
    if !tools_found("parity_symbolic_apalache_step_error") {
        return;
    }
    let _guard = TOOLS.lock().unwrap_or_else(|error| error.into_inner());
    let temporary = TempDir::new("ps-step-error");
    let mut failures = Vec::new();
    let run = parity_symbolic(
        &temporary.0,
        "state value: Bool\ninit { value = False }\nstep { choose id in set.of() { next { value' = id } } }\ninvariant same { value == False }\nspec main {\n  expect Deadlock for same\n}\n",
        None,
        None,
        &["--timeout", "60"],
    );
    let expect = Expect {
        exit: 1,
        definite: 2,
        inconclusive: 0,
        actual: &[
            ("symbolic", "main/same", TE),
            ("apalache", "main/same", TE),
            ("symbolic", "main/<structural>", TE),
            ("apalache", "main/<structural>", TE),
        ],
    };
    check_row("step_error", &run, &expect, &[], &mut failures);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

mod table;
