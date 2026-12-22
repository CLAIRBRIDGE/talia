//! Breach paths and the direct-form oracle (fuzz-tool). The model generator never writes a value that fails at run
//! time, and the error forms (error_forms.rs) put a breach in a few places only. This generator writes one breach
//! of the error table (error_rows.rs: a value outside a declared range as an argument or a result, a failing
//! `requires`, a division by zero, a missing key, ...) in every place where a construct can stand: an invariant, a
//! guard, an action body, an initial state, a `derived` value, a `let`, a function result, a function argument, a
//! lambda, the argument of a function with `requires`, a view, a bare temporal property, under `always` and
//! under `eventually`.
//!
//! The oracle needs no second engine. The breach written directly in an invariant (the direct form) gives an
//! answer: a ToolError with the text of the row, or a hold for the legal value. The same breach reached through
//! any other path must give the same answer. A difference is a finding: the engine reads the breach in one place
//! and loses it in another (an inlined call that lost its argument check, a state predicate that is not read in the
//! first state).

use crate::generated::{
    error_rows::{ROWS, Row},
    error_table::{Answer, answer, run_engine},
    harness::*,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Path {
    Direct,
    Derived,
    DerivedAlways,
    DerivedGuard,
    Let,
    FnResult,
    FnArgument,
    Lambda,
    RequiresArgument,
    Guard,
    ActionBody,
    Init,
    TemporalBare,
    Always,
    Eventually,
    View,
}

/// Every path but the direct form, which is the oracle.
pub const PATHS: [Path; 15] = [
    Path::Derived,
    Path::DerivedAlways,
    Path::DerivedGuard,
    Path::Let,
    Path::FnResult,
    Path::FnArgument,
    Path::Lambda,
    Path::RequiresArgument,
    Path::Guard,
    Path::ActionBody,
    Path::Init,
    Path::TemporalBare,
    Path::Always,
    Path::Eventually,
    Path::View,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reading {
    /// The failing value is written as a number.
    Literal,
    /// The failing value reads the state and is the same number (`(x - x + 5)`).
    State,
    /// The failing value appears only in a later state: `x` counts 0..3 and the value is the breach from `x = 2`
    /// on (a state predicate that is read in the first state only would miss it).
    Later,
}

#[derive(Clone, Debug)]
pub struct Breach {
    pub seed: u64,
    pub row: &'static Row,
    pub path: Path,
    pub reading: Reading,
    pub reached: bool,
}

fn rows() -> Vec<&'static Row> {
    ROWS.iter().filter(|row| !row.domain).collect()
}

/// The seeds of the whole product: row, path, reading, reached or legal.
pub fn total_seeds() -> u64 {
    (rows().len() * PATHS.len() * 6) as u64
}

pub fn breach(seed: u64) -> Breach {
    let rows = rows();
    let s = seed as usize;
    let row = rows[s % rows.len()];
    let path = PATHS[(s / rows.len()) % PATHS.len()];
    let rest = s / (rows.len() * PATHS.len());
    Breach {
        seed,
        row,
        path,
        reading: match rest % 3 {
            0 => Reading::Literal,
            1 => Reading::State,
            _ => Reading::Later,
        },
        reached: (rest / 3).is_multiple_of(2),
    }
}

fn expression(b: &Breach, state: &str, reading: Reading) -> String {
    let n = if b.reached { b.row.bad } else { b.row.good };
    let number = |n: i64| {
        if n < 0 {
            format!("(0 - {})", -(n as i128))
        } else {
            n.to_string()
        }
    };
    let value = match reading {
        Reading::Later => format!(
            "(if {state} >= 2 {{ {} }} else {{ {} }})",
            number(if b.reached { b.row.bad } else { b.row.good }),
            number(b.row.good)
        ),
        Reading::Literal => number(n),
        Reading::State if n < 0 => format!("({state} - {state} - {})", -(n as i128)),
        Reading::State => format!("({state} - {state} + {n})"),
    };
    b.row.template.replace('V', &value)
}

/// The model of a breach at `path`.
pub fn render(b: &Breach, path: Path) -> String {
    let reading = if !b.row.state || path == Path::Init {
        Reading::Literal
    } else {
        b.reading
    };
    let later = reading == Reading::Later;
    let e = expression(b, "x", reading);
    let ew = expression(b, "w", reading);
    let mut decls = String::new();
    let mut init = "0".to_string();
    let mut require = String::new();
    let mut next = if later { "x + 1" } else { "1 - x" }.to_string();
    let bound = if later { "require x < 3\n  " } else { "" };
    let props;
    let mut spec = if later {
        "spec main { allow Deadlock }".to_string()
    } else {
        "spec main {}".to_string()
    };
    match path {
        Path::Direct => props = format!("invariant p {{ {e} >= 1 }}\n"),
        Path::Derived => {
            decls = format!("derived d = {e}\n");
            props = "invariant p { d >= 1 }\n".into();
        }
        Path::DerivedAlways => {
            decls = format!("derived d = {e}\n");
            props = "temporal p { always { d >= 1 } }\n".into();
        }
        Path::DerivedGuard => {
            decls = format!("derived d = {e}\n");
            require = format!("{bound}require d >= 1\n  ");
            props = "invariant p { x >= 0 }\n".into();
        }
        Path::Let => props = format!("invariant p {{\n  let v = {e}\n  v >= 1\n}}\n"),
        Path::FnResult => {
            decls = format!("fn g(w: Int) -> Int {{ {ew} }}\n");
            props = "invariant p { g(x) >= 1 }\n".into();
        }
        Path::FnArgument => {
            decls = "fn h(w: Int) -> Bool { w >= 1 }\n".into();
            props = format!("invariant p {{ h({e}) }}\n");
        }
        Path::Lambda => {
            decls = "fn apply(f: fn(Int) -> Int, a: Int) -> Int { f(a) }\n".into();
            props = format!("invariant p {{ apply(fn(w) {{ {ew} }}, x) >= 1 }}\n");
        }
        Path::RequiresArgument => {
            decls = "fn r(w: Int) -> Int\n  requires w >= 0\n{ w }\n".into();
            props = format!("invariant p {{ r({e}) >= 1 }}\n");
        }
        Path::Guard => {
            require = format!("{bound}require {e} >= 1\n  ");
            props = "invariant p { x >= 0 }\n".into();
        }
        Path::ActionBody => {
            next = if later {
                format!("x + ({e})")
            } else {
                e.clone()
            };
            props = "invariant p { x >= 0 }\n".into();
        }
        Path::Init => {
            init = e.clone();
            props = "invariant p { x >= 0 }\n".into();
        }
        Path::TemporalBare => props = format!("temporal p {{ {e} >= 1 }}\n"),
        Path::Always => props = format!("temporal p {{ always {{ {e} >= 1 }} }}\n"),
        Path::Eventually => props = format!("temporal p {{ eventually {{ {e} >= 1 }} }}\n"),
        Path::View => {
            decls = format!("derived vw = (x, {e})\n");
            props = "invariant p { x >= 0 }\n".into();
            spec = if later {
                "spec main {\n  view vw\n  allow Deadlock\n}".into()
            } else {
                "spec main { view vw }".into()
            };
        }
    }
    if require.is_empty() {
        require = bound.to_string();
    }
    format!(
        "# breach seed {}: row {} path {:?} {:?} {}\n{}{}state x: {}\ninit {{ x = {init} }}\nstep {{\n  {require}next {{ x' = {next} }}\n}}\n{props}{spec}\n",
        b.seed,
        b.row.id,
        path,
        b.reading,
        if b.reached { "reached" } else { "legal" },
        b.row.prelude,
        decls,
        if later { "0..3" } else { "Int" },
    )
}

/// What the run says, without the place: the text of a ToolError, else the verdicts of the jobs.
pub fn summary(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Report(jobs, _) => {
            if let Some(job) = jobs.iter().find(|j| j.actual == "ToolError")
                && let Answer::Error(_, text) = answer(outcome, &job.property)
            {
                return format!("error: {text}");
            }
            let mut verdicts: Vec<String> = jobs.iter().map(|j| j.actual.clone()).collect();
            for v in verdicts.iter_mut() {
                if v == "BoundedHolds" {
                    *v = "Holds".into();
                }
            }
            verdicts.sort();
            verdicts.dedup();
            format!("verdicts: {}", verdicts.join(" "))
        }
        Outcome::Rejected(message) => format!("rejected: {}", normalize(message)),
        Outcome::Crash(sig) => format!("crash: {sig}"),
        Outcome::Hang => "hang".into(),
    }
}

fn run(dir: &std::path::Path, text: &str, engine: &str, length: usize) -> Outcome {
    write_files(dir, &[("main.tal".to_string(), text.to_string())]);
    run_engine(dir, "main.tal", engine, length, None).0
}

/// The engines of the run (`TALIA_GEN_BREACH_ENGINES`, a comma list; default `native`). Each engine compares a path
/// with the direct form on the same engine.
fn engines() -> Vec<String> {
    std::env::var("TALIA_GEN_BREACH_ENGINES")
        .unwrap_or_else(|_| "native".into())
        .split(',')
        .map(|e| e.trim().to_string())
        .filter(|e| !e.is_empty())
        .collect()
}

pub fn run_seed(cfg: &Config, seed: u64, stats: &Stats, findings: &Findings) {
    let b = breach(seed);
    if let Ok(only) = std::env::var("TALIA_GEN_BREACH_PATH")
        && !only.split(',').any(|p| p == format!("{:?}", b.path))
    {
        return;
    }
    let direct_text = render(&b, Path::Direct);
    let path_text = render(&b, b.path);
    stats.add("breaches", 1);
    stats.add(&format!("path {:?}", b.path), 1);
    let mut problems = Vec::new();
    for engine in engines() {
        let dir = cfg.work.join(format!("seed{seed}-{engine}"));
        let length = cfg.length.max(3);
        let direct = run(&dir.join("direct"), &direct_text, &engine, length);
        let other = run(&dir.join("path"), &path_text, &engine, length);
        stats.add(&format!("engine runs {engine}"), 2);
        let (want, got) = (summary(&direct), summary(&other));
        if want.contains("not supported") || got.contains("not supported") {
            stats.add(&format!("{engine} refused (not compared)"), 1);
            continue;
        }
        if engine == "native" {
            let built = if b.reached {
                want == format!("error: {}", b.row.text)
            } else {
                want == "verdicts: Holds"
            };
            if !built {
                problems.push((
                    format!(
                        "direct form is not the answer of the row {} ({})",
                        b.row.id,
                        if b.reached { "reached" } else { "legal" }
                    ),
                    format!("direct: {want}\nrow: {}", b.row.text),
                ));
                continue;
            }
        }
        if want != got {
            problems.push((
                format!(
                    "{engine}: {:?} differs from the direct form: {} {} direct [{}] path [{}]",
                    b.path,
                    b.row.id,
                    if b.reached { "reached" } else { "legal" },
                    normalize(&want),
                    normalize(&got)
                ),
                format!("engine {engine}\ndirect: {want}\npath {:?}: {got}", b.path),
            ));
        }
    }
    let none = problems.is_empty();
    for (signature, detail) in problems {
        findings.add(
            cfg,
            Finding {
                seed,
                form: format!("{:?}", b.path),
                signature,
                detail,
                files: vec![("main.tal".to_string(), path_text.clone())],
                base: vec![("main.tal".to_string(), direct_text.clone())],
                command: format!("TALIA_GEN_SEEDS={seed}"),
                extra: vec![],
            },
        );
    }
    if none {
        let _ = std::fs::remove_dir_all(cfg.work.join(format!("seed{seed}-native")));
    }
}
