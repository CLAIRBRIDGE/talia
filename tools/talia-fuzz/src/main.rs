use std::{path::PathBuf, process::ExitCode, time::Duration};

use talia_fuzz::{
    cluster, corpus, diff,
    oracle::Class,
    report,
    run::{self, Binary, Limits},
    spec::{FAMILIES, ModelSpec, seeded_family_bytes},
};

const USAGE: &str = "usage:
  talia-fuzz diff --bin PATH [--old PATH] [--models N] [--seed S] [--jobs J] [--cpus LIST]
                  [--engines tlc,symbolic,apalache] [--apalache-every K] [--out DIR]
                  [--minutes M] [--shrink-seconds S] [--no-shrink] [--no-cgroup] [--seeds-every K]
                  [--inductive-every K] [--forms]
                  [--family nest|narrow|maps|records|rewrites]
  talia-fuzz replay --bin PATH [--filter TEXT] [--cpus LIST] [--jobs J] [--no-cgroup]
                  replay the cases of tests/generated/corpus/fuzz_diff
  talia-fuzz promote --bin PATH --from DIR --name SLUG [--cause TEXT] [--length N] [--fixed] [--fixed-in VERSION] [--seeds] [--inductive] [--timeout S]
                  [--note TEXT]   make a corpus case from the model in DIR (a cluster folder of a diff run);
                  --fixed marks it fixed in this version of talia, --fixed-in VERSION in another release
  talia-fuzz seed-corpus --out DIR [--models N]
                  write the inputs of seeds 0 to N as the first corpus of the crash target crash_spec
  talia-fuzz show [--form NAME] (--seed S | --input FILE) [--out DIR]
                  print the model of a seed or of an input file of the crash mode, or write its files";

struct Args(Vec<String>);

impl Args {
    fn value(&mut self, name: &str) -> Option<String> {
        let at = self.0.iter().position(|a| a == name)?;
        self.0.remove(at);
        if at < self.0.len() {
            Some(self.0.remove(at))
        } else {
            fail(&format!("{name} needs a value"))
        }
    }
    fn number(&mut self, name: &str, default: u64) -> u64 {
        match self.value(name) {
            Some(text) => text
                .parse()
                .unwrap_or_else(|_| fail(&format!("{name}: not a number: {text}"))),
            None => default,
        }
    }
    fn flag(&mut self, name: &str) -> bool {
        let at = self.0.iter().position(|a| a == name);
        at.map(|at| self.0.remove(at)).is_some()
    }
}

fn fail(message: &str) -> ! {
    eprintln!("talia-fuzz: {message}\n{USAGE}");
    std::process::exit(2)
}

fn binary(label: &str, path: String) -> Binary {
    let path =
        std::fs::canonicalize(&path).unwrap_or_else(|e| fail(&format!("binary {path}: {e}")));
    Binary {
        label: label.into(),
        path,
    }
}

fn check_cgroup(limits: &Limits) {
    if limits.cap_gb == 0 {
        return;
    }
    if std::env::var_os("XDG_RUNTIME_DIR").is_none() {
        // SAFETY: getuid has no failure mode; this runs before any thread starts.
        let uid = unsafe { libc::getuid() };
        // SAFETY: no other thread exists yet.
        unsafe { std::env::set_var("XDG_RUNTIME_DIR", format!("/run/user/{uid}")) };
    }
    let ok = std::process::Command::new("systemd-run")
        .args([
            "--user",
            "--scope",
            "-q",
            "-p",
            "MemoryMax=3G",
            "-p",
            "MemorySwapMax=0",
            "true",
        ])
        .status()
        .is_ok_and(|s| s.success());
    if !ok {
        fail(
            "systemd-run --user --scope does not work here, so the memory cap cannot be applied (--no-cgroup runs without it)",
        );
    }
}

fn options(args: &mut Args, default_out: &str) -> diff::Options {
    let started = std::time::Instant::now();
    let new = binary(
        "new",
        args.value("--bin")
            .unwrap_or_else(|| fail("--bin PATH is required")),
    );
    let old = args
        .value("--old")
        .filter(|p| !p.is_empty())
        .map(|p| binary("old", p));
    let mut limits = Limits {
        cpus: args.value("--cpus").filter(|c| !c.is_empty()),
        ..Limits::default()
    };
    limits.timeout_s = args.number("--timeout", limits.timeout_s);
    if args.flag("--no-cgroup") {
        limits.cap_gb = 0;
        limits.apalache_cap_gb = 0;
    }
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let out = args.value("--out").filter(|p| !p.is_empty()).map_or_else(
        || PathBuf::from(format!("target/{default_out}/{stamp}")),
        PathBuf::from,
    );
    std::fs::create_dir_all(&out)
        .unwrap_or_else(|e| fail(&format!("--out {}: {e}", out.display())));
    let minutes = args.number("--minutes", 12);
    if minutes > 15 {
        fail("--minutes is at most 15: the whole command ends at this deadline");
    }
    limits.deadline =
        Some(started + Duration::from_secs(60 * minutes).saturating_sub(Duration::from_secs(5)));
    let end = started + Duration::from_secs(60 * minutes);
    std::thread::spawn(move || {
        let left = end.saturating_duration_since(std::time::Instant::now());
        std::thread::sleep(left + Duration::from_secs(10));
        eprintln!("talia-fuzz: stopped 10 s after the deadline of --minutes {minutes}");
        std::process::exit(124);
    });
    let family_name = args.value("--family");
    let rewrites = family_name.as_deref() == Some(talia_fuzz::rewrites::FAMILY);
    let family_name = family_name.filter(|_| !rewrites);
    diff::Options {
        new,
        old,
        engines: args
            .value("--engines")
            .unwrap_or_else(|| "tlc,symbolic,apalache".into())
            .split(',')
            .filter(|e| !e.is_empty())
            .map(str::to_string)
            .collect(),
        apalache_every: args.number("--apalache-every", 10).max(1),
        limits,
        jobs: match args.value("--jobs").filter(|j| !j.is_empty()) {
            Some(text) => text
                .parse::<usize>()
                .unwrap_or_else(|_| fail("--jobs: not a number"))
                .max(1),
            None => jobs_by_memory(),
        },
        first_seed: args.number("--seed", 0),
        models: args.number("--models", 100),
        out: std::fs::canonicalize(&out).expect("the out folder exists"),
        deadline: started + Duration::from_secs(60 * minutes),
        batch_share: Duration::from_secs(36 * minutes),
        shrink: Duration::from_secs(args.number("--shrink-seconds", 30)),
        confirm: !args.flag("--no-shrink"),
        z3: std::env::var_os("TALIA_Z3")
            .map(PathBuf::from)
            .filter(|p| p.is_file()),
        inductive_every: args.number("--inductive-every", 1),
        seeds_every: args.number("--seeds-every", 0),
        rewrites,
        forms: args.flag("--forms"),
        family: family_name.map(|name| {
            FAMILIES
                .iter()
                .find(|(family, _)| *family == name)
                .map(|(_, first)| *first)
                .unwrap_or_else(|| {
                    fail(&format!(
                        "--family: {name} is not one of nest, narrow, maps, records, rewrites"
                    ))
                })
        }),
        min_available_gib: 8.0,
    }
}

fn jobs_by_memory() -> usize {
    let free = run::mem_available_gib() - 8.0;
    ((free / 3.5) as usize).clamp(1, 28)
}

fn diff_command(mut args: Args) -> ExitCode {
    let options = options(&mut args, "fuzz-diff");
    if !args.0.is_empty() {
        fail(&format!("unknown arguments: {:?}", args.0));
    }
    for engine in &options.engines {
        if !run::ENGINES.contains(&engine.as_str()) || engine == "native" {
            fail(&format!(
                "--engines: {engine} is not one of tlc, symbolic, apalache"
            ));
        }
    }
    check_cgroup(&options.limits);
    let load = run::load_average();
    eprintln!(
        "fuzz-diff: {} models, {} at a time, out {}",
        options.models,
        options.jobs,
        options.out.display()
    );
    let batch = diff::run_batch(&options);
    let mut clusters = cluster::clusters(&batch);
    eprintln!(
        "fuzz-diff: batch done in {:.0} s, {} clusters; second look and shrink",
        batch.seconds,
        clusters.len()
    );
    cluster::finish(&options, &mut clusters);
    let _ = std::fs::remove_dir_all(options.out.join("work"));
    let text = report::render(&options, &batch, &clusters, &load);
    std::fs::write(options.out.join("report.md"), &text).expect("write report.md");
    std::fs::write(options.out.join("models.tsv"), report::models_table(&batch))
        .expect("write models.tsv");
    println!(
        "{text}\nReport: {}",
        options.out.join("report.md").display()
    );
    let wrong = clusters.iter().any(|c| c.class == Class::WrongAnswer);
    if wrong {
        println!("WRONG ANSWER found: see the clusters of that class.");
    }
    if clusters.iter().all(|c| c.class == Class::Documented) {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn replay_command(mut args: Args) -> ExitCode {
    let options = options(&mut args, "fuzz-replay");
    let filter = args.value("--filter").unwrap_or_default();
    check_cgroup(&options.limits);
    let (lines, problems) = corpus::replay_all(&options, &filter);
    for line in &lines {
        println!("{line}");
    }
    println!(
        "fuzz-replay: {} cases, {} problems",
        lines.len(),
        problems.len()
    );
    if problems.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn promote_command(mut args: Args) -> ExitCode {
    let mut options = options(&mut args, "fuzz-promote");
    let from = PathBuf::from(
        args.value("--from")
            .unwrap_or_else(|| fail("--from DIR is required")),
    );
    let slug = args
        .value("--name")
        .unwrap_or_else(|| fail("--name SLUG is required"));
    let wanted = args.value("--cause").unwrap_or_default();
    let length = args.number("--length", 5) as usize;
    let fixed_in = args.value("--fixed-in");
    let fixed_in = (args.flag("--fixed") || fixed_in.is_some())
        .then(|| fixed_in.unwrap_or_else(|| corpus::crate_version().to_string()));
    if let Some(version) = &fixed_in
        && let Some(error) = corpus::fixed_in_error("--fixed-in", Some(version))
    {
        fail(&error);
    }
    let note = args.value("--note").unwrap_or_default();
    options.old = None;
    check_cgroup(&options.limits);
    let bare = wanted
        .split_once("] ")
        .map_or(wanted.as_str(), |(_, rest)| rest);
    let files = corpus::model_files(&from);
    let scope = diff::Scope::All {
        apalache: options.engines.iter().any(|e| e == "apalache"),
        seeds: args.flag("--seeds"),
        inductive: args.flag("--inductive"),
    };
    let work = options
        .out
        .join(format!("talia-fuzz-promote-{}", std::process::id()));
    let result = diff::evaluate_files(&options, &files, length, &work, &scope, None);
    let _ = std::fs::remove_dir_all(&work);
    let matching: Vec<_> = result
        .findings
        .iter()
        .filter(|f| corpus::signature(f).contains(bare))
        .collect();
    let mut seen = std::collections::BTreeSet::new();
    let distinct: Vec<_> = matching
        .iter()
        .filter(|f| seen.insert(corpus::signature(f)))
        .collect();
    match (distinct.as_slice(), &fixed_in) {
        ([finding], None) => {
            let id = corpus::promote(
                &from,
                finding,
                &slug,
                length,
                None,
                &note,
                options.limits.timeout_s,
            );
            println!("promoted: {id}\nsignature: {}", corpus::signature(finding));
            ExitCode::SUCCESS
        }
        ([], Some(version)) if !wanted.is_empty() => {
            let finding = corpus::fixed_finding(&wanted);
            let id = corpus::promote(
                &from,
                &finding,
                &slug,
                length,
                Some(version),
                &note,
                options.limits.timeout_s,
            );
            println!("promoted as fixed: {id}\nsignature: {wanted}");
            ExitCode::SUCCESS
        }
        _ => {
            println!(
                "promote needs one signature; the model shows {} with --cause {wanted:?}:",
                distinct.len()
            );
            for finding in &result.findings {
                println!("  [{}] {}", finding.run, corpus::signature(finding));
            }
            println!("  runs: {}", result.runs.join(", "));
            if result.cut {
                println!("  the deadline cut the runs of this model");
            }
            for command in &result.commands {
                println!("  {command}");
            }
            ExitCode::from(1)
        }
    }
}

fn selftest_sleep(mut args: Args) -> ExitCode {
    let options = options(&mut args, "selftest");
    let words: Vec<String> = ["sleep", "600"].iter().map(|s| s.to_string()).collect();
    let outer = Duration::from_secs(3600);
    let done = run::run_words(&words, &options.out, None, outer, options.limits.deadline);
    println!("selftest-sleep: cut by the deadline: {}", done.cut);
    if done.cut {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

const SEED_MODEL_BYTES: usize = 3000;
const SEED_FRONT_END: std::time::Duration = std::time::Duration::from_millis(300);

fn seed_corpus(mut args: Args) -> ExitCode {
    let out = PathBuf::from(
        args.value("--out")
            .unwrap_or_else(|| fail("--out DIR is required")),
    );
    let models = args.number("--models", 40);
    std::fs::create_dir_all(&out)
        .unwrap_or_else(|e| fail(&format!("--out {}: {e}", out.display())));
    let (mut written, mut slow) = (0, 0);
    for seed in 0..models {
        let mut bytes = seeded_family_bytes(seed, None);
        let (spec, read) = ModelSpec::read(&bytes);
        bytes.truncate(read);
        let size: usize = spec.files().iter().map(|(_, text)| text.len()).sum();
        if size > SEED_MODEL_BYTES {
            continue;
        }
        if !talia_fuzz::crash::front_end_ends_within(spec.files(), SEED_FRONT_END) {
            slow += 1;
            continue;
        }
        written += 1;
        std::fs::write(out.join(format!("seed-{seed:04}")), bytes).expect("write a corpus input");
    }
    println!(
        "seed-corpus: {written} of {models} inputs in {}; {slow} left out, front end over {} ms",
        out.display(),
        SEED_FRONT_END.as_millis()
    );
    ExitCode::SUCCESS
}

fn show_command(mut args: Args) -> ExitCode {
    let bytes = match args.value("--input") {
        Some(path) => {
            std::fs::read(&path).unwrap_or_else(|e| fail(&format!("--input {path}: {e}")))
        }
        None => {
            let family = args
                .value("--family")
                .and_then(|n| FAMILIES.iter().find(|(f, _)| *f == n).map(|(_, b)| *b));
            seeded_family_bytes(args.number("--seed", 0), family)
        }
    };
    let spec = ModelSpec::from_bytes(&bytes);
    let files = match args.value("--form") {
        Some(form) => {
            talia_fuzz::spec_forms::form_files(&spec, &format!("new native form {form}"))
                .unwrap_or_else(|| fail(&format!("--form: the model has no form {form}")))
                .1
        }
        None => spec.files(),
    };
    match args.value("--out") {
        Some(dir) => run::write_model(std::path::Path::new(&dir), &files),
        None => {
            println!("shape: {}", spec.shape());
            for (path, text) in files {
                println!("----- {path}\n{text}");
            }
        }
    }
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let mut words: Vec<String> = std::env::args().skip(1).collect();
    if words.is_empty() {
        fail("a command is required");
    }
    let command = words.remove(0);
    match command.as_str() {
        "diff" => diff_command(Args(words)),
        "replay" => replay_command(Args(words)),
        "promote" => promote_command(Args(words)),
        "selftest-sleep" => selftest_sleep(Args(words)),
        "seed-corpus" => seed_corpus(Args(words)),
        "show" => show_command(Args(words)),
        other => fail(&format!("unknown command {other}")),
    }
}
