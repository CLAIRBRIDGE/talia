use std::fmt::Write;

use crate::{
    cluster::Cluster,
    diff::{Batch, Options},
    oracle::Class,
    run,
};

fn sha256(path: &std::path::Path) -> String {
    std::process::Command::new("sha256sum")
        .arg(path)
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .and_then(|t| t.split(' ').next().map(|s| s.chars().take(12).collect()))
        .unwrap_or_else(|| "?".into())
}

pub fn render(
    options: &Options,
    batch: &Batch,
    clusters: &[Cluster],
    load_at_start: &str,
) -> String {
    let mut out = String::new();
    let coverage = &batch.coverage;
    let _ = writeln!(out, "# fuzz-diff\n");
    let _ = writeln!(
        out,
        "- harness: commit {}",
        option_env!("TALIA_FUZZ_COMMIT").unwrap_or("not recorded (build with TALIA_FUZZ_COMMIT)")
    );
    let _ = writeln!(
        out,
        "- new binary: `{}` (sha256 {})",
        options.new.path.display(),
        sha256(&options.new.path)
    );
    if let Some(old) = &options.old {
        let _ = writeln!(
            out,
            "- old binary: `{}` (sha256 {})",
            old.path.display(),
            sha256(&old.path)
        );
    }
    let _ = writeln!(
        out,
        "- models: {} of {} asked, seeds {}..{}; {}",
        coverage.models.generated,
        options.models,
        options.first_seed,
        options.first_seed + options.models,
        if options.rewrites {
            "engine: native, each rewritten form against its base form".to_string()
        } else if options.forms {
            format!(
                "engine: native, each rewritten form against its base form; {} on both on 1 model of {}, Apalache on 1 of {}",
                if options.engines.is_empty() {
                    "no other engine".to_string()
                } else {
                    options.engines.join(", ")
                },
                crate::spec_forms::ENGINES_EVERY,
                crate::spec_forms::APALACHE_EVERY
            )
        } else {
            format!(
                "engines: native, {}; Apalache on 1 of {}",
                options.engines.join(", "),
                options.apalache_every
            )
        }
    );
    let _ = writeln!(
        out,
        "- limits: --memory-limit {} --timeout {}, cgroup {}G ({}G Apalache), CPUs {}, {} at a time",
        options.limits.memory_limit_mb,
        options.limits.timeout_s,
        options.limits.cap_gb,
        options.limits.apalache_cap_gb,
        options.limits.cpus.as_deref().unwrap_or("not pinned"),
        options.jobs
    );
    let _ = writeln!(
        out,
        "- wall time of the batch: {:.0} s; load average at start {load_at_start}, at end {}; MemAvailable {:.1} GiB",
        batch.seconds,
        run::load_average(),
        run::mem_available_gib()
    );
    if let Some(reason) = &batch.stopped {
        let _ = writeln!(out, "- STOPPED EARLY: {reason}");
    }
    let _ = writeln!(
        out,
        "\n## Front end\n\nAccepted {} of {} models ({:.0}%).\n",
        coverage.models.accepted,
        coverage.models.generated,
        coverage.acceptance_percent()
    );
    let _ = writeln!(out, "## Coverage of the generator\n\n{}", coverage.table());
    if !coverage.tallies.is_empty() {
        let tallies: Vec<String> = coverage
            .tallies
            .iter()
            .map(|(name, count)| format!("{name}: {count}"))
            .collect();
        let _ = writeln!(out, "Pairs of a base and a form: {}.\n", tallies.join("; "));
    }
    let runs: Vec<String> = coverage
        .runs
        .iter()
        .map(|(name, n)| format!("{name}: {n}"))
        .collect();
    let _ = writeln!(out, "Runs: {}.\n", runs.join("; "));
    let (documented, findings): (Vec<&Cluster>, Vec<&Cluster>) =
        clusters.iter().partition(|c| c.class == Class::Documented);
    let _ = writeln!(out, "## Clusters (one row for each cause)\n");
    if findings.is_empty() {
        let _ = writeln!(out, "None.");
    } else {
        let _ = writeln!(
            out,
            "| class | cause (names as X, numbers as N) | models | runs | second look | small model |"
        );
        let _ = writeln!(out, "|---|---|---|---|---|---|");
    }
    for cluster in findings {
        let runs: Vec<&str> = cluster.runs.iter().map(String::as_str).collect();
        let dir = cluster
            .dir
            .as_ref()
            .and_then(|d| d.strip_prefix(&options.out).ok())
            .map_or("-".to_string(), |d| format!("`{}`", d.display()));
        let _ = writeln!(
            out,
            "| {} | {} | {} | {} | {} | {dir} |",
            cluster.class.label(),
            cluster.cause.replace('|', r"\|"),
            cluster.seeds.len(),
            runs.join(", "),
            cluster.note
        );
    }
    if !documented.is_empty() {
        let _ = writeln!(
            out,
            "\n## Documented limits (not findings)\n\n| cause | models | page |\n|---|---|---|"
        );
    }
    for cluster in documented {
        let page = crate::mask::documented(&cluster.cause).unwrap_or("");
        let _ = writeln!(
            out,
            "| {} | {} | {page} |",
            cluster.cause.replace('|', r"\|"),
            cluster.seeds.len()
        );
    }
    out
}

pub fn models_table(batch: &Batch) -> String {
    let mut out = String::from("seed\taccepted\tshape\tfindings\n");
    for result in &batch.results {
        let causes: Vec<String> = crate::diff::keys(result)
            .into_iter()
            .map(|(class, cause)| format!("{}: {cause}", class.label()))
            .collect();
        let _ = writeln!(
            out,
            "{}\t{}\t{}\t{}",
            result.seed,
            result.accepted,
            result.shape,
            causes.join(" || ")
        );
    }
    out
}
