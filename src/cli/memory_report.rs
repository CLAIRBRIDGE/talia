use super::*;

#[derive(serde::Serialize, Default, Debug, PartialEq, Eq)]
struct DefaultMemory {
    #[serde(skip_serializing_if = "Option::is_none")]
    disk_use_starts_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stop_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tlc_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    apalache_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    z3_bytes: Option<u64>,
}

static DEFAULT_MEMORY: std::sync::OnceLock<DefaultMemory> = std::sync::OnceLock::new();

fn gib(bytes: u64) -> String {
    format!("{:.1} GiB", bytes as f64 / talia::memory::GIB as f64)
}

fn percent(bytes: u64, ram: u64) -> String {
    let tenths = (bytes as f64 * 1000.0 / ram as f64).round() as u64;
    if tenths.is_multiple_of(10) {
        format!("{}", tenths / 10)
    } else {
        format!("{}.{}", tenths / 10, tenths % 10)
    }
}

fn bytes(mb: usize) -> u64 {
    (mb as u64).saturating_mul(talia::memory::MIB)
}

fn describe(
    memory: &talia::memory::RunBudget,
    ram: u64,
    stop_mb: usize,
    fallback: bool,
) -> (String, DefaultMemory) {
    let of_ram = |mb: usize| format!("{} ({}% of RAM)", gib(bytes(mb)), percent(bytes(mb), ram));
    let mut note = DefaultMemory::default();
    let mut parts = vec![];
    if let Some(native) = memory.native_mb {
        note.disk_use_starts_bytes = Some(bytes(native));
        note.stop_bytes = Some(bytes(stop_mb));
        let half = if memory.tlc.is_some() {
            ", its half"
        } else {
            ""
        };
        parts.push(format!(
            "disk use of the native search starts at {}{half}, stop at {}",
            of_ram(native),
            gib(bytes(stop_mb))
        ));
    }
    if let Some(tlc) = memory.tlc {
        note.tlc_bytes = Some(bytes(tlc.total_mb));
        parts.push(format!(
            "TLC gets {}: Java heap {}, direct memory {}",
            of_ram(tlc.total_mb),
            gib(bytes(tlc.heap_mb)),
            gib(bytes(tlc.direct_mb))
        ));
    }
    if let Some(apalache) = memory.apalache {
        note.apalache_bytes = Some(bytes(apalache.total_mb));
        parts.push(format!(
            "Apalache gets {}: Java heap {}, native and solver memory {}",
            of_ram(apalache.total_mb),
            gib(bytes(apalache.heap_mb)),
            gib(bytes(apalache.direct_mb))
        ));
    }
    if let Some(z3) = memory.z3_mb {
        note.z3_bytes = Some(bytes(z3));
        parts.push(if fallback {
            format!(
                "Talia resident memory and fallback Z3 allocations each stop at {}",
                of_ram(z3)
            )
        } else {
            format!("symbolic jobs stop at {} resident memory", of_ram(z3))
        });
    }
    (
        format!("memory: no --memory-limit given; {}", parts.join("; ")),
        note,
    )
}

pub(super) fn announce_default(memory: &talia::memory::RunBudget) -> Result<(), String> {
    let ram = talia::memory::ram_bytes()?;
    let stop_mb = if memory.native_mb.is_some() {
        talia::memory::default_stop_mb()?
    } else {
        0
    };
    let fallback = matches!(talia::symbolic::solver::configured_program(), Ok(Some(_)));
    let (line, note) = describe(memory, ram, stop_mb, fallback);
    eprintln!("{line}");
    let _ = DEFAULT_MEMORY.set(note);
    Ok(())
}

pub(super) fn with_default_memory(json: String) -> String {
    let json = match DEFAULT_MEMORY.get() {
        Some(note) => talia::source_record::with_field(json, "memory_default", note),
        None => json,
    };
    let choices = talia::explore::optimize_choices();
    if choices.is_empty() {
        json
    } else {
        talia::source_record::with_field(json, "optimize", &choices)
    }
}

pub(super) fn report_engines(engine: &str) -> Vec<&'static str> {
    match engine {
        "parity" => vec!["tlc", "native"],
        "parity-symbolic" => vec!["symbolic", "apalache"],
        "tlc" => vec!["tlc"],
        "native" => vec!["native"],
        "apalache" => vec!["apalache"],
        _ => vec!["symbolic"],
    }
}

pub(super) fn prepare(
    args: &CheckArgs,
    jobs: &[talia::artifact::Job],
    selection: &plan::SelectionSummary,
    unselected: &[talia::artifact::Job],
    bound: &talia::bound::Bound,
    names: &modules::NameTable,
    files: &[(String, String)],
) {
    let engine = args.engine.name();
    let engines = report_engines(engine);
    let mut report = trace::Report {
        jobs: engines
            .iter()
            .flat_map(|engine| trace::interrupted_jobs(jobs, engine, None))
            .collect(),
        warnings: vec![],
        bound: Some(bound.clone()),
        graph: None,
        graph_omitted: args.graph_output.wanted().then(|| "memory_limit".into()),
        graph_dir: None,
        selection: None,
        comparison: None,
        names: names.clone(),
        clauses: vec![],
        stopped: None,
    };
    report.include_selection(selection.clone(), unselected, &engines);
    let finished = args.graph_output.finish(&mut report, engine, files);
    let json = args.json;
    let certify = args.certify;
    let color = report_color(args.color);
    trace::prepare_fallback_report(move |message| {
        for job in &mut report.jobs {
            if job.reason.as_deref() == Some("interrupted") {
                job.actual = trace::Actual::ToolError;
                job.error = Some(message.into());
                job.reason = Some(trace::MEMORY_STOP_REASON.into());
            }
        }
        let text = if json {
            with_default_memory(with_tla_names(finished.json(report.json())))
        } else {
            report.human_colored(color)
        };
        if certify {
            super::certify::memory_stop(json, text)
        } else {
            text
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use talia::memory::{GIB, RunBudget};

    const RAM: u64 = 32 * GIB;

    fn budget(engine: &str) -> RunBudget {
        RunBudget::for_engine((RAM / 4 * 3 / talia::memory::MIB) as usize, engine).unwrap()
    }

    #[test]
    fn each_engine_says_its_default_limits() {
        let stop = (RAM / 10 * 9 / talia::memory::MIB) as usize;
        let line = |engine: &str| describe(&budget(engine), RAM, stop, false).0;
        assert_eq!(
            line("native"),
            "memory: no --memory-limit given; disk use of the native search starts at 24.0 GiB (75% of RAM), stop at 28.8 GiB"
        );
        assert_eq!(
            line("tlc"),
            "memory: no --memory-limit given; TLC gets 24.0 GiB (75% of RAM): Java heap 18.0 GiB, direct memory 6.0 GiB"
        );
        assert_eq!(
            line("apalache"),
            "memory: no --memory-limit given; Apalache gets 24.0 GiB (75% of RAM): Java heap 12.0 GiB, native and solver memory 12.0 GiB"
        );
        assert_eq!(
            line("symbolic"),
            "memory: no --memory-limit given; symbolic jobs stop at 24.0 GiB (75% of RAM) resident memory"
        );
        assert_eq!(
            line("parity"),
            "memory: no --memory-limit given; disk use of the native search starts at 12.0 GiB (37.5% of RAM), its half, stop at 28.8 GiB; TLC gets 12.0 GiB (37.5% of RAM): Java heap 9.0 GiB, direct memory 3.0 GiB"
        );
        assert_eq!(
            line("parity-symbolic"),
            "memory: no --memory-limit given; Apalache gets 12.0 GiB (37.5% of RAM): Java heap 6.0 GiB, native and solver memory 6.0 GiB; symbolic jobs stop at 12.0 GiB (37.5% of RAM) resident memory"
        );
    }

    #[test]
    fn the_report_field_holds_only_the_limits_of_the_engine() {
        let stop = 1000;
        let json = |engine: &str| {
            serde_json::to_string(&describe(&budget(engine), RAM, stop, false).1).unwrap()
        };
        assert!(
            json("native").starts_with(r#"{"disk_use_starts_bytes":25769803776,"stop_bytes":"#)
        );
        assert_eq!(json("tlc"), r#"{"tlc_bytes":25769803776}"#);
        assert_eq!(json("apalache"), r#"{"apalache_bytes":25769803776}"#);
        assert_eq!(json("symbolic"), r#"{"z3_bytes":25769803776}"#);
        assert!(json("parity").contains(r#""tlc_bytes":12884901888"#));
    }
}
