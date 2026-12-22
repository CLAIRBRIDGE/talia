use super::*;

pub(super) fn check_mode_flags(args: &CheckArgs, engine: &str) -> Result<(), String> {
    for (given, flag) in [(args.exact, "--exact"), (args.fingerprint, "--fingerprint")] {
        if given && !matches!(engine, "native" | "parity") {
            return Err(format!("{flag} applies only to --engine native or parity"));
        }
    }
    Ok(())
}

pub(super) fn check_storage_flags(args: &CheckArgs, engine: &str) -> Result<(), String> {
    let native = matches!(engine, "native" | "parity");
    if args.visited_shards.is_some() && !native {
        return Err("--visited-shards applies only to --engine native or parity".into());
    }
    if args.recent_states.is_some() && !native {
        return Err("--recent-states applies only to --engine native or parity".into());
    }
    check_disable_opt(&args.disable_opt, engine)?;
    if args.direct_io && !native {
        return Err("--direct-io applies only to --engine native or parity".into());
    }
    if args.seen_filter_entries.is_some() && !native {
        return Err("--seen-filter-entries applies only to --engine native or parity".into());
    }
    if args.seen_filter_entries.is_some() {
        for (given, flag) in [
            (args.exact, "--exact"),
            (args.simulate.is_some(), "--simulate"),
        ] {
            if given {
                let name = if args.seen_filter_direct {
                    "--seen-filter-entries and --seen-filter-direct apply"
                } else {
                    "--seen-filter-entries applies"
                };
                return Err(format!(
                    "{name} only to a fingerprint search, not with {flag}"
                ));
            }
        }
    }
    if args.seen_filter_entries.is_some() {
        for (given, flag) in [
            (args.deterministic, "--deterministic"),
            (args.tlc_parity, "--tlc-parity"),
        ] {
            if given {
                let name = if args.seen_filter_direct {
                    "--seen-filter-entries and --seen-filter-direct apply"
                } else {
                    "--seen-filter-entries applies"
                };
                return Err(format!(
                    "{name} only to a search that numbers states in arrival order, not with {flag}"
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn check_filter_with_edges(
    args: &CheckArgs,
    engine: &str,
    checked: &check::Checked,
    jobs: &[talia::artifact::Job],
) -> Result<(), String> {
    if args.seen_filter_entries.is_none() || !matches!(engine, "native" | "parity") {
        return Ok(());
    }
    let Some(reason) = talia::explore::edge_data_reason(checked, jobs, args.graph_output.wanted())
    else {
        return Ok(());
    };
    let name = if args.seen_filter_direct {
        "--seen-filter-entries and --seen-filter-direct apply"
    } else {
        "--seen-filter-entries applies"
    };
    Err(format!(
        "{name} only to a search that keeps no edges of the graph, and this one does: {reason}. \
         The seen set on disk keeps the ID of each state for the edges, and the filter reads runs \
         of fingerprints without IDs. Run without --seen-filter-entries"
    ))
}

pub(super) fn native_fingerprint(
    args: &CheckArgs,
    engine: &str,
    checked: &check::Checked,
    jobs: &[talia::artifact::Job],
) -> (bool, Option<String>) {
    if args.simulate.is_some() || !matches!(engine, "native" | "parity") {
        return (false, None);
    }
    talia::explore::seen_mode(args.exact, checked, jobs)
}
