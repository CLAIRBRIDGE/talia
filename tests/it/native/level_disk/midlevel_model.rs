use super::*;

const SELF_MODEL: &str = "tests/self/parallel_search/search.tal";

#[test]
fn midlevel_self_model_preserves_search() {
    for scenario in [
        "midlevel_one",
        "midlevel_four",
        "midlevel_flat_three",
        "midlevel_stop",
    ] {
        let mut args = vec!["--workers", "1", "--scenario", scenario];
        for property in [
            "current_file_is_the_suffix",
            "no_double_claim",
            "complete_reachable",
            "unique_ids",
            "dense_ids",
            "frontier_in_id_order",
            "level_file_in_id_order",
            "level_file_is_the_level",
            "rows_before_next_chunk",
            "stopped_chunk_published",
            "checked_before_expand",
            "each_position_once",
            "no_state_expanded_twice",
            "counts_and_verdict_equal_ram",
            "counterexample_trace_replays",
            "no_dangling_kept_value",
            "waiting_states_have_bytes",
        ] {
            args.extend(["--property", property]);
        }
        let checked = run(SELF_MODEL, &args, &[]);
        assert_eq!(checked.code, Some(0), "{scenario}: {}", checked.report);
        assert!(!actuals(&checked).is_empty());
        assert!(
            actuals(&checked).iter().all(|actual| actual == "Holds"),
            "{scenario}: {}",
            checked.report
        );
    }
}

#[test]
fn midlevel_self_model_catches_ownership_mutations() {
    mutations(&[
        (
            "    kept'            = {}\n    encoded'         = encoded }",
            "    kept'            = kept\n    encoded'         = encoded }",
            "no_dangling_kept_value",
        ),
        (
            "    encoded'         = encoded }",
            "    encoded'         = encoded - list.to_set(next_frontier) }",
            "waiting_states_have_bytes",
        ),
    ]);
}

#[test]
fn midlevel_self_model_catches_suffix_mutations() {
    mutations(&[
        (
            "  let suffix = frontier[batch_end:list.length(frontier)]",
            "  let suffix = frontier[batch_end + 1:list.length(frontier)]",
            "current_file_is_the_suffix",
        ),
        (
            "  next { current_file' = suffix",
            "  next { current_file' = []",
            "current_file_is_the_suffix",
        ),
        (
            "  next { current_file' = suffix",
            "  next { current_file' = frontier[:batch_end] + frontier[:batch_end] + suffix",
            "current_file_is_the_suffix",
        ),
    ]);
}

fn mutations(edits: &[(&str, &str, &str)]) {
    let source = std::fs::read_to_string(SELF_MODEL).unwrap();
    for &(old, replacement, property) in edits {
        assert_eq!(source.matches(old).count(), 1, "{property}");
        let folder = Folder::new();
        let path = folder.0.join("mutation.tal");
        std::fs::write(&path, source.replacen(old, replacement, 1)).unwrap();
        let output = command(
            &folder,
            path.to_str().unwrap(),
            &[
                "--workers",
                "1",
                "--scenario",
                "midlevel_four",
                "--property",
                property,
            ],
            &[],
        )
        .output()
        .unwrap();
        let mutated = finish(&folder, output, property);
        assert!(
            mutated.report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|job| { job["property"] == property && job["actual"] == "Counterexample" }),
            "{property}: {}",
            mutated.report
        );
        assert_replays(&mutated);
    }
}

#[test]
fn midlevel_self_model_can_move_inside_level() {
    let checked = run(
        SELF_MODEL,
        &[
            "--workers",
            "1",
            "--scenario",
            "midlevel_four",
            "--property",
            "midlevel_move_in_progress",
        ],
        &[],
    );
    assert_eq!(checked.code, Some(0), "{}", checked.report);
    assert!(!actuals(&checked).is_empty());
    assert!(actuals(&checked).iter().all(|actual| actual == "Witness"));
}
