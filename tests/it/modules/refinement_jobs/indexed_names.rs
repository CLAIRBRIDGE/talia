use super::*;

const FOLDER: &str = "indexed_names";

fn agree(test: &str, files: &[&str], model: &str, table: &[Cell<'_>], length: usize) {
    super::agree(FOLDER, test, files, model, table, length);
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_guard_that_reads_no_state_compiles_in_an_indexed_instance() {
        agree(
            "a_guard_that_reads_no_state_compiles_in_an_indexed_instance",
            &["abs_bump.tal", "model_bump.tal"],
            "model_bump.tal",
            &[
                ("main", "refinement", Actual::Holds),
                ("bad", "refinement", Actual::Counterexample),
            ],
            4,
        );
    }

    #[test]
    fn an_index_named_like_an_abstract_state_does_not_hide_a_wrong_start() {
        agree(
            "an_index_named_like_an_abstract_state_does_not_hide_a_wrong_start",
            &["abs_start.tal", "model_start.tal"],
            "model_start.tal",
            &[("main", "refinement", Actual::Counterexample)],
            3,
        );
    }

    #[test]
    fn an_index_named_like_an_action_parameter_compiles_without_maps() {
        agree(
            "an_index_named_like_an_action_parameter_compiles_without_maps",
            &["abs_param.tal", "model_plain.tal"],
            "model_plain.tal",
            &[
                ("main", "at_most_one", Actual::Holds),
                ("main", "still_zero", Actual::Counterexample),
            ],
            6,
        );
    }

    #[test]
    fn an_index_named_like_a_parameter_of_an_abstract_fn_compiles() {
        agree(
            "an_index_named_like_a_parameter_of_an_abstract_fn_compiles",
            &["abs_fn.tal", "model_fn.tal"],
            "model_fn.tal",
            &[
                ("main", "refinement", Actual::Holds),
                ("bad", "refinement", Actual::Counterexample),
            ],
            4,
        );
    }

    #[test]
    fn an_index_named_like_an_abstract_state_reads_the_state() {
        agree(
            "an_index_named_like_an_abstract_state_reads_the_state",
            &["abs_state.tal", "model_state.tal"],
            "model_state.tal",
            &[
                ("main", "refinement", Actual::Holds),
                ("bad", "refinement", Actual::Counterexample),
            ],
            6,
        );
    }

    #[test]
    fn a_fair_action_whose_guard_reads_no_state_is_checked_per_index() {
        agree(
            "a_fair_action_whose_guard_reads_no_state_is_checked_per_index",
            &["abs_bump_fair.tal", "model_bump_fair.tal"],
            "model_bump_fair.tal",
            &[
                ("fair_flips", "refinement", Actual::Holds),
                ("fair_flips", "refinement_fairness", Actual::Holds),
                ("unfair", "refinement", Actual::Holds),
                ("unfair", "refinement_fairness", Actual::Counterexample),
            ],
            6,
        );
    }

    #[test]
    fn an_index_named_like_a_state_reads_the_state_without_maps() {
        agree(
            "an_index_named_like_a_state_reads_the_state_without_maps",
            &["abs_count.tal", "model_count.tal"],
            "model_count.tal",
            &[
                ("main", "at_most_two", Actual::Holds),
                ("main", "still_zero", Actual::Counterexample),
                ("main", "both_two", Actual::Witness),
            ],
            6,
        );
    }
}
