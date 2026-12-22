use super::*;

const FOLDER: &str = "captured_names";

fn agree(test: &str, files: &[&str], model: &str, table: &[Cell<'_>], length: usize) {
    super::agree(FOLDER, test, files, model, table, length);
}

const VALUE_FORMS: [&str; 15] = [
    "fn_parameter",
    "fn_let",
    "quantifier_all",
    "quantifier_any",
    "set_filter",
    "list_filter",
    "set_image",
    "list_image",
    "map_keys",
    "body_let",
    "lambda",
    "case_tuple",
    "case_field",
    "all_tuple",
    "any_field",
];

const STEP_FORMS: [&str; 5] = [
    "action_parameter",
    "action_let",
    "action_choose",
    "action_pattern",
    "update_parameter",
];

mod tool_tlc {
    use super::*;

    #[test]
    fn an_argument_is_not_read_as_an_action_parameter_of_the_same_name() {
        agree(
            "an_argument_is_not_read_as_an_action_parameter_of_the_same_name",
            &["abs_cap.tal", "model_cap.tal"],
            "model_cap.tal",
            &[
                ("main", "at_most_one", Actual::Counterexample),
                ("main", "at_most_two", Actual::Holds),
            ],
            4,
        );
    }

    #[test]
    fn an_update_argument_is_not_read_as_a_local_of_the_update() {
        agree(
            "an_update_argument_is_not_read_as_a_local_of_the_update",
            &["abs_update.tal", "model_update.tal"],
            "model_update.tal",
            &[
                ("main", "refinement", Actual::Holds),
                ("bad", "refinement", Actual::Counterexample),
            ],
            4,
        );
    }

    #[test]
    fn a_mapped_argument_is_not_read_as_an_abstract_action_parameter() {
        agree(
            "a_mapped_argument_is_not_read_as_an_abstract_action_parameter",
            &["abs_mapped.tal", "model_mapped.tal"],
            "model_mapped.tal",
            &[
                ("main", "refinement", Actual::Holds),
                ("bad", "refinement", Actual::Counterexample),
            ],
            4,
        );
    }

    #[test]
    fn an_argument_is_not_read_as_a_local_of_any_binder_form() {
        let mut table = Vec::new();
        for (spec, values, steps) in [
            ("main", Actual::Holds, Actual::Counterexample),
            ("small", Actual::Counterexample, Actual::Holds),
        ] {
            for form in VALUE_FORMS {
                table.push((spec, form, values.clone()));
            }
            for form in STEP_FORMS {
                table.push((spec, form, steps.clone()));
            }
        }
        agree(
            "an_argument_is_not_read_as_a_local_of_any_binder_form",
            &["abs_forms.tal", "model_forms.tal"],
            "model_forms.tal",
            &table,
            4,
        );
    }

    #[test]
    fn an_instance_assume_reads_the_argument_and_not_its_own_binder() {
        agree(
            "an_instance_assume_reads_the_argument_and_not_its_own_binder",
            &["abs_assume.tal", "model_assume.tal"],
            "model_assume.tal",
            &[
                ("main", "at_most_one", Actual::Holds),
                ("small", "at_most_one", Actual::ToolError),
            ],
            3,
        );
    }

    #[test]
    fn the_fair_values_of_a_mapped_instance_read_the_argument() {
        agree(
            "the_fair_values_of_a_mapped_instance_read_the_argument",
            &["abs_fair.tal", "model_fair.tal"],
            "model_fair.tal",
            &[
                ("fair_up", "refinement", Actual::Holds),
                ("fair_up", "refinement_fairness", Actual::Holds),
                ("lazy", "refinement", Actual::Holds),
                ("lazy", "refinement_fairness", Actual::Counterexample),
            ],
            5,
        );
    }

    #[test]
    fn an_update_argument_is_not_read_as_a_local_that_shadows_a_parameter() {
        agree(
            "an_update_argument_is_not_read_as_a_local_that_shadows_a_parameter",
            &["abs_update_step.tal", "model_update_step.tal"],
            "model_update_step.tal",
            &[
                ("main", "refinement", Actual::Holds),
                ("bad", "refinement", Actual::Counterexample),
            ],
            4,
        );
    }

    #[test]
    fn a_generated_fair_value_binder_does_not_capture_the_argument() {
        agree(
            "a_generated_fair_value_binder_does_not_capture_the_argument",
            &["abs_fair_value.tal", "model_fair_value.tal"],
            "model_fair_value.tal",
            &[
                ("to_two", "refinement", Actual::Holds),
                ("to_two", "refinement_fairness", Actual::Holds),
                ("to_one", "refinement", Actual::Holds),
                ("to_one", "refinement_fairness", Actual::Counterexample),
            ],
            5,
        );
    }

    #[test]
    fn an_argument_is_not_read_as_a_local_of_a_nested_instance() {
        agree(
            "an_argument_is_not_read_as_a_local_of_a_nested_instance",
            &["abs_inner.tal", "abs_middle.tal", "model_nested.tal"],
            "model_nested.tal",
            &[
                ("main", "at_most_one", Actual::Counterexample),
                ("main", "at_most_two", Actual::Holds),
            ],
            4,
        );
    }

    #[test]
    fn an_argument_of_an_indexed_instance_keeps_the_index_and_its_names() {
        agree(
            "an_argument_of_an_indexed_instance_keeps_the_index_and_its_names",
            &["abs_cap.tal", "model_indexed.tal"],
            "model_indexed.tal",
            &[
                ("main", "first_at_most_one", Actual::Counterexample),
                ("main", "second_at_most_two", Actual::Counterexample),
                ("main", "second_at_most_three", Actual::Holds),
            ],
            5,
        );
    }
}
