use super::{Domain, Expect, broken, job};

const UNKNOWN_NAME: &str = "main.tal:21:19: instance c has no name nothing";
const UNKNOWN_NAME_PLAIN: &str = "main.tal:12:19: instance c has no name nothing";
const NO_FINITE_SET: &str = "::c]:5:15: the assert c.not_two needs each value of k for which a step fits go, and Talia finds no finite set for k: Int; give k a finite type, such as an enum, or add require k in S before the assert, such as require k in 1..2";

pub(super) fn expected(case: &str, domain: Domain) -> Expect {
    let fails = |property, step, fits| Expect::Jobs {
        exit: 1,
        jobs: vec![broken(property, step, fits)],
    };
    let holds = |property| Expect::Jobs {
        exit: 0,
        jobs: vec![job(property, "Holds")],
    };
    match case {
        "example"
        | "check_list"
        | "property_flag"
        | "identity"
        | "one_value_keeps"
        | "every_value_keeps"
        | "require_fails"
        | "require_after_assert"
        | "inner_choose"
        | "mapped_values_unchanged"
        | "state_unchanged"
        | "helper_action"
        | "narrow_step" => holds("c.not_two"),
        "expect_holds" => holds("c.not_two"),
        "identity_plain" | "require_after_assert_plain" | "state_unchanged_plain" => Expect::Jobs {
            exit: 1,
            jobs: vec![job("c.not_two", "Counterexample")],
        },
        "one_value_breaks" => fails("c.not_two", "up", "c.go(2)"),
        "no_parameters" => fails("c.not_two", "up", "c.go"),
        "indexed" => holds("cs.not_two"),
        "nested" => holds("o.c.not_two"),
        "nested_indexed" => holds("os.c.not_two"),
        "refines" => Expect::Jobs {
            exit: 0,
            jobs: vec![job("c", "Holds"), job("c.not_two", "Holds")],
        },
        "expect_counterexample" => Expect::Jobs {
            exit: 1,
            jobs: vec![job("c.not_two", "Holds")],
        },
        "unknown_name" => Expect::Error {
            exit: 2,
            text: UNKNOWN_NAME,
        },
        "unknown_name_plain" => Expect::Error {
            exit: 2,
            text: UNKNOWN_NAME_PLAIN,
        },
        "unbounded_parameter" => match domain {
            Domain::ParameterValues => Expect::Error {
                exit: 2,
                text: NO_FINITE_SET,
            },
            Domain::StepCalls => holds("c.not_two"),
        },
        "require_after_bound" | "next_fixes_keeps" | "stutter_not_generated" => holds("c.not_two"),
        "next_fixes_breaks" => fails("c.not_two", "up", "c.go(1)"),
        "step_calls_one"
        | "step_helper_choose"
        | "step_state_domain_breaks"
        | "step_state_domain_keeps"
        | "pub_not_called" => holds("c.not_two"),
        "plain_and_mapped_a" => Expect::Jobs {
            exit: 0,
            jobs: vec![job("c.not_two", "Holds"), job("x_small", "Holds")],
        },
        "plain_and_mapped_b" => Expect::Jobs {
            exit: 1,
            jobs: vec![job("c.not_two", "Holds"), job("x_one", "Counterexample")],
        },
        "identity_fewer_calls" | "identity_fewer_calls_plain" => holds("c.not_two"),
        "inner_plain" | "inner_plain_other" => holds("c.d.not_two"),
        "inner_indexed" => holds("c.ds.not_two"),
        "outer_plain" => holds("o.c.d.not_two"),
        "argument_expression" => holds("c.not_two"),
        "mapped_in_mapped" | "mapped_in_mapped_middle_still" | "mapped_in_mapped_holds" => {
            holds("c.e.not_two")
        }
        "indexed_mapped_in_mapped" => holds("cs.e.not_two"),
        "helper_inner_binder_holds" | "helper_pattern_binder_holds" => holds("c.not_two"),
        "helper_pattern_binder" => Expect::Jobs {
            exit: 1,
            jobs: vec![job("c.not_two", "Counterexample")],
        },
        "three_levels" => holds("c.e.f.not_two"),
        "plain_mapped_mapped" => Expect::Jobs {
            exit: 0,
            jobs: vec![job("o.c.mid_ok", "Holds"), job("o.c.e.not_two", "Holds")],
        },
        "helper_inner_binder" => Expect::Jobs {
            exit: 1,
            jobs: vec![job("c.not_two", "Counterexample")],
        },
        "indexed_mapped_holds_plain" => holds("cs.d.not_two"),
        "indexed_mapped_holds_indexed" => holds("cs.ds.not_two"),
        "plain_holds_indexed_mapped" => holds("o.cs.d.not_two"),
        other => panic!("no expected result for {other}"),
    }
}
