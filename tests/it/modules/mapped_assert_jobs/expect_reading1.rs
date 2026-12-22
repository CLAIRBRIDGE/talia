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
        "example" | "check_list" | "property_flag" | "expect_holds" | "one_value_breaks"
        | "helper_action" => fails("c.not_two", "up", "c.go(2)"),
        "identity" => Expect::Jobs {
            exit: 1,
            jobs: vec![fits_on_any_step("c.not_two", "c.go(2)")],
        },
        "identity_plain" | "require_after_assert_plain" | "state_unchanged_plain" => Expect::Jobs {
            exit: 1,
            jobs: vec![job("c.not_two", "Counterexample")],
        },
        "one_value_keeps" | "every_value_keeps" | "require_fails" | "require_after_assert" => {
            holds("c.not_two")
        }
        "no_parameters" | "inner_choose" => fails("c.not_two", "up", "c.go"),
        "indexed" => fails("cs[1].not_two", "up(1)", "cs[1].go(2)"),
        "nested" => fails("o.c.not_two", "o.up", "o.c.go(2)"),
        "nested_indexed" => fails("os[1].c.not_two", "os[1].up", "os[1].c.go(2)"),
        "mapped_values_unchanged" => Expect::Jobs {
            exit: 1,
            jobs: vec![fits_on_any_step("c.not_two", "c.stay(2)")],
        },
        "state_unchanged" => Expect::Jobs {
            exit: 1,
            jobs: vec![fits_on_any_step("c.not_two", "c.stay(2)")],
        },
        "refines" => Expect::Jobs {
            exit: 1,
            jobs: vec![job("c", "Holds"), broken("c.not_two", "up", "c.go(2)")],
        },
        "expect_counterexample" => Expect::Jobs {
            exit: 0,
            jobs: vec![broken("c.not_two", "up", "c.go(2)")],
        },
        "unknown_name" => Expect::Error {
            exit: 2,
            text: UNKNOWN_NAME,
        },
        "unknown_name_plain" => Expect::Error {
            exit: 2,
            text: UNKNOWN_NAME_PLAIN,
        },
        "narrow_step" => match domain {
            Domain::ParameterValues => fails("c.not_two", "up", "c.go(2)"),
            Domain::StepCalls => holds("c.not_two"),
        },
        "unbounded_parameter" => match domain {
            Domain::ParameterValues => Expect::Error {
                exit: 2,
                text: NO_FINITE_SET,
            },
            Domain::StepCalls => fails("c.not_two", "up", "c.go(2)"),
        },
        "require_after_bound" => fails("c.not_two", "up", "c.go(2)"),
        "next_fixes_keeps" | "stutter_not_generated" => holds("c.not_two"),
        "next_fixes_breaks" => fails("c.not_two", "up", "c.go(1)"),
        "step_helper_choose" => fails("c.not_two", "up", "c.relay(2), k = 2"),
        "step_state_domain_breaks" => fails("c.not_two", "up", "c.go(2)"),
        "step_calls_one" | "step_state_domain_keeps" | "pub_not_called" => match domain {
            Domain::ParameterValues => fails("c.not_two", "up", "c.go(2)"),
            Domain::StepCalls => holds("c.not_two"),
        },
        "plain_and_mapped_a" => Expect::Jobs {
            exit: 1,
            jobs: vec![
                broken("c.not_two", "up", "c.go(2)"),
                job("x_small", "Holds"),
            ],
        },
        "plain_and_mapped_b" => Expect::Jobs {
            exit: 1,
            jobs: vec![job("c.not_two", "Holds"), job("x_one", "Counterexample")],
        },
        "identity_fewer_calls" => Expect::Jobs {
            exit: 1,
            jobs: vec![fits_on_any_step("c.not_two", "c.go(2)")],
        },
        "identity_fewer_calls_plain" => holds("c.not_two"),
        "inner_plain" | "inner_plain_other" => Expect::Jobs {
            exit: 1,
            jobs: vec![fits_on_any_step("c.d.not_two", "c.d.go(2)")],
        },
        "inner_indexed" => Expect::Jobs {
            exit: 1,
            jobs: vec![fits_on_any_step("c.ds[1].not_two", "c.ds[1].go(2)")],
        },
        "outer_plain" => Expect::Jobs {
            exit: 1,
            jobs: vec![fits_on_any_step("o.c.d.not_two", "o.c.d.go(2)")],
        },
        "argument_expression" => fails("c.not_two", "up", "c.go(2)"),
        "mapped_in_mapped" | "mapped_in_mapped_middle_still" => {
            fails("c.e.not_two", "main.up", "c.e.go(2)")
        }
        "mapped_in_mapped_holds" => holds("c.e.not_two"),
        "helper_inner_binder_holds" | "helper_pattern_binder_holds" => holds("c.not_two"),
        "helper_pattern_binder" => fails("c.not_two", "up", "c.relay(1)"),
        "three_levels" => fails("c.e.f.not_two", "step", "c.e.f.go(2)"),
        "plain_mapped_mapped" => Expect::Jobs {
            exit: 1,
            jobs: vec![
                job("o.c.mid_ok", "Holds"),
                broken("o.c.e.not_two", "step", "o.c.e.go(2)"),
            ],
        },
        "helper_inner_binder" => fails("c.not_two", "up", "c.relay(1), k = 1"),
        "indexed_mapped_in_mapped" => fails("cs[1].e.not_two", "main.up(1)", "cs[1].e.go(2)"),
        "indexed_mapped_holds_plain" => Expect::Jobs {
            exit: 1,
            jobs: vec![fits_on_any_step("cs[1].d.not_two", "cs[1].d.go(2)")],
        },
        "indexed_mapped_holds_indexed" => Expect::Jobs {
            exit: 1,
            jobs: vec![fits_on_any_step("cs[1].ds[1].not_two", "cs[1].ds[1].go(2)")],
        },
        "plain_holds_indexed_mapped" => Expect::Jobs {
            exit: 1,
            jobs: vec![fits_on_any_step("o.cs[1].d.not_two", "o.cs[1].d.go(2)")],
        },
        other => panic!("no expected result for {other}"),
    }
}

fn fits_on_any_step(property: &'static str, fits: &'static str) -> super::Job {
    super::Job {
        step: None,
        ..broken(property, "", fits)
    }
}
