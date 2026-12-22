use super::*;

macro_rules! agree {
    ($test:ident, $root:literal, $cfg:literal, [$(($job:literal, $verdict:literal, $states:expr)),+]) => {
        #[test]
        fn $test() {
            if !tlc_available(stringify!($test)) {
                return;
            }
            assert_equal(
                concat!("symtriv/", $root),
                concat!("symtriv/", $cfg, ".cfg"),
                &[$(($job, $verdict, $states)),+],
            );
        }
    };
}

agree!(
    symtriv_one_element_sets_agree_with_tlc,
    "SymOne",
    "SymOneSmall",
    [("Small", "holds", Some(4))]
);
agree!(
    symtriv_the_same_model_without_symmetry_agrees_with_tlc,
    "SymOne",
    "SymOneNoSym",
    [("Small", "holds", Some(4))]
);
agree!(
    symtriv_a_violated_invariant_agrees_with_tlc,
    "SymOne",
    "SymOneTwo",
    [("Two", "violated", None)]
);
agree!(
    symtriv_an_empty_set_agrees_with_tlc,
    "SymZero",
    "SymZero",
    [("Small", "holds", Some(4))]
);
