use super::*;

macro_rules! agree {
    ($test:ident, $root:literal, $cfg:literal, [$(($job:literal, $verdict:literal, $states:expr)),+]) => {
        #[test]
        fn $test() {
            if !tlc_available(stringify!($test)) {
                return;
            }
            assert_equal(
                concat!("stopproof/", $root),
                concat!("stopproof/", $cfg, ".cfg"),
                &[$(($job, $verdict, $states)),+],
            );
        }
    };
}

agree!(
    stop_proof_mod_key_holds_agrees_with_tlc,
    "ModKey",
    "ModKeyLow",
    [("Low", "holds", Some(5))]
);
agree!(
    stop_proof_mod_key_violated_agrees_with_tlc,
    "ModKey",
    "ModKeyFirst",
    [("First", "violated", None)]
);
agree!(
    stop_proof_prime_call_holds_agrees_with_tlc,
    "PrimeCall",
    "PrimeCallGrow",
    [("Some0", "holds", Some(27)), ("Grow", "holds", Some(27))]
);
agree!(
    stop_proof_prime_call_violated_agrees_with_tlc,
    "PrimeCall",
    "PrimeCallStay",
    [("Some0", "holds", Some(27)), ("Stay", "violated", None)]
);
agree!(
    stop_proof_set_shape_holds_agrees_with_tlc,
    "SetShape",
    "SetShapeSeen",
    [("Seen", "holds", Some(34))]
);
agree!(
    stop_proof_set_shape_violated_agrees_with_tlc,
    "SetShape",
    "SetShapeSmall",
    [("Small", "violated", None)]
);
agree!(
    stop_proof_set_fact_holds_agrees_with_tlc,
    "SetFact",
    "SetFactSeen",
    [("Seen", "holds", Some(9))]
);
agree!(
    stop_proof_set_fact_violated_agrees_with_tlc,
    "SetFact",
    "SetFactTwo",
    [("Two", "violated", None)]
);
agree!(
    stop_proof_min_witness_holds_agrees_with_tlc,
    "MinWit",
    "MinWitOk",
    [("Ok", "holds", Some(4))]
);
agree!(
    stop_proof_max_witness_violated_agrees_with_tlc,
    "MinWit",
    "MinWitTop",
    [("Top", "violated", None)]
);
