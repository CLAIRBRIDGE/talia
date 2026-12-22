use super::closure::{accepts, refuses};
use super::*;

fn instance_reason(module: &str, variables: &str) -> String {
    format!(
        "ENABLED inside the instanced module {module}, whose variables {variables} are substituted: TLC lets the primed variables of {module} take any value there; this translation does not reproduce it"
    )
}

#[test]
fn enabled_instance_alias_is_refused() {
    refuses(
        "EnabledInstAlias",
        &[
            "EnabledInstAbs.tla:5:9:",
            &instance_reason("EnabledInstAbs", "a, b"),
        ],
    );
}

#[test]
fn enabled_instance_paths_are_refused() {
    for spec in ["EnabledInstPlain", "EnabledInstLocal", "EnabledInstNested"] {
        refuses(
            spec,
            &[
                "EnabledInstAbs.tla:5:9:",
                &instance_reason("EnabledInstAbs", "a, b"),
            ],
        );
    }
}

#[test]
fn enabled_instance_rename_is_refused() {
    refuses(
        "EnabledInstRename",
        &[
            "EnabledInstAbs.tla:5:9:",
            &instance_reason("EnabledInstAbs", "a"),
        ],
    );
}

#[test]
fn enabled_instance_identity_aliases_are_refused() {
    for spec in ["EnabledInstAliasNames", "EnabledInstAliasNested"] {
        refuses(
            spec,
            &[
                "EnabledInstAbs.tla:5:9:",
                &instance_reason("EnabledInstAbs", "a, b"),
            ],
        );
    }
}

#[test]
fn enabled_instance_identity_agrees() {
    for spec in [
        "EnabledInstIdentity",
        "EnabledInstImplicit",
        "EnabledInstIdentityNested",
    ] {
        accepts(spec, "enabled ");
        if tlc_available(spec) {
            assert_equal(spec, &format!("{spec}.cfg"), &[("Inv", "holds", Some(2))]);
        }
    }
}

#[test]
fn enabled_instance_extended_identity_agrees() {
    accepts("EnabledInstExtendedIdentity", "enabled a");
    if tlc_available("enabled_instance_extended_identity_agrees") {
        assert_equal(
            "EnabledInstExtendedIdentity",
            "EnabledInstExtendedIdentity.cfg",
            &[("Good", "holds", Some(2))],
        );
    }
}

#[test]
fn enabled_outer_instance_action_agrees() {
    accepts("EnabledInstOuter", "!(enabled abs_a");
    if tlc_available("enabled_outer_instance_action_agrees") {
        assert_equal(
            "EnabledInstOuter",
            "EnabledInstOuter.cfg",
            &[("Inv", "holds", Some(2))],
        );
    }
}

#[test]
fn enabled_instance_fairness_is_refused() {
    for spec in ["EnabledInstWeak", "EnabledInstStrong"] {
        let module = format!("{spec}Abs");
        refuses(
            spec,
            &[
                &format!("{module}.tla:5:9:"),
                &instance_reason(&module, "a, b"),
            ],
        );
    }
}

#[test]
fn enabled_instance_angle_is_refused() {
    refuses(
        "EnabledInstAngle",
        &[
            "EnabledInstAngleAbs.tla:5:9:",
            &instance_reason("EnabledInstAngleAbs", "a, b"),
        ],
    );
}

#[test]
fn select_seq_casts_are_checked_before_expansion() {
    refuses(
        "CastSelectUnknown",
        &["CastSelectUnknown.tla:7:36:", "unknown type Missing"],
    );
    refuses(
        "CastSelectKind",
        &[
            "CastSelectKind.tla:7:36:",
            "a cast on an operator argument of SelectSeq cannot describe a value",
        ],
    );
}

#[test]
fn unused_measures_are_checked() {
    refuses(
        "MeasureUnusedBool",
        &[
            "MeasureUnusedBool.types:1:14:",
            "the decreases measure of F must be an integer",
        ],
    );
    refuses(
        "MeasureUnusedName",
        &[
            "MeasureUnusedName.types:1:14:",
            "the decreases measure of F must be an integer",
            "unknown name Missing",
        ],
    );
    for spec in ["MeasureNonRecursive", "MeasureDeclaredNonRecursive"] {
        refuses(
            spec,
            &[
                &format!("{spec}.types:1:14:"),
                "a decreases measure on the non-recursive operator F",
            ],
        );
    }
}

#[test]
fn reached_nonrecursive_measures_are_refused() {
    for spec in ["MeasureNonRecursive", "MeasureDeclaredNonRecursive"] {
        let out = new_folder(spec);
        let output = talia(&[
            "import",
            fixture(&format!("{spec}.tla")).to_str().unwrap(),
            "--cfg",
            fixture(&format!("{spec}Reached.cfg")).to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
        ]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{stderr}");
        assert!(stderr.contains(&format!("{spec}.types:1:14:")), "{stderr}");
        assert!(
            stderr.contains("a decreases measure on the non-recursive operator F"),
            "{stderr}"
        );
        assert!(!out.exists(), "a refused import wrote {}", out.display());
    }
}

#[test]
fn unused_valid_measure_agrees() {
    accepts("MeasureUnusedValid", "state x: Int");
    if tlc_available("unused_valid_measure_agrees") {
        assert_equal(
            "MeasureUnusedValid",
            "MeasureUnusedValid.cfg",
            &[("Inv", "holds", Some(1))],
        );
    }
}

#[test]
fn nested_cast_conflict_is_distinguished() {
    refuses(
        "CastNestedConflictGate",
        &[
            "CastNestedConflictGate.tla:5:19:",
            "does not fit the cast Bool",
        ],
    );
}

#[test]
fn init_cast_depth_is_distinguished() {
    refuses(
        "CastInitDepthGate",
        &[
            "CastInitDepthGate.tla:3:948:",
            "a cast cannot convert the assignment target in a recursive Init",
        ],
    );
}

#[test]
fn instance_cast_detection_arms_are_distinguished() {
    for (spec, place) in [
        ("CastInstAssumeGate", "CastInstAssumeGateBase.tla:2:19:"),
        (
            "CastInstStandaloneGate",
            "CastInstStandaloneGateBase.tla:2:58:",
        ),
    ] {
        refuses(
            spec,
            &[
                place,
                "a @talia annotation in a module instanced with a name",
                "not supported for this INSTANCE",
            ],
        );
    }
}
