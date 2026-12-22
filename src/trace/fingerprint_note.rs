use super::*;

pub fn polyval_blocks(bytes: u64) -> u64 {
    bytes.div_ceil(16) + 1
}

pub fn collision_bound_blocks(states: u64, blocks: u64) -> f64 {
    let pairs = u128::from(states) * u128::from(states.saturating_sub(1)) / 2;
    let Some(numerator) = pairs.checked_mul(u128::from(blocks)) else {
        return 1.0;
    };
    let mut rounded = numerator as f64;
    if (rounded as u128) < numerator {
        rounded = rounded.next_up();
    }
    rounded / 2f64.powi(128)
}

pub fn collision_bound(states: u64, max_state_bytes: u64) -> f64 {
    collision_bound_blocks(states, polyval_blocks(max_state_bytes))
}

pub fn readable_bound(p: f64) -> String {
    if p <= 0.0 {
        return "0".into();
    }
    if p >= 1e-3 {
        return format!("at most {:.3}", (p * 1000.0).ceil() / 1000.0);
    }
    let text = format!("{p:e}");
    let (mantissa, exponent) = text.split_once('e').expect("exponent form");
    let mut mantissa = mantissa.parse::<f64>().expect("mantissa").ceil() as u32;
    let mut exponent = exponent.parse::<i32>().expect("exponent");
    if mantissa == 10 {
        mantissa = 1;
        exponent += 1;
    }
    format!("at most {mantissa} in 10^{}", -exponent)
}

pub(super) const REFERENCE_SCOPE: &str = "fixed_seen_keys_with_observed_dimensions";

#[derive(Clone, Copy, Default)]
pub(crate) struct FingerprintReference {
    pub states: u64,
    pub max_state_bytes: u64,
    pub field_blocks: u64,
    pub incomplete: bool,
    pub classification: bool,
}

impl FingerprintReference {
    pub(super) fn algorithm(self) -> &'static str {
        if self.field_blocks == 0 {
            "polyval_bytes"
        } else {
            "polyval_fields"
        }
    }

    pub(super) fn blocks(self) -> u64 {
        if self.field_blocks == 0 {
            polyval_blocks(self.max_state_bytes)
        } else {
            self.field_blocks
        }
    }

    pub(super) fn bound(self) -> f64 {
        if self.field_blocks == 0 {
            collision_bound(self.states, self.max_state_bytes)
        } else {
            collision_bound_blocks(self.states, self.blocks())
        }
    }

    pub(super) fn uncovered(self) -> impl Iterator<Item = &'static str> {
        [
            Some("first_divergence"),
            Some("replay"),
            self.classification.then_some("classification"),
            self.incomplete.then_some("incomplete_search"),
        ]
        .into_iter()
        .flatten()
    }

    pub(crate) fn warning(self, source: Span) -> Warning {
        let keys = if self.field_blocks == 0 {
            "one uniform POLYVAL key"
        } else {
            "two independent uniform POLYVAL keys"
        };
        let classification = if self.classification {
            "\nThe calculation does not cover the raw fingerprint cache for state constraints."
        } else {
            ""
        };
        let incomplete = if self.incomplete {
            "\nThe search did not finish; the observed rows and lengths do not cover all candidates."
        } else {
            ""
        };
        Warning {
            kind: WarningKind::FingerprintCollision,
            message: format!(
                "fingerprint mode: observed-size reference calculation {} \
                 ({} stored rows including stopped rows; longest observed seen key: {} bytes; \
                 {} POLYVAL blocks per pair)\n\
                 This calculation applies only to a fixed, key-independent set of distinct seen \
                 keys within these dimensions, with {keys}. Talia uses fixed public keys.\n\
                 A collision can hide a candidate before it is stored. This number does not bound \
                 the chance that this run missed a state or returned a wrong verdict or trace.\n\
                 Raw replay comparisons, including the 64-bit spill check when used, are not \
                 covered.{classification}{incomplete} --exact compares full states",
                readable_bound(self.bound()),
                self.states,
                self.max_state_bytes,
                self.blocks(),
            ),
            source,
            value: Some(Value::Tuple(vec![
                Value::Int(self.states.to_string()),
                Value::Int(self.max_state_bytes.to_string()),
                Value::Int(self.field_blocks.to_string()),
                Value::Bool(self.incomplete),
                Value::Bool(self.classification),
            ])),
            places: Vec::new(),
            trace: None,
        }
    }
}

pub(super) fn fingerprint_reference(warning: &Warning) -> Option<FingerprintReference> {
    let (WarningKind::FingerprintCollision, Some(Value::Tuple(values))) =
        (&warning.kind, &warning.value)
    else {
        return None;
    };
    let [
        Value::Int(states),
        Value::Int(bytes),
        Value::Int(blocks),
        Value::Bool(incomplete),
        Value::Bool(classification),
    ] = values.as_slice()
    else {
        return None;
    };
    Some(FingerprintReference {
        states: states.parse().ok()?,
        max_state_bytes: bytes.parse().ok()?,
        field_blocks: blocks.parse().ok()?,
        incomplete: *incomplete,
        classification: *classification,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn source() -> Span {
        Span {
            file: "model.tal".into(),
            line: 1,
            column: 1,
            start: 0,
            end: 0,
            node: None,
        }
    }

    #[test]
    fn the_collision_bound_is_pairs_times_blocks_over_2_to_the_128() {
        assert_eq!(collision_bound(0, 0), 0.0);
        assert_eq!(collision_bound(1, 500), 0.0);
        assert_eq!([0, 1, 16, 17, 133].map(polyval_blocks), [1, 2, 2, 3, 10]);
        let medium = collision_bound(17_220_672, 133);
        assert!((medium / 4.35743e-24 - 1.0).abs() < 1e-5);
        assert_eq!(readable_bound(medium), "at most 5 in 10^24");
        let large = collision_bound(2_000_000_000, 1000);
        assert!((large / 3.76158e-19 - 1.0).abs() < 1e-5);
        assert_eq!(readable_bound(large), "at most 4 in 10^19");
        assert_eq!(collision_bound(u64::MAX, u64::MAX / 2), 1.0);
        assert_eq!(readable_bound(0.0), "0");
        assert_eq!(readable_bound(4.0e-25), "at most 4 in 10^25");
        assert_eq!(readable_bound(4.01e-25), "at most 5 in 10^25");
        assert_eq!(readable_bound(9.6e-21), "at most 1 in 10^20");
        assert_eq!(readable_bound(0.0123), "at most 0.013");
    }

    #[test]
    fn the_warning_names_polyval_and_the_exact_flag_and_holds_the_counts() {
        let warning = FingerprintReference {
            states: 17_220_672,
            max_state_bytes: 133,
            ..Default::default()
        }
        .warning(source());
        let json = serde_json::to_value(&warning).unwrap();
        assert_eq!(json["states"], 17_220_672);
        assert_eq!(json["max_state_bytes"], 133);
        assert_eq!(json["polyval_blocks"], 10);
        assert_eq!(json["fingerprint_algorithm"], "polyval_bytes");
        assert_eq!(json["reference_scope"], REFERENCE_SCOPE);
        assert!((json["reference_bound"].as_f64().unwrap() / 4.35743e-24 - 1.0).abs() < 1e-5);
        assert!(json.get("probability").is_none());
        assert!(json.get("value").is_none());
        assert!(warning.message.contains("one uniform POLYVAL key"));
        assert!(warning.message.ends_with("--exact compares full states"));
    }

    #[test]
    fn one_observed_row_does_not_clear_uncovered_risk() {
        for field_blocks in [0, 9] {
            let warning = FingerprintReference {
                states: 1,
                max_state_bytes: 32,
                field_blocks,
                incomplete: true,
                classification: field_blocks != 0,
            }
            .warning(source());
            let json = serde_json::to_value(&warning).unwrap();
            assert_eq!(json["reference_bound"].as_f64(), Some(0.0));
            let mut risks = vec!["first_divergence", "replay"];
            if field_blocks != 0 {
                risks.push("classification");
            }
            risks.push("incomplete_search");
            assert_eq!(json["uncovered_risks"], serde_json::json!(risks));
            assert!(warning.message.contains("does not bound"));
            assert!(warning.message.contains("did not finish"));
        }
    }
}
