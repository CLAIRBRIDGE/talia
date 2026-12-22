use super::*;

#[derive(Clone, Debug)]
pub struct Row {
    pub job: String,
    pub tlc: Outcome,
    pub native: Outcome,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub verdict: String,
    pub states: Option<u64>,
    pub detail: String,
}

impl Row {
    pub fn why(&self) -> Option<&'static str> {
        if self.native.verdict == "error" && !errors::evaluation(&self.native.detail) {
            None
        } else if self.job == "<types>" {
            Some("the import's own type or range check fails on a reachable state")
        } else if self.native.verdict == "memory" {
            Some("native stopped at its memory limit")
        } else if self.native.verdict == "interrupt" {
            Some("native stopped at an interrupt")
        } else if self.native.verdict == "depth" {
            Some("native reached its recursion depth limit")
        } else if errors::measure(&self.native.detail)
            && !(self.tlc.verdict == "error" && errors::tlc_recursion(&self.tlc.detail))
        {
            None
        } else if self.tlc.verdict == "signal" {
            Some("TLC was ended by a signal")
        } else if self.tlc.detail.starts_with("no judge") {
            Some("TLC could not run: no judge")
        } else if self.tlc.verdict == "timeout" || self.native.verdict == "timeout" {
            Some("a tool ran out of time")
        } else if self.tlc.verdict != "error" {
            None
        } else if self.native.verdict == "error" {
            Some("both tools stopped with an error")
        } else if [
            "TLC can't handle a number this big",
            "Overflow when computing",
            "NumberFormatException",
            "For input string",
        ]
        .iter()
        .any(|text| self.tlc.detail.contains(text))
            && self.native.detail.contains(native::OUTSIDE_TLC_RANGE)
        {
            Some("TLC reached an integer limit; native warned of a value outside TLC's range")
        } else if super::super::judge_tlc::memory_report(&self.tlc.detail) {
            Some("TLC ran out of memory (OutOfMemoryError)")
        } else {
            None
        }
    }

    pub fn judged(&self) -> bool {
        self.job == "<types>" || self.why().is_none()
    }

    pub fn different(&self) -> bool {
        self.judged() && !self.equal()
    }

    pub fn json(&self) -> Value {
        let mut row = json!({
            "job": self.job,
            "equal": self.equal(),
            "judged": self.judged(),
            "different": self.different(),
            "why": self.why(),
            "tlc": {"verdict": self.tlc.verdict, "states": self.tlc.states, "detail": self.tlc.detail},
            "native": {"verdict": self.native.verdict, "states": self.native.states, "detail": self.native.detail},
        });
        if self.tlc.verdict == "error" && self.native.verdict == "error" {
            let tlc = errors::tlc_place(&self.tlc.detail);
            let native = errors::native_place(&self.native.detail);
            row["places"] = json!(if tlc.is_null() || native.is_null() {
                "unknown"
            } else if tlc == native {
                "equal"
            } else {
                "differ"
            });
            row["tlc_place"] = tlc;
            row["native_place"] = native;
        }
        row
    }

    pub fn equal(&self) -> bool {
        self.job != "<types>"
            && self.tlc.verdict == self.native.verdict
            && !matches!(
                self.tlc.verdict.as_str(),
                "timeout" | "error" | "memory" | "interrupt" | "depth" | "signal"
            )
            && (self.tlc.verdict != "holds" || self.tlc.states == self.native.states)
    }
}

pub struct Judgement {
    pub rows: Vec<Row>,
    pub judge: &'static str,
    pub warnings: Vec<crate::tla_input::Warning>,
}

pub const RELEASED: &str = "TLC 1.7.4";
pub const PINNED: &str = "the pinned 1.8 build";
pub(super) const TEST_RUNNER: &str = "a test runner (not TLC)";

pub(super) fn judge_label(judge: &'static str) -> &'static str {
    if crate::test_hook!(os "JUDGE_RUNNER").is_some() {
        TEST_RUNNER
    } else {
        judge
    }
}

impl Judgement {
    pub fn equal(&self) -> bool {
        self.judge != TEST_RUNNER && !self.rows.is_empty() && self.rows.iter().all(Row::equal)
    }

    pub fn judged(&self) -> bool {
        self.judge != TEST_RUNNER && self.rows.iter().all(Row::judged)
    }

    pub fn different(&self) -> bool {
        self.rows.iter().any(Row::different)
    }

    pub fn exit_code(&self) -> i32 {
        if self.equal() { 0 } else { 1 }
    }

    pub fn json(&self, tla: &Path) -> Value {
        json!({
            "spec": tla.display().to_string(),
            "equal": self.equal(),
            "judged": self.judged(),
            "different": self.different(),
            "judge": self.judge,
            "warnings": self.warnings.iter().map(crate::tla_input::Warning::json).collect::<Vec<_>>(),
            "rows": self.rows.iter().map(Row::json).collect::<Vec<_>>(),
        })
    }

    pub fn text(&self, tla: &Path) -> String {
        let mut out = String::new();
        for warning in &self.warnings {
            out.push_str(&warning.text());
            out.push('\n');
        }
        out.push_str(&format!(
            "{}: {} on the original against native on the import\n",
            tla.display(),
            self.judge
        ));
        let cell = |outcome: &Outcome| match outcome.states {
            Some(states) => format!("{} {states}", outcome.verdict),
            None => outcome.verdict.clone(),
        };
        for row in &self.rows {
            out.push_str(&format!(
                "  {:<28} TLC {:<20} native {:<20} {}\n",
                row.job,
                cell(&row.tlc),
                cell(&row.native),
                if !row.judged() {
                    "not judged"
                } else if row.equal() {
                    "equal"
                } else {
                    "DIFFERENT"
                }
            ));
            if let Some(why) = row.why() {
                out.push_str(&format!("      why: {why}\n"));
            }
            for detail in [&row.tlc.detail, &row.native.detail] {
                if !detail.is_empty() && !row.equal() {
                    out.push_str(&format!(
                        "      {}\n",
                        detail.lines().next().unwrap_or_default()
                    ));
                }
            }
        }
        out.push_str(if self.judge == TEST_RUNNER {
            "result: not judged (a test runner replaced the tools)\n"
        } else if self.different() {
            "result: DIFFERENT\n"
        } else if !self.judged() {
            "result: not judged\n"
        } else if self.equal() {
            "result: equal\n"
        } else {
            "result: DIFFERENT\n"
        });
        out
    }
}
