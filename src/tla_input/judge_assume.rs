use super::Import;
use super::judge::{Outcome, Row, native_job};
use serde_json::Value;

pub(super) fn row(mut tlc: Outcome, report: &Value, import: &Import) -> Row {
    let mut native = native_job(report, "<structural>");
    tlc.states = None;
    native.states = None;
    if tlc.verdict == "violated" && native.verdict == "violated" {
        let tlc_line = tlc_line(&tlc.detail);
        let native_line = native_line(&native.detail, import);
        if tlc_line.is_none() || tlc_line != native_line {
            native.verdict = "violated (another ASSUME)".into();
        }
        tlc.detail = format!("ASSUME at line {}: {}", show(tlc_line), tlc.detail);
        native.detail = format!("ASSUME at line {}: {}", show(native_line), native.detail);
    }
    Row {
        job: "assumptions".into(),
        tlc,
        native,
    }
}

fn show(line: Option<usize>) -> String {
    line.map_or("unknown".into(), |line| line.to_string())
}

fn tlc_line(detail: &str) -> Option<usize> {
    let rest = detail.split("Assumption line ").nth(1)?;
    rest.split(',').next()?.trim().parse().ok()
}

fn native_line(detail: &str, import: &Import) -> Option<usize> {
    let marker = format!("{}:", import.file_name);
    let rest = detail.split(&marker).nth(1)?;
    let tal_line: usize = rest.split(':').next()?.trim().parse().ok()?;
    let name = import
        .text
        .lines()
        .take(tal_line)
        .filter_map(|line| line.strip_prefix("assume "))
        .filter_map(|line| line.split_whitespace().next())
        .last()?;
    import
        .origins
        .iter()
        .find(|(talia, _, _)| talia == name)
        .map(|(_, _, at)| at.line)
}
