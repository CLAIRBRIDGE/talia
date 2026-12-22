use talia::certification::results;

#[derive(Clone, Debug)]
pub(super) enum Answer {
    Accepted,
    Rejected(String),
    NotChecked(Option<String>, String),
    Error(String),
}

pub(super) struct Claim {
    pub(super) ordinal: usize,
    pub(super) path: Vec<usize>,
    pub(super) property: String,
    pub(super) spec: String,
    pub(super) scenario: String,
    pub(super) actual: String,
    pub(super) engine: String,
}

pub(super) fn claims_of(json: &str) -> Result<Vec<Claim>, String> {
    fn walk(jobs: &[serde_json::Value], prefix: &[usize], next: &mut usize, out: &mut Vec<Claim>) {
        for (at, job) in jobs.iter().enumerate() {
            let mut path = prefix.to_vec();
            path.push(at);
            let text = |key: &str| job[key].as_str().unwrap_or("").to_string();
            let actual = text("actual");
            if !job["trace"].is_null()
                && ["Counterexample", "Witness", "Deadlock", "NotInductive"]
                    .contains(&actual.as_str())
            {
                out.push(Claim {
                    ordinal: *next,
                    path: path.clone(),
                    property: text("property"),
                    spec: text("spec"),
                    scenario: text("scenario"),
                    actual,
                    engine: text("engine"),
                });
            }
            *next += 1;
            if let Some(inner) = job["index_results"].as_array() {
                walk(inner, &path, next, out);
            }
        }
    }
    let report: serde_json::Value = serde_json::from_str(json)
        .map_err(|error| format!("talia cannot read its own report: {error}"))?;
    let jobs = report["jobs"].as_array().cloned().unwrap_or_default();
    let mut out = Vec::new();
    walk(&jobs, &[], &mut 0, &mut out);
    Ok(out)
}

pub(super) fn answers(
    ran: &results::Ran,
    claims: &[Claim],
    timeout: u64,
) -> Result<Vec<Answer>, String> {
    if ran.timed_out {
        return Err(format!(
            "the checker talia-ref did not end within --timeout {timeout} s; give a larger --timeout"
        ));
    }
    let text = std::str::from_utf8(&ran.stdout)
        .map_err(|_| format!("the output of talia-ref is not text ({})", ran.end()))?;
    let mut lines = text.lines();
    let format = format!("format\t{}\t{}", results::FORMAT, results::FORMAT_VERSION);
    if lines.next() != Some(format.as_str()) {
        return Err(format!(
            "the output of talia-ref has no line {:?} ({})",
            format.replace('\t', " "),
            ran.end()
        ));
    }
    let mut got: Vec<Option<Answer>> = vec![None; claims.len()];
    for line in lines {
        let fields: Vec<&str> = line.split('\t').collect();
        match fields.as_slice() {
            ["report", "unbound", why] => {
                return Err(format!(
                    "{UNBOUND}the checker read other model files than talia: {why}"
                ));
            }
            ["report", "rejected", why] => {
                return Err(format!(
                    "Talia fault: the checker cannot read the report that talia wrote: {why}. Please report this fault of Talia, with the model."
                ));
            }
            ["trace", ordinal, property, actual, engine, rest @ ..] => {
                let at = ordinal
                    .parse::<usize>()
                    .ok()
                    .and_then(|ordinal| claims.iter().position(|c| c.ordinal == ordinal));
                let Some(at) = at.filter(|&at| {
                    let claim = &claims[at];
                    claim.property == *property
                        && claim.actual == *actual
                        && claim.engine == *engine
                }) else {
                    return Err(format!(
                        "the checker answered for a claim that talia did not make: {:?}",
                        line.replace('\t', " ")
                    ));
                };
                if got[at].is_some() {
                    return Err(format!(
                        "the checker answered twice for the claim {ordinal}"
                    ));
                }
                got[at] = Some(match rest {
                    ["accepted"] => Answer::Accepted,
                    ["rejected", why] => Answer::Rejected(why.to_string()),
                    ["out", class, why] => {
                        Answer::NotChecked(Some(class.to_string()), why.to_string())
                    }
                    ["error", why] => Answer::Error(why.to_string()),
                    _ => {
                        return Err(format!(
                            "a line of talia-ref is not of the format: {:?}",
                            line.replace('\t', " ")
                        ));
                    }
                });
            }
            _ => {
                return Err(format!(
                    "a line of talia-ref is not of the format: {:?}",
                    line.replace('\t', " ")
                ));
            }
        }
    }
    if ran.code != Some(0) {
        return Err(format!("talia-ref failed ({})", ran.end()));
    }
    Ok(got
        .into_iter()
        .map(|answer| {
            answer.unwrap_or_else(|| {
                Answer::Error("the checker gave no answer for this trace".into())
            })
        })
        .collect())
}

pub(super) const UNBOUND: &str = "not bound: ";
