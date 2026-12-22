use std::collections::BTreeMap;

pub(super) fn render(run: &str, log: &str, known: &str) -> String {
    let mut used: BTreeMap<String, u64> = BTreeMap::new();
    let mut skipped: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut optional: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for line in log.lines() {
        let mut fields = line.splitn(3, '\t');
        let (Some(kind), Some(tool), Some(test)) = (fields.next(), fields.next(), fields.next())
        else {
            continue;
        };
        let names = match super::canonical(tool) {
            names if names.is_empty() => vec![tool.to_string()],
            names => names.into_iter().map(str::to_string).collect(),
        };
        for name in names {
            match kind {
                "used" => *used.entry(name).or_default() += 1,
                "skipped" => skipped.entry(name).or_default().push(test.to_string()),
                "found" => {}
                _ => optional.entry(name).or_default().push(test.to_string()),
            }
        }
    }
    let versions: BTreeMap<&str, &str> = known
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split('\t').collect();
            (fields.len() == 5 && fields[0] == "tool").then(|| (fields[1], fields[4]))
        })
        .collect();
    let mut tools: Vec<&String> = used
        .keys()
        .chain(skipped.keys())
        .chain(optional.keys())
        .collect();
    tools.sort();
    tools.dedup();
    let mut text = format!(
        "# The tools of test run {run}. Columns: tool, name, answers \"used\", \
         answers \"skipped\" (a test can ask more than once), path and version.\n"
    );
    for tool in tools {
        let count = |map: &BTreeMap<String, Vec<String>>| map.get(tool).map_or(0, Vec::len);
        let version = match versions.get(tool.as_str()) {
            Some(version) => (*version).to_string(),
            None if used.contains_key(tool) => probe(tool),
            None => "not found".into(),
        };
        text.push_str(&format!(
            "tool\t{tool}\t{}\t{}\t{version}\n",
            used.get(tool).copied().unwrap_or(0),
            count(&skipped) + count(&optional),
        ));
    }
    for (kind, map) in [("skipped", &skipped), ("optional-missing", &optional)] {
        for (tool, tests) in map {
            for test in tests {
                text.push_str(&format!("{kind}\t{tool}\t{test}\n"));
            }
        }
    }
    text
}

fn probe(tool: &str) -> String {
    let first_line = |output: std::io::Result<std::process::Output>| {
        output
            .ok()
            .map(|output| {
                let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
                text.push_str(&String::from_utf8_lossy(&output.stderr));
                text.lines().next().unwrap_or("").trim().to_string()
            })
            .unwrap_or_default()
    };
    let run = |path: &std::path::Path, argument: &str, tool: &str| {
        first_line(crate::observe::account::output(
            std::process::Command::new(path)
                .arg(argument)
                .current_dir(std::env::temp_dir()),
            tool,
        ))
    };
    let text = match tool {
        "Java" => crate::tooling::java_status()
            .map(|java| format!("{} (Java {})", java.path.display(), java.version)),
        "TLC" => {
            crate::trace::discover().map(|(_, jar)| format!("{} (sha256 verified)", jar.display()))
        }
        "Apalache" => crate::trace::discover_apalache()
            .map(|path| format!("{} ({})", path.display(), run(&path, "version", tool))),
        "Z3" => crate::symbolic::solver::configured_program().map(|path| match path {
            Some(path) => format!("{} ({})", path.display(), run(&path, "-version", tool)),
            None => format!("{} (linked)", crate::symbolic::solver::linked_version()),
        }),
        "Lean" => {
            let path = crate::certification::configured_lean();
            Ok(format!(
                "{} ({})",
                path.display(),
                run(&path, "--version", tool)
            ))
        }
        other => crate::tooling::find_executable(other)
            .map(|path| path.display().to_string())
            .ok_or_else(|| "not found".to_string()),
    };
    text.unwrap_or_else(|error| error)
        .replace(['\t', '\n'], " ")
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_summary_counts_by_tool_and_keeps_known_versions() {
        let log =
            "used\tJava/TLC\ta\nskipped\tZ3\tb\nused\tTLC jar\tc\noptional-missing\tnvim\td\n";
        let known = "tool\tJava\t1\t0\t/java (Java 17)\ntool\tTLC\t1\t0\t/tla2tools.jar (sha256 verified)\n";
        let text = super::render("r", log, known);
        let lines: Vec<&str> = text.lines().skip(1).collect();
        assert_eq!(
            lines,
            [
                "tool\tJava\t1\t0\t/java (Java 17)",
                "tool\tTLC\t2\t0\t/tla2tools.jar (sha256 verified)",
                "tool\tZ3\t0\t1\tnot found",
                "tool\tnvim\t0\t1\tnot found",
                "skipped\tZ3\tb",
                "optional-missing\tnvim\td",
            ]
        );
    }
}
