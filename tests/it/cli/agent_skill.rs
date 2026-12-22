use std::process::{Command, Output};

const FOLDER: &str = "skills/talia";
const IMPORT_FOLDER: &str = "skills/talia-import";

const RESULTS: [(&str, &str, &str); 4] = [
    ("main", "refunds_only_cancelled", "Holds"),
    ("main", "something_ships", "Witness"),
    ("main", "paid_orders_leave_paid", "Counterexample"),
    ("warehouse_works", "paid_orders_leave_paid", "Holds"),
];

const LIBRARY_RESULTS: [(&str, &str, &str); 7] = [
    ("main", "copies_add_up", "Holds"),
    ("main", "holder_does_not_wait", "Holds"),
    ("main", "waiting_gets_copy", "Counterexample"),
    ("main", "full_with_waiter", "Witness"),
    ("two", "waiting_gets_copy", "Holds"),
    ("two", "full_with_waiter", "Unreachable"),
    ("holders_return", "waiting_gets_copy", "Holds"),
];

const IMPORT_RESULTS: [(&str, &str, &str); 3] = [
    (
        "span",
        "Deadlock",
        "✗ span: no failure in 7 states, but the deadlock blocks a pass",
    ),
    ("small", "Counterexample", "✗ small has a counterexample"),
    (
        "<structural>",
        "Deadlock",
        "✗ deadlock: no action is enabled in the last state",
    ),
];

fn talia(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(crate::support::tla_args(arguments))
        .output()
        .unwrap()
}

fn check(model: &str, arguments: &[&str]) -> Output {
    let path = format!("{FOLDER}/models/{model}");
    talia(&[&["check", path.as_str()][..], arguments].concat())
}

fn models(folder: &str) -> Vec<String> {
    let mut models: Vec<_> = std::fs::read_dir(format!("{folder}/models"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect();
    models.sort();
    models
}

#[test]
fn the_models_of_the_agent_skill_give_the_results_that_the_skill_states() {
    assert_eq!(
        models(FOLDER),
        ["library.tal", "orders-run.tal", "orders.tal"]
    );

    let skill = std::fs::read_to_string(format!("{FOLDER}/SKILL.md")).unwrap();
    let output = check("orders-run.tal", &["--json"]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{text}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let jobs = report["jobs"].as_array().unwrap();
    assert!(jobs.iter().all(|job| job["matched"] == true), "{text}");
    for (spec, property, actual) in RESULTS {
        let job = jobs
            .iter()
            .find(|job| job["spec"] == spec && job["property"] == property)
            .unwrap_or_else(|| panic!("no job {spec} {property}: {text}"));
        assert_eq!(job["actual"], actual, "{spec} {property}: {text}");
        let row = format!("| `{spec}` | `{property}` | `{actual}`");
        assert!(skill.contains(&row), "SKILL.md has no row {row}");
    }
    assert!(
        report["warnings"]
            .as_array()
            .is_some_and(|warnings| warnings.iter().any(|warning| warning["kind"] == "fairness")),
        "{text}"
    );
    let output = check("orders-run.tal", &[]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(text.contains("holds only because of fair ship"), "{text}");
    assert!(skill.contains("holds only because of fair ship"));

    let output = check("library.tal", &["--json"]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{text}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let jobs = report["jobs"].as_array().unwrap();
    assert!(jobs.iter().all(|job| job["matched"] == true), "{text}");
    for (spec, property, actual) in LIBRARY_RESULTS {
        let job = jobs
            .iter()
            .find(|job| job["spec"] == spec && job["property"] == property)
            .unwrap_or_else(|| panic!("no job {spec} {property}: {text}"));
        assert_eq!(job["actual"], actual, "{spec} {property}: {text}");
        let row = format!("| `{spec}` | `{property}` | `{actual}`");
        assert!(skill.contains(&row), "SKILL.md has no row {row}");
    }
    let output = check("library.tal", &[]);
    let text = String::from_utf8_lossy(&output.stdout);
    let line = "holds only because of fair return_copy (fair to each m separately)";
    assert!(text.contains(line), "{text}");
    assert!(skill.replace('\n', " ").contains(line));

    let output = check("orders.tal", &[]);
    assert_eq!(output.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("parameterized spec needs a scenario supplying its inputs")
    );
}

#[test]
fn the_model_of_the_import_skill_gives_the_results_that_the_skill_states() {
    assert_eq!(
        models(IMPORT_FOLDER),
        ["Count.cfg", "Count.tla", "Count.types"]
    );
    let skill = std::fs::read_to_string(format!("{IMPORT_FOLDER}/SKILL.md")).unwrap();
    let entry = format!("{IMPORT_FOLDER}/models/Count.tla");

    let output = talia(&["check", &entry, "--json"]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{text}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let jobs = report["jobs"].as_array().unwrap();
    let output = talia(&["check", &entry]);
    let lines = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{lines}");
    for (property, actual, line) in IMPORT_RESULTS {
        let job = jobs
            .iter()
            .find(|job| job["property"] == property)
            .unwrap_or_else(|| panic!("no job {property}: {text}"));
        assert_eq!(job["actual"], actual, "{property}: {text}");
        assert!(lines.contains(line), "{line}: {lines}");
        let row = format!("| `{property}` | `{actual}` | `{line}` |");
        assert!(skill.contains(&row), "SKILL.md has no row {row}");
    }

    let quoted = skill
        .lines()
        .find(|line| line.starts_with("Count.tla:5:46: "))
        .expect("the refusal line of Count.tla in SKILL.md");
    let folder = std::env::temp_dir().join(format!("talia-skill-import-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    for file in ["Count.tla", "Count.cfg"] {
        std::fs::copy(format!("{IMPORT_FOLDER}/models/{file}"), folder.join(file)).unwrap();
    }
    let output = talia(&["check", folder.join("Count.tla").to_str().unwrap()]);
    std::fs::remove_dir_all(&folder).unwrap();
    let refusal = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{refusal}");
    assert!(refusal.contains(quoted), "{refusal}");
}

mod tool_tlc {
    use super::*;

    const PARITY: [&str; 5] = [
        "Count.tla: TLC 1.7.4 on the original against native on the import",
        "  Span                         TLC holds 7              native holds 7              equal",
        "  Small                        TLC violated             native violated             equal",
        "  deadlock                     TLC deadlock             native deadlock             equal",
        "result: equal",
    ];

    #[test]
    fn the_parity_table_of_the_import_skill_is_the_report_of_talia() {
        if crate::support::skip_without(
            "Java/TLC",
            talia::trace::discover().is_ok(),
            "the_parity_table_of_the_import_skill_is_the_report_of_talia",
        ) {
            return;
        }
        let skill = std::fs::read_to_string(format!("{IMPORT_FOLDER}/SKILL.md")).unwrap();
        let entry = format!("{IMPORT_FOLDER}/models/Count.tla");
        let output = talia(&["check", &entry, "--engine", "parity"]);
        let text = String::from_utf8_lossy(&output.stdout);
        assert_eq!(output.status.code(), Some(0), "{text}");
        for line in PARITY {
            assert!(text.contains(line), "{line}: {text}");
            assert!(skill.contains(line), "SKILL.md has no line {line}");
        }
    }
}

const AUDIT_FOLDER: &str = "skills/talia-audit";
const REFERENCES: &str = "skills/talia/references";

const AUDIT_RESULTS: [(&str, &str, &str); 2] = [
    ("reserve.tal", "no_oversell", "Counterexample"),
    ("reserve-fixed.tal", "no_oversell", "Holds"),
];

const PATTERN_RESULTS: [(&str, &str, &str); 18] = [
    ("network.tal", "naive_counts_once", "Counterexample"),
    ("network.tal", "careful_counts_once", "Holds"),
    ("network.tal", "same_id_twice", "Witness"),
    ("crash.tal", "fast_ack_is_durable", "Counterexample"),
    ("crash.tal", "safe_ack_is_durable", "Holds"),
    ("lease.tal", "naive_store_in_order", "Counterexample"),
    ("lease.tal", "fenced_store_in_order", "Holds"),
    ("compare-and-set.tal", "plain_counts_both", "Counterexample"),
    ("compare-and-set.tal", "careful_counts_both", "Holds"),
    ("compare-and-set.tal", "both_finish", "Witness"),
    ("compare-and-set.tal", "retry_then_finish", "Witness"),
    ("process-refines.tal", "count", "Holds"),
    ("process-refines.tal", "done_took_a_job", "Holds"),
    ("cancel-poll.tal", "faulty_bound", "Counterexample"),
    ("cancel-poll.tal", "careful_bound", "Holds"),
    ("cancel-poll.tal", "normal_finish", "Witness"),
    ("cancel-poll.tal", "two_duplicates", "Witness"),
    ("cancel-poll.tal", "duplicate_overrun", "Witness"),
];

fn read(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|error| panic!("{path}: {error}"))
}

fn checked_jobs(path: &str, arguments: &[&str]) -> Vec<serde_json::Value> {
    let output = talia(&[&["check", path, "--json"][..], arguments].concat());
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{path}: {text}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let jobs = report["jobs"].as_array().unwrap().clone();
    assert!(
        jobs.iter().all(|job| job["matched"] == true),
        "{path}: {text}"
    );
    jobs
}

fn fenced_blocks(text: &str, fence: &str) -> Vec<(usize, String)> {
    let mut blocks = Vec::new();
    let mut current: Option<(usize, String)> = None;
    for (index, line) in text.lines().enumerate() {
        if current.is_none() && (line == fence || line == format!("{fence} fragment")) {
            current = Some((index, String::new()));
        } else if line == "```" {
            if let Some(block) = current.take() {
                blocks.push(block);
            }
        } else if let Some((_, code)) = &mut current {
            code.push_str(line);
            code.push('\n');
        }
    }
    assert!(current.is_none(), "an unterminated block");
    blocks
}

#[test]
fn the_models_of_the_audit_skill_give_the_results_that_the_skill_states() {
    assert_eq!(
        models(AUDIT_FOLDER),
        ["reserve-fixed.tal", "reserve.py", "reserve.tal"]
    );
    let skill = read(&format!("{AUDIT_FOLDER}/SKILL.md"));
    for (model, property, actual) in AUDIT_RESULTS {
        let jobs = checked_jobs(&format!("{AUDIT_FOLDER}/models/{model}"), &[]);
        let job = jobs
            .iter()
            .find(|job| job["property"] == property)
            .unwrap_or_else(|| panic!("no job {property} in {model}"));
        assert_eq!(job["actual"], actual, "{model} {property}");
        let row = format!("| `{model}` | `{property}` | `{actual}`");
        assert!(skill.contains(&row), "SKILL.md has no row {row}");
    }
    let jobs = checked_jobs(
        &format!("{AUDIT_FOLDER}/models/reserve.tal"),
        &["--deterministic"],
    );
    let trace = jobs
        .iter()
        .find(|job| job["property"] == "no_oversell")
        .unwrap()["trace"]["steps"]
        .as_array()
        .unwrap()
        .iter()
        .skip(1)
        .map(|step| {
            let action = &step["action"];
            let arguments = action["arguments"]
                .as_array()
                .unwrap()
                .iter()
                .map(|argument| argument["value"].to_string())
                .collect::<Vec<_>>();
            format!(
                "{}({})",
                action["name"].as_str().unwrap(),
                arguments.join(", ")
            )
        })
        .collect::<Vec<_>>();
    let quoted = skill
        .lines()
        .filter_map(|line| {
            let cells = line.split(" | ").collect::<Vec<_>>();
            (cells.len() >= 4 && cells[0].trim_start_matches("| ").parse::<usize>().is_ok())
                .then(|| cells[1].trim_matches('`').to_string())
        })
        .collect::<Vec<_>>();
    assert_eq!(quoted, trace, "the trace table of SKILL.md");

    let model = read(&format!("{AUDIT_FOLDER}/models/reserve.tal"));
    let model_lines = model.lines().collect::<Vec<_>>();
    let tag_of = |action: &str| {
        let at = model_lines
            .iter()
            .position(|line| line.starts_with(&format!("action {action}(")))
            .unwrap_or_else(|| panic!("reserve.tal has no action {action}"));
        model_lines[at - 1]
            .strip_prefix("# ")
            .unwrap_or_else(|| panic!("no tag above action {action}"))
            .to_string()
    };
    let rows = skill
        .lines()
        .filter_map(|line| {
            let cells = line.split('|').map(str::trim).collect::<Vec<_>>();
            (cells.len() >= 5 && cells[1].parse::<usize>().is_ok()).then(|| {
                (
                    cells[2].trim_matches('`').to_string(),
                    cells[3].trim_matches('`').to_string(),
                )
            })
        })
        .collect::<Vec<_>>();
    assert_eq!(rows.len(), trace.len());
    for (action, line) in rows {
        let name = action.split('(').next().unwrap();
        assert_eq!(
            line,
            tag_of(name),
            "the line of code of {action} in SKILL.md"
        );
    }
}

#[test]
fn every_file_line_tag_of_the_audit_models_names_a_line_of_the_code() {
    let code = read(&format!("{AUDIT_FOLDER}/models/reserve.py"));
    let lines = code.lines().collect::<Vec<_>>();
    let mut tags = 0;
    for model in ["reserve.tal", "reserve-fixed.tal"] {
        let text = read(&format!("{AUDIT_FOLDER}/models/{model}"));
        for line in text.lines() {
            let Some(tag) = line.trim().strip_prefix("# reserve.py:") else {
                assert!(
                    !line.contains(".py:"),
                    "{model}: a tag of another file: {line}"
                );
                continue;
            };
            let number: usize = tag.parse().unwrap_or_else(|_| panic!("{model}: {line}"));
            let named = lines
                .get(number.wrapping_sub(1))
                .unwrap_or_else(|| panic!("{model}: reserve.py has no line {number}"));
            assert!(
                !named.trim().is_empty(),
                "{model}: reserve.py:{number} is empty"
            );
            tags += 1;
        }
    }
    assert!(tags >= 7, "{tags} tags");
    let skill = read(&format!("{AUDIT_FOLDER}/SKILL.md"));
    for (number, text) in [
        (9, "fetch_one"),
        (13, "< 1"),
        (15, "db.execute"),
        (20, "db.execute"),
        (30, "db.fetch_one"),
    ] {
        assert!(
            lines[number - 1].contains(text),
            "reserve.py:{number} is not {text}"
        );
        assert!(
            skill.contains(&format!("reserve.py:{number}"))
                || skill.contains(&format!("(line {number})"))
        );
    }
    assert!(lines[15].contains("UPDATE items SET stock = $1"));
    assert!(lines[20].contains("INSERT INTO reservations"));
    assert!(lines[30].contains("WHERE sku = $1 AND stock >= 1"));
}

#[test]
fn the_talia_blocks_of_the_audit_skill_are_excerpts_of_its_models() {
    let skill = read(&format!("{AUDIT_FOLDER}/SKILL.md"));
    let models = ["reserve.tal", "reserve-fixed.tal"]
        .map(|model| read(&format!("{AUDIT_FOLDER}/models/{model}")));
    let blocks = fenced_blocks(&skill, "```talia");
    assert_eq!(blocks.len(), 2);
    for (line, block) in blocks {
        assert!(
            models.iter().any(|model| model.contains(&block)),
            "the block at SKILL.md line {} is in no model:\n{block}",
            line + 1
        );
    }
}

#[test]
fn the_patterns_of_the_skill_quote_their_models_and_give_their_results() {
    let page = read(&format!("{REFERENCES}/patterns.md"));
    let lines = page.lines().collect::<Vec<_>>();
    let mut quoted = Vec::new();
    for (line, block) in fenced_blocks(&page, "```talia") {
        let file = lines[..line]
            .iter()
            .rev()
            .find(|text| !text.is_empty())
            .and_then(|text| text.strip_prefix("`models/"))
            .and_then(|text| text.strip_suffix("`:"))
            .unwrap_or_else(|| panic!("the block at patterns.md line {} names no file", line + 1));
        assert_eq!(
            block,
            read(&format!("{REFERENCES}/models/{file}")),
            "patterns.md quotes {file} with another text"
        );
        quoted.push(file.to_string());
    }
    quoted.sort();
    assert_eq!(quoted, models(REFERENCES));
    for (model, property, actual) in PATTERN_RESULTS {
        let jobs = checked_jobs(&format!("{REFERENCES}/models/{model}"), &[]);
        let job = jobs
            .iter()
            .find(|job| job["property"] == property)
            .unwrap_or_else(|| panic!("no job {property} in {model}"));
        assert_eq!(job["actual"], actual, "{model} {property}");
        let row = format!("| `{property}` | `{actual}`");
        assert!(page.contains(&row), "patterns.md has no row {row}");
    }
    let output = talia(&["check", &format!("{REFERENCES}/models/finished.tal")]);
    assert_eq!(output.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("parameterized spec needs a scenario supplying its inputs")
    );
}

#[test]
fn the_tuning_page_has_one_row_for_each_name_of_disable_opt() {
    let output = talia(&["check", "--help"]);
    let help = String::from_utf8_lossy(&output.stdout);
    let section = &help[help
        .find("--disable-opt <NAME>")
        .expect("--disable-opt in the help")..];
    let section = &section[section.find("Possible values:").unwrap()..];
    let mut names = Vec::new();
    for line in section.lines().skip(1) {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("- ") {
            names.push(rest.split(':').next().unwrap().to_string());
        } else if !trimmed.is_empty() && line.starts_with("      --") {
            break;
        }
    }
    assert!(names.len() > 60, "{names:?}");
    let page = read(&format!("{REFERENCES}/tuning.md"));
    let mut rows = page
        .lines()
        .filter_map(|line| line.strip_prefix("| `--disable-opt "))
        .map(|rest| rest.split('`').next().unwrap().to_string())
        .collect::<Vec<_>>();
    let count = rows.len();
    rows.sort();
    rows.dedup();
    assert_eq!(rows.len(), count, "a name has two rows");
    names.sort();
    assert_eq!(rows, names);

    let (first, second) = page.split_once("## Every other switch").unwrap();
    let in_first = |name: &str| first.contains(&format!("| `--disable-opt {name}` |"));
    for (name, source) in STATED_COST {
        assert!(
            in_first(name),
            "{name} has a stated cost ({source}) and must be in the first table: a cost on any line of cli.md or known-limits.md that mentions the name"
        );
    }
    for name in &names {
        if !STATED_COST.iter().any(|(stated, _)| stated == name) {
            assert!(
                second.contains(&format!("| `--disable-opt {name}` |")) && !in_first(name),
                "{name} has no stated cost and must be in the second table"
            );
        }
    }
}

const STATED_COST: [(&str, &str); 20] = [
    (
        "incremental-state-encoding",
        "known-limits.md: the initial-row cost of Bakery",
    ),
    ("seen-disk", "known-limits.md: the liveness route times"),
    (
        "edge-ids-at-once",
        "cli.md: less resident memory and more time",
    ),
    (
        "deterministic-at-once",
        "cli.md and known-limits.md: 48% more resident memory",
    ),
    (
        "dense-seen",
        "cli.md: less unused table memory, more copies",
    ),
    (
        "wide-field-cache",
        "cli.md: a reserve per worker; the old cache encodes again",
    ),
    (
        "trim-watch",
        "known-limits.md: unused memory with and without",
    ),
    ("arena-cap", "cli.md: faster, can hold more free memory"),
    (
        "arena-per-worker",
        "cli.md: system CPU and peak resident memory",
    ),
    (
        "recent-budget",
        "cli.md: saves memory at the cost of more seen-file writes and reads",
    ),
    (
        "level-disk",
        "known-limits.md: never moves to disk, stops at the limit",
    ),
    ("direct-io", "known-limits.md: the page cache 5% faster"),
    ("worker-timers", "cli.md: about 2% of the wall time"),
    (
        "nofile-budget",
        "cli.md: fewer threads, or 'Too many open files'",
    ),
    ("spare-move", "cli.md: can stop at the memory limit"),
    (
        "entry-id-charge",
        "cli.md: can end at the hard stop during the move",
    ),
    (
        "sweep-ceiling",
        "cli.md: stops with the reservation over the limit",
    ),
    (
        "ram-levels",
        "cli.md, the row of edge-ids-at-once: the sorted route, more time; known-limits.md: the ordered path",
    ),
    (
        "malloc-thresholds",
        "cli.md, the row of arena-cap: the glibc trim threshold rises to 64 MiB",
    ),
    (
        "edge-log-cache",
        "cli.md: memory of parsed blocks, or a parse at each lookup",
    ),
];

#[test]
fn the_tools_of_the_skill_are_the_tools_of_talia_mcp() {
    let port = std::net::TcpListener::bind(("127.0.0.1", 0))
        .map(|listener| listener.local_addr().unwrap().port());
    let Ok(port) = port else {
        assert!(crate::support::skip_without(
            "a loopback socket",
            false,
            "the_tools_of_the_skill_are_the_tools_of_talia_mcp"
        ));
        return;
    };
    let mut child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["mcp", "--port", &port.to_string()])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        let mut input = child.stdin.take().unwrap();
        writeln!(input, r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"protocolVersion":"2025-06-18"}}}}"#).unwrap();
        writeln!(input, r#"{{"jsonrpc":"2.0","id":2,"method":"tools/list"}}"#).unwrap();
    }
    let output = child.wait_with_output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    let listed: serde_json::Value = serde_json::from_str(text.lines().nth(1).unwrap()).unwrap();
    let skill = read(&format!("{FOLDER}/SKILL.md"));
    let mut program = Vec::new();
    for tool in listed["result"]["tools"].as_array().unwrap() {
        let name = tool["name"].as_str().unwrap();
        let schema = &tool["inputSchema"];
        let required = schema["required"]
            .as_array()
            .map(|names| {
                names
                    .iter()
                    .map(|name| name.as_str().unwrap())
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        let mut arguments = schema["properties"]
            .as_object()
            .unwrap()
            .keys()
            .map(|argument| {
                if required.contains(&argument.as_str()) {
                    format!("`{argument}`")
                } else {
                    format!("`{argument}?`")
                }
            })
            .collect::<Vec<_>>();
        arguments.sort();
        let row = skill
            .lines()
            .find(|line| line.starts_with(&format!("| `{name}` |")))
            .unwrap_or_else(|| panic!("SKILL.md has no row for the tool {name}"));
        let cell = row.split('|').nth(2).unwrap();
        let mut quoted = cell
            .split(", ")
            .map(str::trim)
            .filter(|argument| !argument.is_empty())
            .map(str::to_string)
            .collect::<Vec<_>>();
        quoted.sort();
        assert_eq!(quoted, arguments, "the arguments of {name} in SKILL.md");
        program.push(name.to_string());
    }
    let section = &skill[skill.find("## 11.").unwrap()..skill.find("## The example").unwrap()];
    let mut rows = section
        .lines()
        .filter_map(|line| line.strip_prefix("| `"))
        .map(|rest| rest.split('`').next().unwrap().to_string())
        .collect::<Vec<_>>();
    rows.sort();
    program.sort();
    assert_eq!(
        rows, program,
        "the tool rows of SKILL.md and the tools of talia mcp"
    );
}
