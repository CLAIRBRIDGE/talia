use std::process::Command;

const DIR: &str = "tests/fixtures/view-tags";
const NOTE: &str = "Drawn from the actions' code by the tag of each value, not from a run: a step shown here may never run.";

fn view(path: &str, flags: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("view")
        .args(flags)
        .arg(path)
        .env("NO_COLOR", "1")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn machines(name: &str) -> Vec<String> {
    let report: serde_json::Value =
        serde_json::from_str(&view(&format!("{DIR}/{name}"), &["--json"])).unwrap();
    let mut lines = vec![];
    for machine in report["machines"].as_array().unwrap() {
        let nodes: Vec<String> = machine["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|node| {
                let initial = if node["initial"] == true { "*" } else { "" };
                format!("{}{initial}", node["name"].as_str().unwrap())
            })
            .collect();
        lines.push(format!(
            "{} {} {} map={} trivial={} [{}]",
            machine["state"].as_str().unwrap(),
            machine["kind"].as_str().unwrap(),
            machine["enum"].as_str().unwrap(),
            machine["map"],
            machine["trivial"],
            nodes.join(" ")
        ));
        for edge in machine["edges"].as_array().unwrap() {
            let to = match edge["to"]["kind"].as_str().unwrap() {
                "state" => edge["to"]["name"].as_str().unwrap().to_string(),
                _ if edge["preserves"] == true => "unchanged".to_string(),
                _ => "computed".to_string(),
            };
            let keeps = if edge["preserves"] == true {
                " keeps"
            } else {
                ""
            };
            lines.push(format!(
                "  {}: {} -> {to}{keeps}",
                edge["action"].as_str().unwrap(),
                edge["from"].as_str().unwrap()
            ));
        }
    }
    lines
}

#[test]
fn a_model_with_no_enum_gets_a_machine_for_each_bool_with_its_guards_and_literal_writes() {
    assert_eq!(
        machines("bool-flag.tal"),
        [
            "busy bool Bool map=false trivial=false [any False* True]",
            "  arm: any -> unchanged keeps",
            "  copy: any -> computed",
            "  flip: any -> computed",
            "  start: False -> True",
            "  stop: True -> False",
            "ready bool Bool map=false trivial=true [any False True*]",
            "  arm: any -> computed",
            "  copy: any -> unchanged keeps",
            "  flip: any -> unchanged keeps",
            "  start: any -> unchanged keeps",
            "  stop: any -> unchanged keeps",
        ]
    );
}

#[test]
fn a_sum_type_gets_a_machine_of_its_constructors_before_the_bool_machines() {
    assert_eq!(
        machines("sum-scalar.tal"),
        [
            "door tags Door map=false trivial=false [any Open Shut* Locked]",
            "  close: Locked -> Shut",
            "  close: Open -> Shut",
            "  jam: any -> Open",
            "  jam: any -> Shut",
            "  lock: Shut -> Locked",
            "  open: Shut -> Open",
            "  pick: any -> computed",
            "  ring: any -> unchanged keeps",
            "bell bool Bool map=false trivial=false [any False* True]",
            "  close: any -> unchanged keeps",
            "  jam: any -> unchanged keeps",
            "  lock: any -> unchanged keeps",
            "  open: any -> unchanged keeps",
            "  pick: any -> unchanged keeps",
            "  ring: any -> True",
        ]
    );
}

#[test]
fn a_map_of_an_option_gets_one_machine_with_instances() {
    assert_eq!(
        machines("option-map.tal"),
        [
            "held tags Option(Int) map=true trivial=false [Some None]",
            "  give: Some -> None",
            "  take: None -> Some",
        ]
    );
}

#[test]
fn the_lock_pair_of_the_refinement_page_gets_its_option_machines() {
    assert_eq!(
        machines("lease/lock.tal"),
        [
            "owner tags Option(Int) map=false trivial=false [Some None*]",
            "  acquire: None -> Some",
            "  release: Some -> None",
        ]
    );
    assert_eq!(
        machines("lease/lease_lock.tal"),
        [
            "holder tags Option(Int) map=false trivial=false [any Some None*]",
            "  lease_lock.acquire: any -> Some",
            "  lease_lock.release: Some -> Some keeps",
            "  renew: Some -> Some keeps",
            "  tick: any -> unchanged keeps",
        ]
    );
}

#[test]
fn a_model_with_an_enum_machine_gets_only_its_enum_machines() {
    assert_eq!(
        machines("enum-and-bool.tal"),
        [
            "phase enum Phase map=false trivial=false [Idle* Busy]",
            "  go: Idle -> Busy"
        ]
    );
}

#[test]
fn a_record_that_holds_an_option_gets_no_machine() {
    assert_eq!(machines("record-option.tal"), Vec::<String>::new());
}

#[test]
fn the_fallback_machines_say_once_that_they_are_drawn_from_the_code_and_an_enum_machine_does_not() {
    let text = view(&format!("{DIR}/sum-scalar.tal"), &[]);
    assert!(
        text.contains(&format!("State machines\n  {NOTE}\n  door: Door")),
        "{text}"
    );
    assert_eq!(text.matches(NOTE).count(), 1, "{text}");
    let enum_text = view(&format!("{DIR}/enum-and-bool.tal"), &[]);
    assert!(
        enum_text.contains("State machines") && !enum_text.contains(NOTE),
        "{enum_text}"
    );
    let html = std::env::temp_dir().join(format!("talia-view-tags-{}.html", std::process::id()));
    for (name, notes) in [("sum-scalar.tal", 1), ("enum-and-bool.tal", 0)] {
        view(&format!("{DIR}/{name}"), &["--out", html.to_str().unwrap()]);
        let page = std::fs::read_to_string(&html).unwrap();
        let shown = format!("<p class=lede>{}</p>", NOTE.replace('\'', "&#39;"));
        assert_eq!(page.matches(&shown).count(), notes, "{name}");
        assert_eq!(
            page.matches(NOTE.split('\'').next().unwrap()).count(),
            notes,
            "{name}"
        );
    }
    std::fs::remove_file(html).unwrap();
}

#[test]
fn a_fallback_machine_that_no_action_writes_is_named_in_one_line_and_kept_in_json() {
    let text = view(&format!("{DIR}/unwritten.tal"), &[]);
    assert!(
        text.contains("  Not written by any action: spare; --full shows it\n"),
        "{text}"
    );
    assert!(!text.contains("  spare: Bool"), "{text}");
    let full = view(&format!("{DIR}/unwritten.tal"), &["--full"]);
    assert!(full.contains("  spare: Bool"), "{full}");
    assert_eq!(
        machines("unwritten.tal"),
        [
            "busy bool Bool map=false trivial=false [False* True]",
            "  go: False -> True",
            "spare bool Bool map=false trivial=false [any False* True]",
            "  go: any -> unchanged keeps",
        ]
    );
    let html =
        std::env::temp_dir().join(format!("talia-view-unwritten-{}.html", std::process::id()));
    view(
        &format!("{DIR}/unwritten.tal"),
        &["--out", html.to_str().unwrap()],
    );
    let page = std::fs::read_to_string(&html).unwrap();
    std::fs::remove_file(html).unwrap();
    assert!(page.contains("<p class=lede>Not written by any action: spare.</p>"));
}

#[test]
fn a_guard_written_as_case_leaves_the_source_any() {
    assert_eq!(
        machines("case-guard.tal"),
        [
            "holder tags Option(Int) map=false trivial=false [any Some None*]",
            "  give: Some -> None",
            "  take: any -> Some",
        ]
    );
}

#[test]
fn a_generic_sum_type_gets_a_machine_of_its_constructors() {
    assert_eq!(
        machines("generic-sum.tal"),
        [
            "slot tags Slot(Int) map=false trivial=false [Empty* Full]",
            "  drain: Full -> Empty",
            "  fill: Empty -> Full",
        ]
    );
}

fn deltas(path: &str) -> Vec<String> {
    let report: serde_json::Value = serde_json::from_str(&view(path, &["--json"])).unwrap();
    let targets = |writes: &serde_json::Value| {
        writes
            .as_array()
            .unwrap()
            .iter()
            .map(|write| write["target"].as_str().unwrap().to_string())
            .collect::<Vec<_>>()
            .join(" ")
    };
    let mut lines = vec![];
    for machine in report["machines"].as_array().unwrap() {
        for edge in machine["edges"].as_array().unwrap() {
            lines.push(format!(
                "{} {} preserves={} delta=[{}] delta_full=[{}]",
                machine["state"].as_str().unwrap(),
                edge["action"].as_str().unwrap(),
                edge["preserves"],
                targets(&edge["delta"]),
                targets(&edge["delta_full"])
            ));
        }
    }
    lines
}

#[test]
fn the_edge_of_a_next_written_in_the_step_names_its_writes() {
    let path = "tests/fixtures/repeated-work/type-ok.tal";
    let text = view(path, &["--full"]);
    assert!(
        text.contains("  flag: Bool    initial False\n    any ──step──▶ !flag    Δ flag'\n"),
        "{text}"
    );
    assert!(!text.contains("no writes"), "{text}");
    assert_eq!(
        deltas(path),
        ["flag step preserves=false delta=[flag'] delta_full=[flag']"]
    );
    let html =
        std::env::temp_dir().join(format!("talia-view-step-delta-{}.html", std::process::id()));
    view(path, &["--out", html.to_str().unwrap()]);
    let page = std::fs::read_to_string(&html).unwrap();
    std::fs::remove_file(html).unwrap();
    assert!(page.contains("<small>Δ flag&#39;</small>"), "{page}");
    assert!(!page.contains("no writes"));
}

#[test]
fn a_named_action_and_a_next_in_the_step_each_give_their_own_writes() {
    let path = format!("{DIR}/step-and-action.tal");
    let text = view(&path, &["--full"]);
    assert!(
        text.contains("    False ──arm──▶ True    Δ armed'\n    unchanged by step\n"),
        "{text}"
    );
    assert!(
        text.contains("    any ──step──▶ !ticks    Δ ticks'\n    unchanged by arm\n"),
        "{text}"
    );
    assert_eq!(
        deltas(&path),
        [
            "armed arm preserves=false delta=[armed'] delta_full=[armed']",
            "armed step preserves=true delta=[] delta_full=[ticks']",
            "ticks arm preserves=true delta=[] delta_full=[armed']",
            "ticks step preserves=false delta=[ticks'] delta_full=[ticks']",
        ]
    );
}

#[test]
fn a_state_and_an_instance_of_the_same_name_keep_their_writes_apart() {
    assert_eq!(
        deltas(&format!("{DIR}/qualified/same_name.tal")),
        [
            "left raise preserves=true delta=[] delta_full=[left.on']",
            "left set preserves=false delta=[left'] delta_full=[left']",
            "left.on raise preserves=false delta=[left.on'] delta_full=[left.on']",
            "left.on set preserves=true delta=[] delta_full=[left']",
        ]
    );
    assert_eq!(
        deltas(&format!("{DIR}/qualified/top.tal")),
        [
            "top.phase poke preserves=true delta=[] delta_full=[left.phase']",
            "top.phase start preserves=false delta=[top.phase'] delta_full=[top.phase']",
            "left.phase poke preserves=false delta=[left.phase'] delta_full=[left.phase']",
            "left.phase start preserves=true delta=[] delta_full=[top.phase']",
        ]
    );
}

#[test]
fn the_html_has_no_dot_or_bar_between_items_and_no_label_over_a_heading() {
    for (name, heading) in [
        ("enum-and-bool.tal", "State machine of the type Phase"),
        (
            "lease/lease_lock.tal",
            "State machine of the type Option(Int)",
        ),
        ("bool-flag.tal", "State machine of the type Bool"),
    ] {
        let html = std::env::temp_dir().join(format!(
            "talia-view-plain-{}-{}.html",
            std::process::id(),
            name.replace('/', "-")
        ));
        view(&format!("{DIR}/{name}"), &["--out", html.to_str().unwrap()]);
        let page = std::fs::read_to_string(&html).unwrap();
        std::fs::remove_file(html).unwrap();
        let shown = page.split("<script type=application/json").next().unwrap();
        assert!(
            shown.contains(&format!("<p class=machine-type>{heading}</p>")),
            "{name}"
        );
        for item in ['·', '•'] {
            assert!(!shown.contains(item), "{name}: {item}");
        }
        assert!(!shown.contains(" | "), "{name}");
        assert!(!page.contains("eyebrow"), "{name}");
    }
}
