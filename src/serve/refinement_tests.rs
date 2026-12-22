use super::*;
use serde_json::{Value, json};

pub(super) const VIEW: &str = "tests/fixtures/refinement-view";

pub(super) fn source(path: &str) -> RevisionCache {
    RevisionCache::new(vec![PathBuf::from(path)])
}

fn check(cache: &RevisionCache, kept: &KeptResults, body: Value) -> Value {
    let (status, text) = check_json_within(
        cache,
        kept,
        &body.to_string(),
        Engine::Native,
        CHECK_TIMEOUT,
    );
    assert_eq!(status, 200, "{text}");
    serde_json::from_str(&text).unwrap()
}

pub(super) fn ask(cache: &RevisionCache, kept: &KeptResults, body: Value) -> (u16, Value) {
    let (status, text) = refinement_json(cache, kept, &body.to_string());
    (status, serde_json::from_str(&text).unwrap())
}

fn view_of(path: &str, instance: &str) -> Value {
    let cache = source(path);
    let kept = KeptResults::default();
    check(&cache, &kept, json!({"graph": true}));
    let (status, answer) = ask(&cache, &kept, json!({"instance": instance}));
    assert_eq!(status, 200, "{answer}");
    answer
}

fn some(value: i64) -> Value {
    json!({"owner": {"record": "Some", "fields": {"value": value}}})
}

fn none() -> Value {
    json!({"owner": {"record": "None", "fields": {}}})
}

fn crossings(answer: &Value) -> Vec<(Value, Value, bool, u64, Value)> {
    let key = |index: &Value| answer["groups"][index.as_u64().unwrap() as usize]["key"].clone();
    answer["crossing"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            (
                key(&entry["from"]),
                key(&entry["to"]),
                entry["reference_step"].as_bool().unwrap(),
                entry["count"].as_u64().unwrap(),
                entry["actions"].clone(),
            )
        })
        .collect()
}

fn internal(answer: &Value) -> Vec<(Value, u64, Value)> {
    answer["internal"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            let group = entry["group"].as_u64().unwrap() as usize;
            (
                answer["groups"][group]["key"].clone(),
                entry["count"].as_u64().unwrap(),
                entry["actions"].clone(),
            )
        })
        .collect()
}

#[test]
fn the_lease_lock_has_three_groups_and_every_crossing_is_a_lock_step() {
    let answer = view_of(&format!("{VIEW}/lease_lock.tal"), "spec_lock");
    assert_eq!(answer["protocol"], PROTOCOL);
    assert_eq!(answer["form"], "full");
    let mut fields = answer.clone();
    fields.as_object_mut().unwrap().remove("protocol");
    fields.as_object_mut().unwrap().remove("instance");
    assert_eq!(
        Some(serde_json::to_string(&fields).unwrap().len() as u64),
        answer["full_bytes"].as_u64()
    );
    assert_eq!(answer["state_count"], 7);
    let groups = answer["groups"].as_array().unwrap();
    let summary = groups
        .iter()
        .map(|group| {
            (
                group["key"].clone(),
                group["count"].clone(),
                group["initial"].clone(),
                group["initial_failed"].clone(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        summary,
        [
            (none(), json!(3), json!(1), json!(0)),
            (some(1), json!(2), json!(0), json!(0)),
            (some(2), json!(2), json!(0), json!(0)),
        ]
    );
    let acquire = json!({"lease_lock.acquire": 3});
    let release = json!({"lease_lock.release": 2, "tick": 1});
    assert_eq!(
        crossings(&answer),
        [
            (none(), some(1), true, 3, acquire.clone()),
            (none(), some(2), true, 3, acquire),
            (some(1), none(), true, 3, release.clone()),
            (some(2), none(), true, 3, release),
        ]
    );
    let inside = json!({"renew": 2, "tick": 1});
    assert_eq!(
        internal(&answer),
        [(some(1), 3, inside.clone()), (some(2), 3, inside)]
    );
    assert!(answer.get("violation").is_none(), "{answer}");
    assert_eq!(answer["no_value"], json!([]));
    let states = answer["states"].as_array().unwrap();
    assert_eq!(states.len(), 7);
    assert_eq!(
        states[0]["values"],
        json!({"holder": {"record": "None", "fields": {}}, "ttl": 0})
    );
    assert_eq!(states[0]["reference_init"], true);
    assert!(states[1].get("reference_init").is_none());
    let edges = answer["crossing"]
        .as_array()
        .unwrap()
        .iter()
        .chain(answer["internal"].as_array().unwrap())
        .map(|entry| entry["edges"].as_array().unwrap().len())
        .sum::<usize>();
    assert_eq!(edges, 18);
}

#[test]
fn the_bug_of_acquire_is_two_crossings_that_no_lock_step_makes() {
    let answer = view_of(&format!("{VIEW}/lease_lock_bug.tal"), "spec_lock");
    assert_eq!(answer["state_count"], 7);
    let acquire = json!({"lease_lock_bug.acquire": 1});
    let release = json!({"lease_lock_bug.release": 2, "tick": 1});
    let all = json!({"lease_lock_bug.acquire": 3});
    assert_eq!(
        crossings(&answer),
        [
            (none(), some(1), true, 3, all.clone()),
            (none(), some(2), true, 3, all),
            (some(1), none(), true, 3, release.clone()),
            (some(1), some(2), false, 1, acquire.clone()),
            (some(2), none(), true, 3, release),
            (some(2), some(1), false, 1, acquire.clone()),
        ]
    );
    let inside = json!({"lease_lock_bug.acquire": 1, "renew": 2, "tick": 1});
    assert_eq!(
        internal(&answer),
        [(some(1), 4, inside.clone()), (some(2), 4, inside)]
    );
    let violation = &answer["violation"];
    assert_eq!(violation["job"], "spec_lock.main");
    assert_eq!(violation["action"], "lease_lock_bug.acquire");
    let crossing = &answer["crossing"][violation["crossing"].as_u64().unwrap() as usize];
    assert_eq!(crossing["reference_step"], false);
    let groups = &answer["groups"];
    assert_eq!(
        groups[crossing["from"].as_u64().unwrap() as usize]["key"],
        violation["before"]
    );
    assert_eq!(
        groups[crossing["to"].as_u64().unwrap() as usize]["key"],
        violation["after"]
    );
}

#[test]
fn a_start_state_that_maps_to_no_start_of_the_reference_fails_its_init_check() {
    let answer = view_of(&format!("{VIEW}/lease_lock_init.tal"), "spec_lock");
    let groups = answer["groups"].as_array().unwrap();
    assert_eq!(groups[0]["key"], some(1));
    assert_eq!(
        (&groups[0]["initial"], &groups[0]["initial_failed"]),
        (&json!(1), &json!(1))
    );
    let initial = answer["states"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|state| state["initial"] == true)
        .collect::<Vec<_>>();
    assert_eq!(initial.len(), 1);
    assert_eq!(initial[0]["reference_init"], false);
    assert!(answer.get("violation").is_none(), "{answer}");
}

#[test]
fn each_refines_clause_has_its_own_answer() {
    let cache = source(&format!("{VIEW}/two_clauses.tal"));
    let kept = KeptResults::default();
    let model = serde_json::from_str::<Value>(&cache.snapshot().model_json()).unwrap();
    let instances = model["refines"]
        .as_array()
        .unwrap()
        .iter()
        .map(|clause| {
            (
                clause["instance"].clone(),
                clause["job"].clone(),
                clause["indexed"].clone(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        instances,
        [
            (json!("spec_lock"), json!("spec_lock.main"), json!(false)),
            (json!("naive_lock"), json!("naive_lock.main"), json!(false)),
        ]
    );
    assert_eq!(
        model["refines"][0]["maps"],
        json!([{"state": "owner", "text": "if ttl > 0 { holder } else { None }",
                "source": {"file": format!("{VIEW}/two_clauses.tal"), "line": 9, "column": 11}}])
    );
    check(&cache, &kept, json!({"graph": true}));
    let (_, spec_lock) = ask(&cache, &kept, json!({"instance": "spec_lock"}));
    let (_, naive) = ask(&cache, &kept, json!({"instance": "naive_lock"}));
    assert!(crossings(&spec_lock).iter().all(|entry| entry.2));
    assert!(crossings(&naive).iter().any(|entry| !entry.2));
    assert_eq!(naive["groups"].as_array().unwrap().len(), 3);
    assert_eq!(naive["groups"][1]["count"], 3);
    assert_eq!(naive["violation"]["job"], "naive_lock.main");
    let (status, _) = ask(&cache, &kept, json!({"instance": "nothing"}));
    assert_eq!(status, 422);
}

#[test]
fn each_omitted_reason_has_its_model() {
    let reason = |path: &str, instance: &str, body: Value| {
        let cache = source(path);
        let kept = KeptResults::default();
        if !body.is_null() {
            check(&cache, &kept, body);
        }
        let (status, answer) = ask(&cache, &kept, json!({"instance": instance}));
        assert_eq!(status, 200, "{answer}");
        assert!(answer.get("groups").is_none(), "{answer}");
        answer["omitted"].as_str().unwrap().to_owned()
    };
    let lease = format!("{VIEW}/lease_lock.tal");
    assert_eq!(reason(&lease, "spec_lock", Value::Null), "not_run");
    assert_eq!(reason(&lease, "spec_lock", json!({})), "not_requested");
    assert_eq!(
        reason(
            &format!("{VIEW}/over_limit.tal"),
            "parity",
            json!({"graph": true})
        ),
        "too_many_states"
    );
    assert_eq!(
        reason(
            "tests/fixtures/refinement/mapped_step/indexed.tal",
            "a",
            json!({"graph": true})
        ),
        "indexed"
    );
    assert_eq!(
        reason(
            "tests/fixtures/refinement/symmetric_enum/concrete.tal",
            "target",
            json!({"graph": true})
        ),
        "symmetric"
    );
    assert_eq!(
        reason(
            &format!("{VIEW}/hidden_view.tal"),
            "spec_lock",
            json!({"graph": true})
        ),
        "unproved_view"
    );
    let proved = view_of("tests/fixtures/view-safety/refines/safe_write.tal", "a");
    assert_eq!(proved["state_count"], 4, "{proved}");
    let two_specs = format!("{VIEW}/two_specs.tal");
    assert_eq!(
        reason(&two_specs, "spec_lock", json!({"graph": true})),
        "scenarios"
    );
    let cache = source(&two_specs);
    let kept = KeptResults::default();
    check(&cache, &kept, json!({"graph": true, "scenario": ["again"]}));
    let (_, answer) = ask(
        &cache,
        &kept,
        json!({"instance": "spec_lock", "scenario": ["again"]}),
    );
    assert_eq!(answer["state_count"], 7, "{answer}");
    let cache = source(&lease);
    let kept = KeptResults::default();
    let (_, answer) = ask(
        &cache,
        &kept,
        json!({"instance": "spec_lock", "file": true}),
    );
    assert_eq!(answer["omitted"], "report_file");
}

#[test]
fn a_stopped_check_is_not_kept_and_has_no_view() {
    let cache = source(&format!("{VIEW}/over_limit.tal"));
    let kept = KeptResults::default();
    let (status, text) = check_json_within(
        &cache,
        &kept,
        r#"{"graph":true}"#,
        Engine::Native,
        Duration::from_millis(1),
    );
    assert_eq!(status, 200, "{text}");
    assert!(text.contains("\"stopped\""), "{text}");
    let (_, answer) = ask(&cache, &kept, json!({"instance": "parity"}));
    assert_eq!(answer["omitted"], "not_run");
}

#[test]
fn a_result_of_tlc_has_no_graph_and_says_engine() {
    let cache = source(&format!("{VIEW}/lease_lock.tal"));
    let snapshot = cache.snapshot();
    let (checked, compilation) = snapshot.compiled().unwrap();
    let jobs = plan::jobs(checked).unwrap();
    let mut report = explore::check_with_options(
        &compilation.source,
        checked,
        &jobs,
        &Default::default(),
        true,
    );
    for job in &mut report.jobs {
        job.engine = "tlc".into();
    }
    let kept = KeptResults::default();
    let selection = plan::SelectionRequest::default();
    kept.keep(snapshot.revision, &selection, Default::default(), &report)
        .unwrap();
    let (_, answer) = ask(&cache, &kept, json!({"instance": "spec_lock"}));
    assert_eq!(answer["omitted"], "engine", "{answer}");
}

#[test]
fn two_specs_on_one_scenario_give_no_view_and_one_spec_gives_its_own() {
    let cache = source(&format!("{VIEW}/merged.tal"));
    let kept = KeptResults::default();
    check(&cache, &kept, json!({"graph": true}));
    let (_, merged) = ask(&cache, &kept, json!({"instance": "spec_lock"}));
    assert_eq!(merged["omitted"], "specs", "{merged}");
    let property = json!({"property": ["spec_lock.main"]});
    let report = check(
        &cache,
        &kept,
        json!({"graph": true, "property": ["spec_lock.main"]}),
    );
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "spec_lock.main")
        .unwrap();
    assert_eq!(job["actual"], "Holds");
    let mut body = property.clone();
    body["instance"] = json!("spec_lock");
    let (_, own) = ask(&cache, &kept, body);
    assert_eq!(own["state_count"], job["states"], "{own}");
    assert!(crossings(&own).iter().all(|entry| entry.2), "{own}");
}

#[test]
fn a_view_with_too_many_groups_is_omitted() {
    let cache = source(&format!("{VIEW}/many_groups.tal"));
    let kept = KeptResults::default();
    check(&cache, &kept, json!({"graph": true}));
    let start = std::time::Instant::now();
    let (_, answer) = ask(&cache, &kept, json!({"instance": "count"}));
    eprintln!(
        "many groups: {:.1} ms for 20,001 groups",
        start.elapsed().as_secs_f64() * 1000.0
    );
    assert_eq!(answer["omitted"], "too_many_groups", "{answer}");
}

#[test]
fn a_new_run_of_a_selection_frees_the_answers_of_the_old_one() {
    let cache = source(&format!("{VIEW}/lease_lock.tal"));
    let kept = KeptResults::default();
    check(&cache, &kept, json!({"graph": true}));
    ask(&cache, &kept, json!({"instance": "spec_lock"}));
    let revision = cache.snapshot().revision;
    let selection = plan::SelectionRequest::default();
    let (report, slot) = kept.refinement(revision, &selection, None).unwrap();
    assert!(slot.lock().unwrap().contains_key("refinement:spec_lock"));
    let weak = Arc::downgrade(&slot);
    drop(slot);
    assert!(weak.upgrade().is_some());
    for (graph, fingerprint_default) in [(true, false), (true, true), (false, false), (false, true)]
    {
        let key = checking::CheckKey {
            graph,
            fingerprint_default,
            ..Default::default()
        };
        kept.keep(revision, &selection, key, &report);
    }
    assert!(weak.upgrade().is_none());
}

#[test]
fn each_scenario_of_the_model_is_a_name_that_a_check_accepts() {
    let cache = source("tests/fixtures/refinement-view/used_scenario_top.tal");
    let model = serde_json::from_str::<Value>(&cache.snapshot().model_json()).unwrap();
    let scenarios = model["scenarios"].as_array().unwrap();
    assert_eq!(scenarios.len(), 2, "{model}");
    for scenario in scenarios {
        let body = json!({"scenario": [scenario]}).to_string();
        let kept = KeptResults::default();
        let (status, text) = check_json_within(
            &cache,
            &kept,
            &body,
            Engine::Native,
            Duration::from_millis(1),
        );
        assert_eq!(status, 200, "{scenario}: {text}");
    }
}
