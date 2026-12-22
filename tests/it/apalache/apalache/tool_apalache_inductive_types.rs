use super::tool_apalache_inductive::{
    assert_replayed_cti, job, talia_check, talia_check_inductive_parity, talia_check_with,
};
use super::*;

fn each_engine_starts_from_the_type(name: &str, special_step: &str) {
    if support::skip_without("Z3", symbolic::solver::discover().is_ok(), name)
        || support::skip_without("Apalache", apalache().is_some(), name)
    {
        return;
    }
    let path = format!("tests/fixtures/inductive/{name}.tal");
    let (code, report, text) = talia_check_inductive_parity(&path, "no_hits");
    assert_eq!(code, Some(1), "{path}: {text}");
    let apalache = job(&report, "no_hits", "apalache");
    assert_replayed_cti(apalache);
    assert_eq!(
        apalache["trace"]["steps"][1]["action"]["name"], special_step,
        "{apalache:#}"
    );
    let z3 = job(&report, "no_hits", "symbolic");
    assert_replayed_cti(z3);
    assert_eq!(
        z3["trace"]["steps"][1]["action"]["name"], special_step,
        "{z3:#}"
    );

    let (code, report, text) = talia_check_inductive_parity(&path, "no_hits_unless_special");
    assert_eq!(code, Some(0), "{path}: {text}");
    for engine in ["symbolic", "apalache"] {
        let proved = job(&report, "no_hits_unless_special", engine);
        assert_eq!(proved["actual"], "InductiveHolds", "{path}: {proved:#}");
    }
}

macro_rules! type_kinds {
    ($($test:ident: $name:literal => $step:literal),* $(,)?) => {
        $(
            #[test]
            fn $test() {
                each_engine_starts_from_the_type($name, $step);
            }
        )*
    };
}

type_kinds! {
    starts_from_each_enum_member: "enum" => "from_done",
    starts_from_each_set: "set" => "from_special",
    starts_from_each_partial_map: "map" => "from_special",
    starts_from_each_fixed_domain_map: "fixed_map" => "from_special",
    starts_from_each_fixed_domain_map_of_bool_keys: "fixed_bool" => "from_special",
    starts_from_each_fixed_domain_map_of_enum_keys: "fixed_enum" => "from_special",
    starts_from_each_fixed_domain_map_of_a_range: "fixed_range" => "from_special",
    starts_from_each_partial_map_of_enum_keys: "enum_map" => "from_special",
    starts_from_each_record: "record" => "from_special",
    starts_from_each_tuple: "tuple" => "from_special",
    starts_from_each_message: "message" => "from_special",
    starts_from_each_option: "option" => "from_special",
    starts_from_each_nested_value: "nested" => "from_special",
}

struct Refused {
    ty: &'static str,
    init: &'static str,
    states: &'static [(&'static str, &'static str, &'static str)],
    declarations: &'static str,
    invariant: &'static str,
    reason: &'static str,
    z3: bool,
}

const UNRANGED: &str = "an Int with no range inside a Set";
const NESTED_MAP: &str = "a Map inside a Set";
const LIST: &str = "a List has no declared longest length";

#[test]
fn a_type_with_no_start_predicate_is_refused_at_its_state() {
    let row = |ty, init, reason, z3| Refused {
        ty,
        init,
        states: &[],
        declarations: "",
        invariant: "",
        reason,
        z3,
    };
    let rows = [
        row("List(Int)", "[]", LIST, false),
        row("Set(Int)", "{}", UNRANGED, true),
        row("Map(Int, Bool)", "{:}", UNRANGED, true),
        row("Set(Map(0..1, Bool))", "{}", NESTED_MAP, true),
        row("Map(0..1, Holder)", "{:}", LIST, false),
        Refused {
            states: &[("other", "List(Int)", "[]")],
            ..row("Set(Int)", "{}", UNRANGED, false)
        },
        Refused {
            states: &[("name", "String", "\"a\"")],
            ..row("Set(Int)", "{}", UNRANGED, false)
        },
        Refused {
            invariant: " || \"a\" == \"b\"",
            ..row("Set(Int)", "{}", UNRANGED, false)
        },
        Refused {
            states: &[("n", "0..3", "0")],
            invariant: " || int.pow(2, n) >= 1",
            ..row("Set(Int)", "{}", UNRANGED, false)
        },
        Refused {
            declarations: "type Tree {\n  Tree(kids: Set(Tree))\n}\n",
            ..row("Set(Int)", "{}", UNRANGED, false)
        },
    ];
    let temporary = TempDir::new();
    for (index, refused) in rows.iter().enumerate() {
        let path = temporary.0.join(format!("refused_{index}.tal"));
        let states = refused
            .states
            .iter()
            .map(|(name, ty, _)| format!("state {name}: {ty}\n"))
            .collect::<String>();
        let inits = refused
            .states
            .iter()
            .map(|(name, _, value)| format!("  {name} = {value}\n"))
            .collect::<String>();
        let source = format!(
            "state flag: Bool\nstate held: {}\n{states}init {{\n  flag = False\n  held = {}\n\
             {inits}}}\nstep {{ next {{ flag' = !flag }} }}\n\
             invariant ok {{ flag || !flag{} }}\nspec main {{}}\n\
             type Holder {{\n  Holder(items: List(Int))\n}}\n{}",
            refused.ty, refused.init, refused.invariant, refused.declarations
        );
        fs::write(&path, &source).unwrap();
        let path = path.to_string_lossy().to_string();
        let (code, report, text) =
            talia_check(&path, &["--engine", "apalache", "--inductive", "ok"]);
        assert_eq!(code, Some(1), "{source}\n{text}");
        let result = job(&report, "ok", "apalache");
        assert_eq!(result["actual"], "ToolError", "{source}\n{result:#}");
        assert_eq!(result["matched"], false, "{result:#}");
        let error = result["error"].as_str().unwrap();
        let expected = format!(
            "{path}:2:1: {}: the state held has the type {}, and {}",
            trace::APALACHE_INDUCTIVE_REFUSAL,
            refused.ty,
            refused.reason
        );
        assert!(
            error.starts_with(&expected),
            "{source}\n{expected}\n{error}"
        );
        let end = if refused.z3 {
            "; --engine symbolic --inductive refuses none of the types of this model (it can \
             still refuse an expression)"
        } else {
            "; this version of Talia has no inductive check of this model"
        };
        assert!(error.ends_with(end), "{source}\n{error}");
        assert!(text.contains(trace::APALACHE_INDUCTIVE_REFUSAL), "{text}");
        if refused.z3 && !support::skip_without("Z3", symbolic::solver::discover().is_ok(), &path) {
            let (code, report, text) =
                talia_check(&path, &["--engine", "symbolic", "--inductive", "ok"]);
            let proved = job(&report, "ok", "symbolic");
            assert_eq!(
                proved["actual"], "InductiveHolds",
                "{source}\n{proved:#}\n{text}"
            );
            assert_eq!(code, Some(0), "{source}\n{text}");
        }
    }
}

#[test]
fn each_run_starts_from_the_predicate_of_its_config() {
    let Some(real) = apalache() else {
        support::skip_without(
            "Apalache",
            false,
            "each_run_starts_from_the_predicate_of_its_config",
        );
        return;
    };
    let temporary = TempDir::new();
    let log = temporary.0.join("apalache.log");
    let wrapper = temporary.0.join("apalache-wrapper");
    fs::write(
        &wrapper,
        format!(
            "#!/bin/sh\nconfig=$(echo \"$*\" | sed 's/.*--config=\\([^ ]*\\).*/\\1/')\n\
             echo \"=== $*\" >> '{log}'\ncat \"$config\" >> '{log}'\n\
             '{real}' \"$@\" > output.txt 2>&1\nstatus=$?\ncat output.txt >> '{log}'\n\
             cat output.txt\nexit $status\n",
            log = log.display(),
            real = real.display()
        ),
    )
    .unwrap();
    let mut permissions = fs::metadata(&wrapper).unwrap().permissions();
    std::os::unix::fs::PermissionsExt::set_mode(&mut permissions, 0o755);
    fs::set_permissions(&wrapper, permissions).unwrap();
    let wrapper = wrapper.to_string_lossy().to_string();
    let (code, report, text) = talia_check_with(
        super::tool_apalache_inductive::INDUCTION,
        &[
            "--engine",
            "apalache",
            "--inductive",
            "true_but_not_inductive",
        ],
        &[("TALIA_APALACHE", &wrapper)],
    );
    assert_eq!(code, Some(1), "{text}");
    assert_replayed_cti(job(&report, "true_but_not_inductive", "apalache"));
    let log = fs::read_to_string(&log).unwrap();
    let runs = log.split("=== ").skip(1).collect::<Vec<_>>();
    assert_eq!(runs.len(), 4, "{log}");
    for run in runs {
        assert!(!run.contains("SPECIFICATION"), "{run}");
        let (init, length) = if run.contains("--length=0") {
            ("Init", 0)
        } else {
            ("TaliaInductiveStart_", 1)
        };
        assert!(run.contains(&format!("--length={length}")), "{run}");
        assert!(run.contains(&format!("\nINIT {init}")), "{run}");
        assert!(run.contains("\nNEXT Next\n"), "{run}");
        assert!(
            run.contains(&format!("{}{init}", trace::APALACHE_INIT_LINE)),
            "{run}"
        );
        assert!(
            run.contains(&format!("{}Next ", trace::APALACHE_NEXT_LINE)),
            "{run}"
        );
    }
}

#[test]
fn a_run_with_no_predicate_in_its_log_is_no_proof() {
    let temporary = TempDir::new();
    let fake = temporary.0.join("fake-apalache");
    fs::write(&fake, "#!/bin/sh\necho 'The outcome is: NoError'\nexit 0\n").unwrap();
    let mut permissions = fs::metadata(&fake).unwrap().permissions();
    std::os::unix::fs::PermissionsExt::set_mode(&mut permissions, 0o755);
    fs::set_permissions(&fake, permissions).unwrap();
    let fake = fake.to_string_lossy().to_string();
    let (code, report, text) = talia_check_with(
        super::tool_apalache_inductive::INDUCTION,
        &["--engine", "apalache", "--inductive", "strengthened"],
        &[("TALIA_APALACHE", &fake)],
    );
    assert_eq!(code, Some(1), "{text}");
    let refused = job(&report, "strengthened", "apalache");
    assert_eq!(refused["actual"], "ToolError", "{refused:#}");
    assert_eq!(
        refused["error"],
        format!(
            "Apalache did not report \"{}Init\": the run may not have started where \
             --inductive needs it, so it is no result",
            trace::APALACHE_INIT_LINE
        ),
        "{refused:#}"
    );
    assert!(!text.contains("inductive: proved"), "{text}");
}
