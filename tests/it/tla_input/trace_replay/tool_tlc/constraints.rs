use super::*;

type Case = (
    &'static str,
    &'static str,
    &'static str,
    Option<&'static str>,
    &'static [&'static str],
    &'static str,
    bool,
);

const CASES: [Case; 11] = [
    (
        "B1: the only successor of x = 1 fails the ACTION_CONSTRAINT",
        "x < 2 /\\ x' = x + 1",
        "ACTION_CONSTRAINT Small",
        None,
        &["0", "1", "2"],
        "holds",
        false,
    ),
    (
        "B1, one state earlier: x = 1 has a successor",
        "x < 2 /\\ x' = x + 1",
        "ACTION_CONSTRAINT Small",
        None,
        &["0", "1"],
        "holds",
        false,
    ),
    (
        "the last state fails the CONSTRAINT",
        "x < 2 /\\ x' = x + 1",
        "CONSTRAINT Low",
        None,
        &["0", "1", "2"],
        "holds",
        false,
    ),
    (
        "the only successor is the state itself",
        "x' = x",
        "",
        None,
        &["0"],
        "holds",
        false,
    ),
    (
        "a deadlock (control)",
        "x < 2 /\\ x' = x + 1",
        "",
        None,
        &["0", "1", "2"],
        "deadlock",
        true,
    ),
    (
        "a deadlock under an ACTION_CONSTRAINT that allows the last step (control)",
        "x < 2 /\\ x' = x + 1",
        "ACTION_CONSTRAINT Wide",
        None,
        &["0", "1", "2"],
        "deadlock",
        true,
    ),
    (
        "an invariant broken by a successor that the ACTION_CONSTRAINT forbids",
        "x < 3 /\\ x' = x + 1",
        "ACTION_CONSTRAINT Small\nINVARIANT Below",
        Some("Below"),
        &["0", "1", "2"],
        "violated",
        true,
    ),
    (
        "an invariant broken by a successor that fails the CONSTRAINT",
        "x < 3 /\\ x' = x + 1",
        "CONSTRAINT Low\nINVARIANT Below",
        Some("Below"),
        &["0", "1", "2"],
        "violated",
        true,
    ),
    (
        "an invariant broken one step after a successor that the search does not expand",
        "x < 3 /\\ x' = x + 1",
        "ACTION_CONSTRAINT Small\nINVARIANT Tiny",
        Some("Tiny"),
        &["0", "1", "2", "3"],
        "holds",
        false,
    ),
    (
        "a deadlock whose step to \"dead\" the ACTION_CONSTRAINT forbids (x' > x)",
        "x < 2 /\\ x' = x + 1",
        "ACTION_CONSTRAINT Up",
        None,
        &["0", "1", "2"],
        "deadlock",
        true,
    ),
    (
        "an invariant broken one step after a state outside the CONSTRAINT",
        "x < 3 /\\ x' = x + 1",
        "CONSTRAINT Low\nINVARIANT Tiny",
        Some("Tiny"),
        &["0", "1", "2", "3"],
        "holds",
        false,
    ),
];

#[test]
fn constrained_traces_are_accepted_exactly_where_tlc_reports_the_violation() {
    super::mutants::require_tlc(
        "constrained_traces_are_accepted_exactly_where_tlc_reports_the_violation",
    );
    let folder = new_folder("replay-constraints");
    let mut lines = Vec::new();
    for (at, (label, next, cfg_lines, invariant, trace, tlc, accepted)) in CASES.iter().enumerate()
    {
        let dir = folder.join(format!("case{at}"));
        std::fs::create_dir_all(&dir).unwrap();
        let tla = dir.join("Count.tla");
        std::fs::write(
            &tla,
            format!(
                "---- MODULE Count ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
                 Next == {next}\nSmall == x' < 2\nWide == x' < 3\nLow == x < 2\n\
                 Below == x < 2\nTiny == x < 3\nUp == x' > x\n====\n"
            ),
        )
        .unwrap();
        let cfg_text = format!("INIT Init\nNEXT Next\n{cfg_lines}\n");
        let cfg = dir.join("Count.cfg");
        std::fs::write(&cfg, &cfg_text).unwrap();
        let options = talia::tla_input::judge::Options {
            talia: PathBuf::from(env!("CARGO_BIN_EXE_talia")),
            workers: 1,
            timeout: std::time::Duration::from_secs(120),
            tlc_heap_mb: 1024,
            force_isolated: false,
        };
        let original = talia::tla_input::judge::tlc_alone(&tla, &cfg_text, &options, None)
            .unwrap()
            .verdict;
        let replay = Replay {
            tla: tla.clone(),
            cfg: talia::tla_input::read_cfg(&cfg).unwrap(),
            declare: Vec::new(),
            init: "Init".into(),
            next: "Next".into(),
            variables: vec!["x".into()],
            states: trace.iter().map(|value| vec![value.to_string()]).collect(),
            end: invariant.map_or(End::Deadlock, |name| End::Invariant(name.into())),
        };
        let outcome = replay.run().unwrap();
        let got = module::accepted(&outcome);
        eprintln!(
            "{label}: TLC on the original {original}; the replay of {trace:?}: {} ({} {:?})",
            if got { "accepted" } else { "rejected" },
            outcome.verdict,
            outcome.states
        );
        if original != *tlc || got != *accepted {
            lines.push(format!(
                "{label}: TLC {original} (expected {tlc}); accepted {got} (expected {accepted})\n{}",
                replay.module()
            ));
        }
    }
    let _ = std::fs::remove_dir_all(&folder);
    assert!(lines.is_empty(), "{}", lines.join("\n"));
}
