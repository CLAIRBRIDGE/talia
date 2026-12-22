use super::*;

pub(super) fn judge_tools() {
    static CHECKED: std::sync::OnceLock<()> = std::sync::OnceLock::new();
    CHECKED.get_or_init(check_judge_tools);
}

fn check_judge_tools() {
    assert!(
        std::env::var_os("TALIA_TEST_JUDGE_RUNNER").is_none(),
        "the census needs real TLC verdicts"
    );
    let (java, _) =
        talia::trace::discover().unwrap_or_else(|error| panic!("census judge setup: {error}"));
    let library = std::env::var_os("TALIA_TLA_LIBRARY")
        .filter(|value| !value.is_empty())
        .expect("census judge setup: set TALIA_TLA_LIBRARY to the reference module directory");
    let library = Path::new(&library);
    assert!(
        [
            "TLAPS.tla",
            "FiniteSetTheorems.tla",
            "NaturalsInduction.tla"
        ]
        .iter()
        .all(|file| library.join(file).is_file()),
        "census judge setup: {library:?} is not the complete reference library"
    );
    let pinned = std::env::var_os("TALIA_TLC_PINNED")
        .filter(|value| !value.is_empty())
        .expect("census judge setup: set TALIA_TLC_PINNED to the pinned TLC 1.8 classpath");
    assert!(
        std::env::split_paths(&pinned).all(|entry| entry.is_absolute() && entry.exists()),
        "census judge setup: TALIA_TLC_PINNED needs absolute paths to existing classpath entries: {pinned:?}"
    );
    let folder = new_folder("census-preflight");
    std::fs::create_dir(&folder).unwrap();
    let tla = folder.join("CensusPreflight.tla");
    let cfg = folder.join("CensusPreflight.cfg");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
    let probe = |extra, definition, tail, judge| {
        std::fs::write(
            &tla,
            format!(
                "---- MODULE CensusPreflight ----\nEXTENDS TLAPS{extra}\n\
                 VARIABLE x\nInit == x = {definition}\nNext == UNCHANGED x\n====\n{tail}"
            ),
        )
        .unwrap();
        let output = talia(&[
            "check",
            tla.to_str().unwrap(),
            "--cfg",
            cfg.to_str().unwrap(),
            "--engine",
            "parity",
            "--json",
            "--workers",
            "1",
            "--memory-limit",
            "512",
            "--timeout",
            "20",
        ]);
        let report = serde_json::from_slice::<serde_json::Value>(&output.stdout).ok();
        assert!(
            output.status.success()
                && report.as_ref().is_some_and(|report| {
                    report["judge"] == judge
                        && report["equal"] == true
                        && report["rows"][0]["tlc"]["verdict"] == "holds"
                        && report["rows"][0]["tlc"]["states"] == 1
                }),
            "census judge setup ({judge}): {}\n{}",
            String::from_utf8_lossy(&output.stderr),
            String::from_utf8_lossy(&output.stdout)
        );
        eprintln!("Census judge preflight: {judge} resolved TLAPS and checked one state");
    };
    probe("", "0", "", talia::tla_input::judge::RELEASED);
    probe(
        ", CensusPreflightValue",
        "Value",
        "---- MODULE CensusPreflightValue ----\nValue == 0\n====\n",
        talia::tla_input::judge::PINNED,
    );
    std::fs::write(
        &tla,
        "---- MODULE CensusPreflight ----\nEXTENDS TLAPS, IOUtils\nVARIABLE x\n\
         Init == x = IOEnv[\"TALIA_CENSUS_PREFLIGHT\"]\nNext == UNCHANGED x\n\
         Inv == x = \"community-loaded\"\n====\n",
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let output = Command::new(java)
        .current_dir(&folder)
        .env("TALIA_CENSUS_PREFLIGHT", "community-loaded")
        .arg("-Xmx512m")
        .arg("-XX:+UseParallelGC")
        .arg(format!("-DTLA-Library={}", library.display()))
        .arg("-cp")
        .arg(pinned)
        .args([
            "tlc2.TLC",
            "-workers",
            "1",
            "-config",
            "CensusPreflight.cfg",
            "CensusPreflight.tla",
        ])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success()
            && stdout.contains("Model checking completed. No error has been found.")
            && stdout.contains(", 1 distinct states found"),
        "census judge setup (pinned CommunityModules override):\n{stdout}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    eprintln!("Census judge preflight: the pinned CommunityModules Java override ran");
    std::fs::remove_dir_all(folder).unwrap();
}
