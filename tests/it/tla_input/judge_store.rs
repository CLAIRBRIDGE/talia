use super::*;

fn script() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/tlc-store.sh")
}

pub(super) fn folder() -> Option<PathBuf> {
    std::env::var_os("TALIA_TLA_JUDGE_STORE")
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
}

pub(super) fn use_store(command: &mut Command) {
    if folder().is_none() {
        return;
    }
    let real = std::env::var_os("TALIA_JAVA")
        .filter(|value| !value.is_empty())
        .unwrap_or_else(|| "java".into());
    command
        .env("TALIA_JAVA", script())
        .env("TALIA_TLA_JUDGE_JAVA", real);
}

pub(super) fn counts(store: &Path, from: usize) -> (usize, usize, usize) {
    let log = std::fs::read_to_string(store.join("log")).unwrap_or_default();
    let lines: Vec<&str> = log.lines().skip(from).collect();
    let count = |kind: &str| {
        lines
            .iter()
            .filter(|line| line.split(' ').next() == Some(kind))
            .count()
    };
    (
        count("hit"),
        count("miss") + count("miss-not-stored"),
        count("version-miss") + count("version-miss-not-stored"),
    )
}

pub(super) fn log_lines(store: &Path) -> usize {
    std::fs::read_to_string(store.join("log"))
        .unwrap_or_default()
        .lines()
        .count()
}

#[cfg(unix)]
#[test]
fn a_stored_tlc_answer_is_used_only_for_the_same_bytes() {
    use std::os::unix::fs::PermissionsExt;
    let base = new_folder("judge-store");
    let store = base.join("store");
    std::fs::create_dir_all(&base).unwrap();
    let java = base.join("java");
    let starts = base.join("starts");
    std::fs::write(
        &java,
        "#!/bin/sh\necho start >> \"$STARTS\"\n\
         if [ \"$1\" = -version ]; then echo 'openjdk version \"21.0.13\"' >&2; exit 0; fi\n\
         echo \"Model checking completed. No error has been found.\"\n\
         echo \"7 states generated, 3 distinct states found, 0 states left on queue.\"\n\
         exit 0\n",
    )
    .unwrap();
    std::fs::set_permissions(&java, std::fs::Permissions::from_mode(0o755)).unwrap();
    let jar = base.join("tlc.jar");
    std::fs::write(&jar, "jar 1").unwrap();
    let run_folder = |label: &str, cfg: &str, other: &str| {
        let run = base.join(label);
        std::fs::create_dir_all(&run).unwrap();
        std::fs::write(run.join("Spec.tla"), "---- MODULE Spec ----\n====\n").unwrap();
        std::fs::write(run.join("Other.tla"), other).unwrap();
        std::fs::write(run.join("judge.cfg"), cfg).unwrap();
        run
    };
    let call = |run: &Path, args: &[String]| {
        let output = Command::new(script())
            .current_dir(run)
            .args(args)
            .env("TALIA_TLA_JUDGE_STORE", &store)
            .env("TALIA_TLA_JUDGE_JAVA", &java)
            .env("STARTS", &starts)
            .output()
            .unwrap();
        let started = std::fs::read_to_string(&starts)
            .unwrap_or_default()
            .lines()
            .count();
        (output, started)
    };
    let tlc_args = |run: &Path| -> Vec<String> {
        let run = run.display();
        vec![
            "-Xss4m".into(),
            "-Xmx512m".into(),
            format!("-Djava.io.tmpdir={run}"),
            "-cp".into(),
            jar.display().to_string(),
            "tlc2.TLC".into(),
            "-workers".into(),
            "2".into(),
            "-metadir".into(),
            format!("{run}/states"),
            "-config".into(),
            "judge.cfg".into(),
            "Spec.tla".into(),
        ]
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let other = "---- MODULE Other ----\n====\n";

    let first = run_folder("run1", cfg, other);
    let (output, started) = call(&first, &tlc_args(&first));
    assert_eq!(started, 1, "a miss starts java");
    assert_eq!(output.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(stdout.contains("3 distinct states found"), "{stdout}");

    let second = run_folder("run2", cfg, other);
    let (output, started) = call(&second, &tlc_args(&second));
    assert_eq!(started, 1, "a hit starts no java");
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&output.stdout), stdout);

    let version = vec!["-version".to_string()];
    let (_, started) = call(&second, &version);
    assert_eq!(started, 2);
    let (output, started) = call(&second, &version);
    assert_eq!(started, 2, "a stored version probe starts no java");
    assert!(String::from_utf8_lossy(&output.stderr).contains("21.0.13"));

    let changed = run_folder("run3", "INIT Init\nNEXT Next\nINVARIANT Inw\n", other);
    let (_, started) = call(&changed, &tlc_args(&changed));
    assert_eq!(started, 3, "a changed cfg byte is a miss");

    let module = run_folder("run4", cfg, "---- MODULE Other ----\n=====\n");
    let (_, started) = call(&module, &tlc_args(&module));
    assert_eq!(started, 4, "a changed module byte is a miss");

    std::fs::write(&jar, "jar 2").unwrap();
    let again = run_folder("run5", cfg, other);
    let (_, started) = call(&again, &tlc_args(&again));
    assert_eq!(started, 5, "a changed jar byte is a miss");

    let mut flags = tlc_args(&again);
    flags[1] = "-Xmx1024m".into();
    let (_, started) = call(&again, &flags);
    assert_eq!(started, 6, "a changed flag is a miss");

    let _ = std::fs::remove_dir_all(&base);
}
