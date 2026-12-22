mod tool_apalache {
    use std::{path::PathBuf, time::Duration};

    use talia_fuzz::{
        corpus, diff,
        run::{Binary, Limits},
    };

    #[test]
    fn replay_fuzz_diff_corpus() {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let path = std::env::var_os("TALIA_FUZZ_BIN")
            .map(PathBuf::from)
            .unwrap_or_else(|| root.join("target/release/talia"));
        let require = std::env::var("TALIA_REQUIRE_TOOLS").is_ok_and(|v| v == "1");
        let missing = [
            (!path.is_file()).then(|| format!("no talia binary at {}", path.display())),
            std::env::var_os("TALIA_TLC_JAR")
                .is_none()
                .then(|| "TALIA_TLC_JAR is not set".to_string()),
            std::env::var_os("TALIA_APALACHE")
                .is_none()
                .then(|| "TALIA_APALACHE is not set".to_string()),
        ];
        let missing: Vec<String> = missing.into_iter().flatten().collect();
        if !missing.is_empty() {
            assert!(!require, "TALIA_REQUIRE_TOOLS=1 and {}", missing.join("; "));
            eprintln!("the corpus replay is left out: {}", missing.join("; "));
            return;
        }
        if std::env::var_os("XDG_RUNTIME_DIR").is_none() {
            // SAFETY: nextest runs each test in its own process, and no thread of this test exists yet.
            unsafe {
                std::env::set_var("XDG_RUNTIME_DIR", format!("/run/user/{}", libc::getuid()))
            };
        }
        let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("fuzz-replay");
        std::fs::create_dir_all(&out).unwrap();
        let options = diff::Options {
            new: Binary {
                label: "new".into(),
                path: path.canonicalize().unwrap(),
            },
            old: None,
            engines: vec!["tlc".into(), "symbolic".into(), "apalache".into()],
            apalache_every: 1,
            limits: Limits {
                cpus: std::env::var("TALIA_FUZZ_CPUS")
                    .ok()
                    .filter(|c| !c.is_empty()),
                ..Limits::default()
            },
            jobs: 3,
            first_seed: 0,
            models: 0,
            out: out.clone(),
            deadline: std::time::Instant::now() + Duration::from_secs(840),
            batch_share: Duration::from_secs(840),
            shrink: Duration::ZERO,
            confirm: false,
            z3: std::env::var_os("TALIA_Z3")
                .map(PathBuf::from)
                .filter(|p| p.is_file()),
            seeds_every: 0,
            inductive_every: 0,
            rewrites: false,
            forms: false,
            family: None,
            min_available_gib: 8.0,
        };
        let (lines, problems) = corpus::replay_all(&options, "");
        for line in &lines {
            eprintln!("{line}");
        }
        let _ = std::fs::remove_dir_all(&out);
        assert!(
            problems.is_empty(),
            "{} of {} cases changed:\n{}",
            problems.len(),
            lines.len(),
            problems.join("\n")
        );
    }
}
