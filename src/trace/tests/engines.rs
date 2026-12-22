use super::*;

#[cfg(unix)]
#[test]
fn external_engine_launches_receive_their_budget_without_starting_an_engine() {
    let temporary = TempDir::new().unwrap();
    let launcher = temporary.0.join("capture-launch.sh");
    executable_script(
        &launcher,
        "#!/bin/sh\nprintf '%s\\n' \"$JVM_ARGS\"\nprintf '%s\\n' \"$*\"\ncat \"/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)/memory.max\" 2>/dev/null || echo none\n",
    );
    let apalache = run_apalache_command(
        &launcher.to_string_lossy(),
        &[],
        &temporary.0,
        Duration::from_secs(5),
        JvmBudget {
            total_mb: 640,
            heap_mb: 480,
            direct_mb: 160,
        },
    )
    .unwrap();
    assert!(
        apalache
            .output
            .contains("-Xmx480m -XX:MaxDirectMemorySize=160m"),
        "{}",
        apalache.output
    );
    let note = apalache_memory_note();
    if !crate::test_tools::skip_optional(
        "systemd-run",
        note.is_none(),
        "external_engine_launches_receive_their_budget_without_starting_an_engine",
    ) {
        assert_eq!(
            apalache.output.lines().nth(2),
            Some((640u64 * 1024 * 1024).to_string().as_str()),
            "{}",
            apalache.output
        );
    } else {
        eprintln!("the OS memory limit is not available: {}", note.unwrap());
    }

    let (_checked, build) = simple();
    let result = run_tlc_job(
        &launcher.to_string_lossy(),
        &temporary.0.join("unused.jar"),
        &build,
        &build.jobs[0],
        &temporary.0,
        Duration::from_secs(5),
        JvmBudget {
            total_mb: 400,
            heap_mb: 300,
            direct_mb: 100,
        },
        TlcExecutionOptions::default(),
    )
    .unwrap();
    assert!(result.output.contains("-Xmx300m"), "{}", result.output);
    assert!(
        result.output.contains("-XX:MaxDirectMemorySize=100m"),
        "{}",
        result.output
    );
}

#[cfg(unix)]
#[test]
fn apalache_launch_with_a_memory_budget_keeps_the_java_stack() {
    let temporary = TempDir::new().unwrap();
    let launcher = temporary.0.join("capture-jvm-args.sh");
    executable_script(&launcher, "#!/bin/sh\nprintf '%s\\n' \"$JVM_ARGS\"\n");
    let apalache = run_apalache_command(
        &launcher.to_string_lossy(),
        &[],
        &temporary.0,
        Duration::from_secs(5),
        JvmBudget {
            total_mb: 2048,
            heap_mb: 1024,
            direct_mb: 1024,
        },
    )
    .unwrap();
    let arguments = apalache.output.lines().next().unwrap_or_default();
    let expected_stack = std::env::var("JVM_ARGS")
        .ok()
        .and_then(|configured| {
            configured
                .split_ascii_whitespace()
                .rfind(|argument| argument.starts_with("-Xss"))
                .map(String::from)
        })
        .unwrap_or_else(|| crate::tooling::java_stack_argument().to_string());
    assert!(
        arguments.contains("-Xmx1024m -XX:MaxDirectMemorySize=1024m"),
        "{arguments}"
    );
    assert!(
        arguments
            .split_ascii_whitespace()
            .any(|argument| argument == expected_stack),
        "{arguments}"
    );
}

#[test]
fn apalache_memory_exhaustion_is_an_inconclusive_memory_limit() {
    let (_checked, build) = simple();
    let job = &build.jobs[0];
    let result = |output: &str, signal: Option<i32>, os_memory_limit: bool| CommandResult {
        returncode: signal.is_none().then_some(1),
        timed_out: false,
        interrupted: false,
        output: output.into(),
        signal,
        memory_limit_mb: Some(2048),
        os_memory_limit,
    };
    let limit = Some("Apalache exceeded its memory limit of 2048 MB".to_string());
    assert_eq!(
        classify_apalache(
            &result("java.lang.OutOfMemoryError: Java heap space", None, false),
            job,
            &[],
        ),
        (Actual::Timeout, limit.clone())
    );
    assert_eq!(
        classify_apalache(&result("", Some(SIGKILL), true), job, &[]),
        (Actual::Timeout, limit)
    );
    assert_eq!(
        classify_apalache(&result("", Some(SIGKILL), false), job, &[]),
        (
            Actual::ToolError,
            Some("Apalache exited with no status".into())
        )
    );
}

#[test]
fn apalache_own_heap_message_is_an_inconclusive_memory_limit() {
    let (_checked, build) = simple();
    let result = CommandResult {
        returncode: Some(255),
        timed_out: false,
        interrupted: false,
        output: "Ran out of heap memory (max JVM memory: 1073741824)               E@20:58:38.542\nEXITCODE: ERROR (255)\n".into(),
        signal: None,
        memory_limit_mb: Some(2048),
        os_memory_limit: true,
    };
    assert_eq!(
        classify_apalache(&result, &build.jobs[0], &[]),
        (
            Actual::Timeout,
            Some("Apalache exceeded its memory limit of 2048 MB".into())
        )
    );
}

#[test]
fn apalache_memory_messages_count_only_at_the_start_of_a_line() {
    let (_checked, build) = simple();
    let result = |output: &str| CommandResult {
        returncode: Some(255),
        timed_out: false,
        interrupted: false,
        output: output.into(),
        signal: None,
        memory_limit_mb: Some(2048),
        os_memory_limit: true,
    };
    let limit = (
        Actual::Timeout,
        Some("Apalache exceeded its memory limit of 2048 MB".to_string()),
    );
    for output in [
        "Exception in thread \"main\" java.lang.OutOfMemoryError: Java heap space\n",
        "java.lang.OutOfMemoryError\n",
        "PASS #13: BoundedChecker\nRan out of heap memory: Java heap space    E@20:18:22.889\n",
    ] {
        assert_eq!(
            classify_apalache(&result(output), &build.jobs[0], &[]),
            limit,
            "{output}"
        );
    }
    for output in [
        "State 1: x = \"Ran out of heap memory\"\nEXITCODE: ERROR (255)\n",
        "[Model.tla:3:1]: msg = \"java.lang.OutOfMemoryError: Java heap space\"\n",
    ] {
        assert_ne!(
            classify_apalache(&result(output), &build.jobs[0], &[]),
            limit,
            "{output}"
        );
    }
}

#[test]
fn apalache_exit_zero_is_success_without_version_specific_summary_text() {
    let (_checked, build) = simple();
    let mut job = build.jobs[0].clone();
    let result = CommandResult {
        returncode: Some(0),
        timed_out: false,
        interrupted: false,
        output: "new Apalache summary format".into(),
        signal: None,
        memory_limit_mb: None,
        os_memory_limit: false,
    };
    assert_eq!(
        classify_apalache(&result, &job, &[]),
        (Actual::BoundedHolds, None)
    );
    job.kind = "reach".into();
    assert_eq!(
        classify_apalache(&result, &job, &[]),
        (Actual::BoundedUnreachable, None)
    );
}

#[test]
fn apalache_range_error_is_a_refusal_at_the_place_of_the_range() {
    let (_checked, mut build) = simple();
    build.module = "Model".into();
    build.source = [
        "---- MODULE Model ----",
        "def_p == (\\E b \\in (v_n .. 2): (b = 2))",
        "def_q ==",
        "  {b + a : b \\in ((a + v_n) ..",
        "  2)} \\cup (v_n .. 20) \\cup (v_m .. 3)",
        "====",
    ]
    .join("\n");
    let place = |line, column| Span {
        file: "m.tal".into(),
        line,
        column,
        start: 0,
        end: 0,
        node: None,
    };
    build.ranges = vec![
        ("v_n..2".into(), place(5, 24)),
        ("(a+v_n)..2".into(), place(6, 30)),
        ("v_m..3".into(), place(6, 50)),
    ];
    let form = "not supported on the Apalache engine yet: a range whose bound is not a constant, in a form where Apalache builds the set";
    let apalache =
        "Input error (see the manual): Expected a constant integer range in [ .. ], found x";
    let refusal = |build: &Build, line: String| {
        apalache_ranges::refusal((Actual::ToolError, Some(line)), build)
            .1
            .unwrap()
    };
    assert_eq!(
        refusal(&build, format!("Model.tla:2:21-2:28: {apalache}")),
        format!("Talia m.tal:5:24: {form}")
    );
    assert_eq!(
        refusal(&build, format!("Model.tla:4:3-5:39: {apalache}")),
        format!(
            "Talia m.tal:6:30: {form}; Apalache names a formula with more such ranges, at 6:50"
        )
    );
    assert_eq!(
        refusal(&build, format!("Model.tla:1:1-1:4: {apalache}")),
        format!("{form} (Model.tla:1:1-1:4: {apalache})")
    );
    build.ranges.push(("v_n..2".into(), place(9, 12)));
    build.ranges[0].1.start = 40;
    build.ranges[3].1.start = 90;
    let declaration = |start| Span {
        start,
        ..place(1, 1)
    };
    build.mappings = vec![
        (2, "p".into(), declaration(30)),
        (3, "q".into(), declaration(60)),
    ];
    build.declarations = vec![
        ("p".into(), "def_p".into(), declaration(30)),
        ("q".into(), "def_q".into(), declaration(60)),
    ];
    assert_eq!(
        refusal(&build, format!("Model.tla:2:21-2:28: {apalache}")),
        format!("Talia m.tal:5:24: {form}")
    );
    let other = "Model.tla:2:21-2:28: Annotation required.".to_string();
    assert_eq!(refusal(&build, other.clone()), other);
}

#[cfg(unix)]
#[test]
fn java_probe_timeout_names_the_tool() {
    let temporary = TempDir::new().unwrap();
    let launcher = temporary.0.join("java.sh");
    executable_script(&launcher, "#!/bin/sh\nsleep 20\n");
    let started = Instant::now();
    let error = tool_output(
        &launcher,
        &["-version".into()],
        Duration::from_millis(50),
        "Java version probe",
    )
    .unwrap_err();
    assert!(error.contains("Java version probe"), "{error}");
    assert!(error.contains("timed out"), "{error}");
    assert!(started.elapsed() < Duration::from_secs(2));
}

#[cfg(unix)]
#[test]
fn output_pipes_have_a_deadline_after_the_tool_exits() {
    let temporary = TempDir::new().unwrap();
    let launcher = temporary.0.join("held-pipe.sh");
    for (redirect, stream) in [("2>/dev/null", "stdout"), (">/dev/null", "stderr")] {
        executable_script(
            &launcher,
            &format!("#!/bin/sh\nsleep 20 {redirect} &\nexit 0\n"),
        );
        let started = Instant::now();
        let error = match run_command(
            &launcher.to_string_lossy(),
            &[],
            &temporary.0,
            Duration::from_millis(100),
            "TLC",
        ) {
            Err(error) => error,
            Ok(_) => panic!("an inherited {stream} pipe must not exceed the deadline"),
        };
        assert!(
            error.contains("TLC") && error.contains(stream) && error.contains("deadline"),
            "{error}"
        );
        assert!(started.elapsed() < Duration::from_secs(2));
    }
}

#[test]
fn apalache_budget_keeps_the_users_jvm_arguments_before_its_sizes() {
    let memory = JvmBudget {
        total_mb: 2048,
        heap_mb: 1024,
        direct_mb: 1024,
    };
    assert_eq!(
        apalache_budget_arguments("", memory),
        format!(
            "-Xmx1024m -XX:MaxDirectMemorySize=1024m {}",
            crate::tooling::java_stack_argument()
        )
    );
    assert_eq!(
        apalache_budget_arguments(" -XX:+UseG1GC -Xmx9g -Xss512m ", memory),
        "-XX:+UseG1GC -Xmx9g -Xss512m -Xmx1024m -XX:MaxDirectMemorySize=1024m -Xss512m"
    );
}
