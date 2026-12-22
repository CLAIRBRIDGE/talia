use super::mapped_alone::{STEP, compiled, entry, module};
use std::process::Command;

const FORMS: [(&str, &str); 2] = [("plain", "a"), ("indexed", "cs")];

const FN_PRIME: &str = "a fn cannot read the state after the step; prime the call instead:";

const NO_ARGUMENTS: &str =
    "{i}.f() has no arguments, so it is not primed; declare derived {i}.f = ... and write {i}.f'";

const RUNTIME_TEXT: &str =
    "Talia main.tal:18:18: map literal repeats a key; first key at main.tal:18:11";

const OVERLAP: &str =
    "pub action other {\n  require n == 0\n  next {\n    n' = 1\n    n' = 2\n  }\n}\n";

const CASES: [(&str, &str, &str, &str); 11] = [
    (
        "state_line",
        "pub action other {\n  n\n}\n",
        "11:3",
        "{i}.n is not an action",
    ),
    (
        "derived_line",
        "derived d = n + 1\n\npub action other {\n  d\n}\n",
        "13:3",
        "{i}.d is not an action",
    ),
    (
        "fn_prime",
        "fn f() -> Bool { n' == 1 }\n",
        "10:18",
        "{prime} {i}.f()'",
    ),
    (
        "fn_prime_parameter",
        "fn f(k: Int) -> Bool { n' == k }\n",
        "10:24",
        "{prime} {i}.f(k)'",
    ),
    (
        "fn_prime_parameter_named_like_the_index",
        "fn f(i: Int) -> Bool { n' == i }\n",
        "10:24",
        "{prime} {i}.f(i)'",
    ),
    (
        "reach_reads_step_invariant",
        "invariant moved { n' >= n }\n\nreach r { moved }\n",
        "12:11",
        "reach checks states, not steps; {i}.moved is a step invariant, so a property that reads it is an invariant",
    ),
    (
        "primed_fn_name",
        "fn f(k: Int) -> Int { n + k }\n\ninvariant p { f'(1) == 1 }\n",
        "12:15",
        "{i}.f is a function and has no next state; only its result changes; write {i}.f(1)'",
    ),
    (
        "two_primes",
        "invariant tp { (n')' == 1 }\n",
        "10:16",
        "{i}.n'' has two primes; a property reads one step, so write {i}.n'",
    ),
    (
        "primed_call_without_arguments",
        "fn f() -> Int { n }\n\ninvariant p { f()' == 1 }\n",
        "12:15",
        NO_ARGUMENTS,
    ),
    (
        "enabled_without_arguments",
        "invariant e { enabled go }\n",
        "10:15",
        "enabled {i}.go needs arguments; for some instance write any k in 1 .. 2 { enabled {i}.go(k) }",
    ),
    (
        "whole_state_write_type",
        "update bad() { n' = if True { True } else { False } }\n",
        "10:16",
        "incompatible types: Int and Bool",
    ),
];

#[test]
fn the_plain_and_the_indexed_instance_give_one_text_and_place() {
    let mut wrong = Vec::new();
    for (case, body, place, text) in CASES {
        for (form, instance) in FORMS {
            let result = compiled(entry(form, false, ""), module(body, STEP));
            let text = text.replace("{prime}", FN_PRIME).replace("{i}", instance);
            let expected = format!("cell.tal[main.tal::{instance}]:{place}: {text}");
            if result != expected {
                wrong.push(format!("{case} {form}: {result}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_place_keeps_its_file_names_when_an_entry_name_is_ambiguous() {
    let body = format!("{OVERLAP}\nfn cell() -> Int {{ 1 }}\n");
    for (form, instance) in FORMS {
        let main = entry(form, false, "fn cell() -> Int { 1 }\n\n");
        let at = format!("cell.tal[main.tal::{instance}]");
        assert_eq!(
            compiled(main, module(&body, STEP)),
            format!("{at}:14:5: overlapping updates to {instance}.n; first write at {at}:13:5"),
            "{form}"
        );
    }
}

#[test]
fn a_runtime_error_keeps_its_file_names_on_native() {
    let folder = crate::support::test_folder("indexed_texts_runtime");
    std::fs::create_dir_all(&folder).unwrap();
    let main = "use cell\n\ninst a = cell()\n\nstate x: 0..3\n\nstate m: Map(Int, Int)\n\ninit {\n  x = 0\n  m = {:}\n}\n\naction bump {\n  require x < 3\n  next {\n    x' = x + 1\n    m' = {x: 10, 1: 20}\n  }\n}\n\nstep {\n  choose {\n    bump\n    choose k in 1..2 { a.go(k) }\n  }\n}\n\nspec main {\n  allow Deadlock\n}\n";
    std::fs::write(folder.join("main.tal"), main).unwrap();
    std::fs::write(folder.join("cell.tal"), module("", STEP)).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(&folder)
        .args(["check", "main.tal"])
        .args(["--engine", "native", "--workers", "1", "--timeout", "120"])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(text.contains(RUNTIME_TEXT), "{text}");
    assert!(!text.contains("main.main.tal"), "{text}");
}
