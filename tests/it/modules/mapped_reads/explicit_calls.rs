use super::*;

const PLACES: [(&str, &str, &str); 6] = [
    (
        "derived",
        "derived d = go(1)\n\ninvariant took { d || n >= 0 }\n",
        "10:13",
    ),
    (
        "fn",
        "fn f() -> Bool { go(1) }\n\ninvariant took { f() || n >= 0 }\n",
        "10:18",
    ),
    (
        "reach",
        "reach r { go(1) }\n\ninvariant took { n >= 0 }\n",
        "10:11",
    ),
    (
        "assume",
        "assume a { go(1) }\n\ninvariant took { n >= 0 }\n",
        "10:12",
    ),
    (
        "guard",
        "pub action other {\n  require go(1)\n  next { n' = 2 }\n}\n\ninvariant took { n >= 0 }\n",
        "11:11",
    ),
    (
        "let",
        "pub action other {\n  let b = go(1)\n  require b\n  next { n' = 2 }\n}\n\ninvariant took { n >= 0 }\n",
        "11:11",
    ),
];

#[test]
fn an_explicit_action_call_gives_the_error_of_the_plain_instance_in_every_form() {
    let mut wrong = Vec::new();
    for (place, body, at) in PLACES {
        for (form, _) in FORMS {
            let result = compiled(
                entry(form, true),
                module(form, &format!("{GO_K}\n{body}"), true),
            );
            if !(result.starts_with("cell.tal[")
                && result.ends_with(&format!("]:{at}: {NOT_A_VALUE}")))
            {
                wrong.push(format!("{place} {form}: {result}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn an_explicit_action_call_through_an_instance_gives_the_error_of_the_plain_instance() {
    let mut wrong = Vec::new();
    for (form, path) in [
        ("plain", "a.go(1)"),
        ("indexed", "cs[0].go(1)"),
        ("mapped", "c.go(1)"),
        ("mapped_indexed", "cs[0].go(1)"),
    ] {
        for read in [
            format!("derived e = {path}\n\ninvariant probe_e {{ e || True }}\n\n"),
            format!("fn f() -> Bool {{ {path} }}\n\ninvariant probe_f {{ f() || True }}\n\n"),
        ] {
            let main =
                entry(form, true).replace("invariant probe", &format!("{read}invariant probe"));
            let cell = module(
                form,
                &format!("{GO_K}\ninvariant took {{ n >= 0 }}\n"),
                true,
            );
            let result = compiled(main, cell);
            if !(result.starts_with("main.tal:") && result.ends_with(NOT_A_VALUE)) {
                wrong.push(format!("{form} {read}: {result}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn an_explicit_action_call_in_an_invariant_compiles_in_every_form() {
    let bodies = [
        "invariant took { go(1) || n >= 0 }\n",
        "invariant took { go(1) => n' == 1 }\n",
    ];
    for body in bodies {
        for (form, _) in FORMS {
            let result = compiled(
                entry(form, true),
                module(form, &format!("{GO_K}\n{body}"), true),
            );
            assert_eq!(result, "compiles", "{form} {body}");
        }
    }
}

#[test]
fn a_derived_explicit_call_of_a_mapped_action_is_a_compile_error_on_native() {
    let folder = crate::support::test_folder("mapped_explicit_calls");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("main.tal"), entry("mapped", true)).unwrap();
    let body = format!("{GO_K}\n{}", PLACES[0].1);
    std::fs::write(folder.join("cell.tal"), module("mapped", &body, true)).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(["--engine", "native", "--workers", "2"])
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{error}");
    assert!(
        error.contains(&format!("]:10:13: {NOT_A_VALUE}")),
        "{error}"
    );
}
