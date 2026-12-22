use std::process::{Command, Output};

const MODELS: &str = "tests/fixtures/name_order";

fn talia(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(arguments)
        .env_remove("TALIA_NATIVE_DIAG")
        .output()
        .unwrap()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn a_string_that_tlc_places_by_itself_is_an_error_with_its_reason() {
    let cases: &[(&str, &str, &str, &str)] = &[
        (
            "keyword",
            "the string \"IF\" cannot take part in Talia's order of names: it is a TLA+ keyword: \
             TLC places it where the TLA+ text uses the keyword, and your model does not \
             decide that place.",
            "keyword.tal:2:",
            "help: use another string",
        ),
        (
            "operator",
            "the string \"+\" cannot take part in Talia's order of names: TLC knows this name \
             before it reads any module, so it has a fixed place in TLC's order of names.",
            "operator.tal:2:",
            "help: use another string",
        ),
        (
            "refused_keyword",
            "the string \"THEOREM\" cannot take part in Talia's order of names: it is a TLA+ \
             keyword: Talia orders a string of this form as a TLA+ name, and TLA+ does not \
             accept this keyword as a name.",
            "refused_keyword.tal:2:",
            "help: use another string",
        ),
        (
            "symbol",
            "the string \":\" cannot take part in Talia's order of names: it has the form of a \
             TLA+ operator symbol, and TLC can place such a symbol where the TLA+ text uses it, \
             not where your model writes it.",
            "symbol.tal:2:",
            "help: use another string",
        ),
        (
            "module_name",
            "the string \"TLC\" cannot take part in Talia's order of names: Talia's TLA+ text \
             can use this name as a module or definition name before the order of names is set.",
            "module_name.tal:2:",
            "help: use another string",
        ),
        (
            "enum_value",
            "the string \"Color_Red\" cannot take part in Talia's order of names: Talia gives \
             this name to the value Red of enum Color in the TLC configuration, which TLC reads \
             before the TLA+ text.",
            "enum_value.tal:6:",
            "help: use another string",
        ),
        (
            "constructor",
            "the constructor Model of type Msg cannot take part in Talia's order of names: \
             Talia's TLA+ text can use this name as a module or definition name before the \
             order of names is set.",
            "constructor.tal:3:",
            "help: rename the constructor",
        ),
    ];
    for (file, reason, place, help) in cases {
        for engine in ["native", "tlc", "symbolic"] {
            let output = talia(&[
                "check",
                &format!("{MODELS}/errors/{file}.tal"),
                "--engine",
                engine,
            ]);
            let text = stderr(&output);
            assert_eq!(output.status.code(), Some(2), "{file} {engine}: {text}");
            assert!(text.contains(reason), "{file} {engine}: {text}");
            assert!(text.contains(place), "{file} {engine}: {text}");
            assert!(text.contains(help), "{file} {engine}: {text}");
            assert!(
                text.contains(" compares values that can hold it."),
                "{file}: {text}"
            );
        }
    }
}

#[test]
fn a_keyword_string_outside_an_ordered_type_is_no_error() {
    let output = talia(&[
        "check",
        &format!("{MODELS}/errors/not_compared.tal"),
        "--engine",
        "native",
    ]);
    assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
}

#[test]
fn a_model_without_an_order_of_names_keeps_its_text() {
    let folder = std::env::temp_dir().join(format!("talia-name-order-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    let out = folder.join("out");
    let output = talia(&[
        "compile",
        "--out",
        out.to_str().unwrap(),
        &format!("{MODELS}/no_order.tal"),
    ]);
    assert!(output.status.success(), "{}", stderr(&output));
    for file in ["Model.tla", "sc__smallest.cfg"] {
        let actual = std::fs::read_to_string(out.join(file)).unwrap();
        let expected = std::fs::read_to_string(format!("{MODELS}/no_order.golden/{file}")).unwrap();
        assert_eq!(actual, expected, "{file}");
    }
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_string_equal_to_the_module_name_of_compile_is_an_error() {
    let folder = std::env::temp_dir().join(format!("talia-name-module-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    let model = format!("{MODELS}/errors/module_option.tal");
    let out = folder.join("spec");
    let output = talia(&[
        "compile",
        "--out",
        out.to_str().unwrap(),
        "--module",
        "Spec",
        &model,
    ]);
    let text = stderr(&output);
    assert_eq!(output.status.code(), Some(2), "{text}");
    assert!(
        text.contains(
            "the string \"Spec\" cannot take part in Talia's order of names: Talia's TLA+ \
             text can use this name as a module or definition name before the order of names \
             is set."
        ),
        "{text}"
    );
    assert!(text.contains("module_option.tal:3:"), "{text}");
    let out = folder.join("model");
    let output = talia(&["compile", "--out", out.to_str().unwrap(), &model]);
    assert!(output.status.success(), "{}", stderr(&output));
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn only_a_reachable_read_of_names_writes_the_order() {
    let folder = std::env::temp_dir().join(format!("talia-name-reach-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    let cases = [
        ("generic_pick", true),
        ("generic_higher_order", true),
        ("generic_integers", false),
        ("library_unused", false),
        ("library_sum", false),
    ];
    for (file, written) in cases {
        let out = folder.join(file);
        let model = format!("{MODELS}/{file}.tal");
        let output = talia(&["compile", "--out", out.to_str().unwrap(), &model]);
        assert!(output.status.success(), "{file}: {}", stderr(&output));
        let text = std::fs::read_to_string(out.join("Model.tla")).unwrap();
        assert_eq!(
            text.contains("\nTaliaNameOrder ==\n"),
            written,
            "{file}: {text}"
        );
    }
    let text = std::fs::read_to_string(folder.join("library_unused/Model.tla")).unwrap();
    let golden = std::fs::read_to_string(format!("{MODELS}/library_unused.golden/Model.tla"));
    assert_eq!(text, golden.unwrap());
    let output = talia(&[
        "check",
        &format!("{MODELS}/library_unused.tal"),
        "--engine",
        "native",
    ]);
    assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
    let _ = std::fs::remove_dir_all(&folder);
}

mod tool_tlc;
