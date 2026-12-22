use std::collections::BTreeMap;
use talia::{check, modules, parser};

fn error(source: &str) -> String {
    match check::check(parser::parse("model.tal", source).unwrap()) {
        Ok(_) => panic!("source unexpectedly checked:\n{source}"),
        Err(error) => error.to_string(),
    }
}

fn model(declaration: &str) -> String {
    format!(
        "{declaration}\nstate okay: Int\ninit {{ okay = 0 }}\nstep {{ next {{}} }}\nspec main {{}}\n"
    )
}

#[test]
fn checker_rejects_non_snake_value_function_state_param_action_property_and_scenario_names() {
    let cases = [
        model("const badValue = 1"),
        model("fn badFunction(value: Int) -> Int { value }"),
        "state badState: Int\ninit { badState = 0 }\nstep { next {} }\nspec main {}\n".into(),
        model("param badParam: Int"),
        model("action badAction {}"),
        model("invariant badProperty { okay >= 0 }"),
        model("scenario badScenario {}"),
        model("action bump {\n  assert stayLow { okay >= 0 }\n  next {}\n}"),
    ];
    for source in cases {
        let error = error(&source);
        assert!(error.contains("is not snake_case"), "{error}\n{source}");
        assert!(error.contains("; write "), "{error}");
    }
}

#[test]
fn checker_rejects_non_pascal_type_and_constructor_names() {
    let bad_type = error(&model("type bad_type { Good }"));
    assert!(
        bad_type.contains("bad_type is not PascalCase"),
        "{bad_type}"
    );

    let bad_constructor = error(&model("type GoodType { bad_constructor }"));
    assert!(
        bad_constructor.contains("bad_constructor is not PascalCase"),
        "{bad_constructor}"
    );
}

#[test]
fn checker_rejects_non_snake_derived_update_spec_and_local_names() {
    let cases = [
        model("derived badValue = okay + 1"),
        model("update badUpdate(nextValue: Int) { okay' = nextValue }"),
        "state okay: Int\ninit { okay = 0 }\nstep { next {} }\nspec badSpec {}\n".into(),
        model("fn local() -> Int { let nextValue = 1\nnextValue }"),
        model("action choose_local { choose nextValue in {1} { next {} } }"),
        model("const callback = fn(nextValue: Int) { nextValue }"),
    ];
    for source in cases {
        let error = error(&source);
        assert!(error.contains("is not snake_case"), "{error}\n{source}");
    }
}

#[test]
fn checker_rejects_non_snake_function_parameters_at_the_name() {
    let source = model("fn addFunction(firstValue: Int) -> Int { firstValue }");
    let error = error(&source);
    assert!(
        error.starts_with("model.tal:1:4: addFunction is not snake_case; write add_function"),
        "{error}"
    );
}

#[test]
fn lowercase_type_variables_remain_valid() {
    let source = model("fn identity(value: itemType) -> itemType { value }");
    check::check(parser::parse("model.tal", &source).unwrap()).unwrap();
}

#[test]
fn checker_rejects_non_snake_instance_names() {
    let provider = modules::FileMapProvider::new(BTreeMap::from([
        (
            "model.tal".into(),
            "use cell\ninst badInstance = cell(initial = False)\nstep { next {} }\nspec main {}\n"
                .into(),
        ),
        (
            "cell.tal".into(),
            "param initial: Bool\npub state value: Bool\ninit { value = initial }\n".into(),
        ),
    ]))
    .unwrap();
    let project = modules::load(&provider, "model.tal").unwrap();
    let error = match check::check_with_names(project.declarations, project.names) {
        Ok(_) => panic!("instance name unexpectedly checked"),
        Err(error) => error.to_string(),
    };
    assert!(
        error.starts_with("model.tal:2:6: badInstance is not snake_case; write bad_instance"),
        "{error}"
    );
}
