use super::*;

fn project(entry: &str, module: &str) -> Vec<(String, String)> {
    let main = format!(
        "use cell\n\n{entry}\ninst a = cell()\n\nstep {{\n  choose {{\n    a.go\n    next {{}}\n  }}\n}}\n\ninvariant stays {{ a.n == 0 }}\n\nspec main {{}}\n"
    );
    let cell = format!("pub state n: Int\n\ninit {{ n = 0 }}\n\n{module}");
    vec![("main.tal".into(), main), ("cell.tal".into(), cell)]
}

fn go(require: &str) -> String {
    format!("pub action go {{\n  require {require}\n  next {{ n' = 1 }}\n}}\n")
}

#[test]
fn an_entry_declaration_of_a_namespace_name_is_unknown_in_a_loaded_module() {
    let mut cases = ["set", "map", "int", "list", "option"]
        .map(|name| {
            (
                format!("state {name}: Int\n\ninit {{ {name} = 0 }}\n"),
                go(&format!("{name} == 0")),
                format!("cell.tal:6:11: unknown name {name}"),
            )
        })
        .to_vec();
    cases.extend([
        (
            "fn set(x: Int) -> Int { x }\n".into(),
            go("set(1) == 1"),
            "cell.tal:6:11: unknown name set".into(),
        ),
        (
            "type Box {\n  Box(size: Int)\n}\n\nconst set = Box(size: 4)\n".into(),
            go("set.size == 4"),
            "cell.tal:6:11: unknown name set".into(),
        ),
        (
            "state set: Int\n\ninit { set = 0 }\n".into(),
            "pub action go {\n  require n == 0\n  next {\n    n' = 1\n    set' = 1\n  }\n}\n"
                .into(),
            "cell.tal:9:5: unknown state set".into(),
        ),
    ]);
    let mut wrong = Vec::new();
    for (entry, module, expected) in cases {
        let result = compiled(&project(&entry, &module));
        if !result.starts_with(&expected) {
            wrong.push(format!("{expected}: {result}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn all_and_any_cannot_be_declared() {
    for (entry, name) in [
        ("fn all(x: Int) -> Bool { True }\n", "all"),
        ("const any = 1\n", "any"),
    ] {
        let result = compiled(&project(entry, &go("all({True}) && any({True})")));
        assert!(
            result.starts_with(&format!(
                "main.tal:3:1: builtin name cannot be redeclared: {name}"
            )),
            "{result}"
        );
    }
}

const BUILT_INS: &str = "set.size({1, 2}) == 2 && list.length([7]) == 1 && int.abs(0 - 3) == 3 && map.size({k in {1, 2} |-> k}) == 2 && option.has_value(Some(1)) && all({True}) && !any({False})";

fn built_in_projects() -> Vec<(&'static str, Vec<(String, String)>)> {
    let entry = "state set: Int\n\nstate option: Int\n\nconst map = 3\n\nfn list(x: Int) -> Int { x }\n\nfn int(x: Int) -> Int { x }\n\ninit {\n  set = 0\n  option = 0\n}\n";
    let own = format!(
        "const set = 3\n\n{}",
        go("set.size({1, 2}) == 2 && set == 3")
    );
    let map = "fn map(xs: Set(Int), f: fn(Int) -> Int) -> Set(Int) { xs }\n";
    vec![
        ("entry", project(entry, &go(BUILT_INS))),
        ("own", project("", &own)),
        (
            "map",
            project(map, &go("map({1, 2}, fn(x) { x + 1 }) == {2, 3}")),
        ),
    ]
}

#[test]
fn a_built_in_call_reads_the_built_in_when_a_file_declares_the_namespace_name() {
    let root = crate::support::test_folder("module_scope_builtin_names");
    for (name, files) in built_in_projects() {
        assert_eq!(compiled(&files), "compiles", "{name}");
        let folder = root.join(name);
        std::fs::create_dir_all(&folder).unwrap();
        for (file, text) in &files {
            std::fs::write(folder.join(file), text).unwrap();
        }
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("check")
            .arg(folder.join("main.tal"))
            .args(["--engine", "native", "--json"])
            .output()
            .unwrap();
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        let stays = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "stays")
            .unwrap_or_else(|| panic!("{name}: {report}"));
        assert_eq!(stays["actual"], "Counterexample", "{name}: {report}");
    }
}
