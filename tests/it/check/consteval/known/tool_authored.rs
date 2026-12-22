use crate::support;
use std::process::Command;
use talia::{symbolic, trace};

const NAMES: &[(&str, &str)] = &[
    ("range", "set.range(2, 3) == {2, 3}"),
    ("div", "int.div(7, 2) == 3"),
    ("mod", "int.mod(7, 2) == 1"),
    ("pow", "int.pow(2, 3) == 8"),
    ("abs", "int.abs(0 - 2) == 2"),
    ("contains", "set.contains({2}, 2) && list.contains([2], 2)"),
    ("is_empty", "!list.is_empty([2]) && !set.is_empty({2})"),
    ("insert", "set.insert({2}, 3) == {2, 3}"),
    ("union", "set.union({2}, {3}) == {2, 3}"),
    ("intersect", "set.intersect({2, 3}, {3}) == {3}"),
    ("difference", "set.difference({2, 3}, {3}) == {2}"),
    ("is_subset", "set.is_subset({2}, {2, 3})"),
    ("subsets", "set.size(set.subsets({2, 3})) == 4"),
    ("remove", "set.remove({2, 3}, 3) == {2}"),
    ("filter", "list.filter([2, 3], fn(x) { x > 2 }) == [3]"),
    ("map", "list.map([2, 3], fn(x) { x + 1 }) == [3, 4]"),
    ("append", "list.append([2], 3) == [2, 3]"),
    ("concat", "list.concat([2], [3]) == [2, 3]"),
    ("first", "list.first([2, 3]) == 2"),
    ("rest", "list.rest([2, 3]) == [3]"),
    ("length", "list.length([2, 3]) == 2"),
    ("is_prefix", "list.is_prefix([2], [2, 3])"),
    ("is_strict_prefix", "list.is_strict_prefix([2], [2, 3])"),
    ("remove_at", "list.remove_at([2, 3], 0) == [3]"),
    ("remove_all", "list.remove_all([2, 3, 2], 2) == [3]"),
    ("to_set", "list.to_set([2, 3, 2]) == {2, 3}"),
    ("index_of", "list.index_of([2, 3], 3) == 1"),
    ("rotate", "list.rotate([2, 3], 1) == [3, 2]"),
    (
        "rotations",
        "list.rotations([2, 3]) == list.rotations([2, 3])",
    ),
    ("lex_leq", "list.lex_leq([2], [3])"),
    (
        "longest_common_prefix",
        "list.longest_common_prefix({[2, 3], [2]}) == [2]",
    ),
    ("permutations", "[3, 2] in list.permutations({2, 3})"),
    ("bounded", "list.bounded({2}, 1) == list.bounded({2}, 1)"),
    ("from_keys", "map.from_keys({2}, fn(k) { k + 1 }) == {2: 3}"),
    ("to_list", "set.to_list({3, 2}) == [2, 3]"),
    ("unwrap_or", "True"),
    ("has_value", "True"),
    ("max", "set.max({2, 3}) == 3 && list.max([2, 3]) == 3"),
    ("min", "set.min({2, 3}) == 2 && list.min([2, 3]) == 2"),
    ("keys", "map.keys({2: 3}) == {2}"),
    ("size", "set.size({2, 3}) == 2 && map.size({2: 3}) == 1"),
];

const ENGINES: &[(&str, &[&str], &str)] = &[
    ("native", &["--engine", "native"], "Holds"),
    (
        "tlc",
        &[
            "--engine",
            "tlc",
            "--workers",
            "1",
            "--memory-limit",
            "4096",
        ],
        "Holds",
    ),
    (
        "z3",
        &["--engine", "symbolic", "--length", "1"],
        "BoundedHolds",
    ),
];

fn model(name: &str, prefixed: &str) -> String {
    format!(
        "fn {name}(a: Int, b: Int) -> Int {{ a * 10 + b + 7 }}\n\nconst r = {name}(2, 3)\n\n\
         state t: Int\n\ninit {{ t = {name}(1, 1) }}\n\nstep {{ next {{}} }}\n\n\
         invariant authored {{ r == 30 }}\n\ninvariant in_state {{ t == 18 }}\n\n\
         invariant prefixed {{ {prefixed} }}\n\nspec main {{ allow Deadlock }}\n"
    )
}

fn results(path: &std::path::Path, arguments: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .arg(path)
        .output()
        .unwrap();
    let Ok(report) = serde_json::from_slice::<serde_json::Value>(&output.stdout) else {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return format!("error: {}", stderr.lines().next().unwrap_or(""));
    };
    let Some(jobs) = report["jobs"].as_array().filter(|jobs| !jobs.is_empty()) else {
        return format!("error: {}", report["error"]);
    };
    ["authored", "in_state", "prefixed"]
        .iter()
        .map(|property| {
            let job = jobs.iter().find(|job| job["property"] == *property);
            let actual = job.map_or("missing".into(), |job| job["actual"].to_string());
            format!("{property}={}", actual.trim_matches('"'))
        })
        .collect::<Vec<_>>()
        .join(" ")
}

mod tool_tlc {
    use super::*;

    #[test]
    fn an_authored_function_wins_over_each_builtin_of_its_name_on_every_engine() {
        let test = "an_authored_function_wins_over_each_builtin_of_its_name_on_every_engine";
        if support::skip_without("Java/TLC", trace::discover().is_ok(), test)
            || support::skip_without("Z3", symbolic::solver::discover().is_ok(), test)
        {
            return;
        }
        let folder =
            std::env::temp_dir().join(format!("talia-authored-names-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let mut table = Vec::new();
        let mut wrong = Vec::new();
        for (name, prefixed) in NAMES {
            let path = folder.join(format!("{name}.tal"));
            std::fs::write(&path, model(name, prefixed)).unwrap();
            for (engine, arguments, holds) in ENGINES {
                let line = results(&path, arguments);
                let expected = format!("authored={holds} in_state={holds} prefixed={holds}");
                if line != expected {
                    wrong.push(format!("{name} {engine}: {line}"));
                }
                table.push(format!("{name} {engine}: {line}"));
            }
        }
        std::fs::remove_dir_all(&folder).unwrap();
        eprintln!("{}", table.join("\n"));
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }
}
