use super::checked::CheckedGraph;
use std::{fs, path::PathBuf};

const NS: [usize; 4] = [50, 100, 200, 400];

const LINEAR: f64 = 1.25;

fn folder(name: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!("s23-growth-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).unwrap();
    path
}

fn cost_with(name: &str, text: &str, others: &[(String, String)]) -> (u64, usize) {
    let dir = folder(name);
    let path = dir.join(format!("{name}.tla"));
    fs::write(&path, text).unwrap();
    for (module, text) in others {
        fs::write(dir.join(format!("{module}.tla")), text).unwrap();
    }
    super::cost::take();
    let graph = CheckedGraph::seal(&path);
    let visits = super::cost::take();
    assert!(
        graph.source.root.is_some(),
        "{name}: the growth root is loaded"
    );
    let tokens = graph
        .source
        .modules
        .iter()
        .map(|m| m.raw.tokens.len())
        .sum();
    assert!(
        super::boundary::errors(&graph).is_empty(),
        "{name}: the growth module is valid TLA+: {:?}",
        super::boundary::errors(&graph)
    );
    fs::remove_dir_all(&dir).unwrap();
    (visits, tokens)
}

fn cost(name: &str, text: &str) -> (u64, usize) {
    cost_with(name, text, &[])
}

fn chain(n: usize) -> String {
    let names: Vec<_> = (1..=n).map(|i| format!("x{i}")).collect();
    let conjuncts: Vec<_> = names.iter().map(|x| format!("{x} = 0")).collect();
    format!(
        "---- MODULE Chain{n} ----\nVARIABLES {}\nInit == {}\n====\n",
        names.join(", "),
        conjuncts.join(" /\\ ")
    )
}

fn nested(n: usize) -> String {
    format!(
        "---- MODULE Nest{n} ----\nF(a) == a\nNest == {}0{}\n====\n",
        "F(".repeat(n),
        ")".repeat(n)
    )
}

fn definitions(n: usize) -> String {
    let defs: Vec<_> = (1..=n)
        .map(|k| {
            if k == 1 {
                "D1 == 1".to_string()
            } else {
                format!("D{k} == D{}", k - 1)
            }
        })
        .collect();
    format!("---- MODULE Defs{n} ----\n{}\n====\n", defs.join("\n"))
}

fn excepts(n: usize) -> String {
    let defs: Vec<_> = (1..=n)
        .map(|k| format!("E{k} == [f EXCEPT ![{k}] = {k}]"))
        .collect();
    format!(
        "---- MODULE Excepts{n} ----\nVARIABLE f\n{}\n====\n",
        defs.join("\n")
    )
}

fn copies(n: usize) -> (u64, usize) {
    let defs: Vec<_> = (1..=n).map(|k| format!("D{k} == {k}")).collect();
    let lib = format!("---- MODULE CopiesLib{n} ----\n{}\n====\n", defs.join("\n"));
    let root =
        format!("---- MODULE Copies{n} ----\nI == INSTANCE CopiesLib{n}\nUse == I!D{n}\n====\n");
    cost_with(
        &format!("Copies{n}"),
        &root,
        &[(format!("CopiesLib{n}"), lib)],
    )
}

fn measured(make: fn(usize) -> String, family: &'static str) -> Vec<(usize, u64, usize)> {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(move || {
            NS.iter()
                .map(|n| {
                    let (visits, tokens) = cost(&format!("{family}{n}"), &make(*n));
                    (*n, visits, tokens)
                })
                .collect()
        })
        .unwrap()
        .join()
        .unwrap()
}

fn assert_linear(family: &str, rows: &[(usize, u64, usize)]) {
    let per_token = |(_, visits, tokens): &(usize, u64, usize)| *visits as f64 / *tokens as f64;
    let base = per_token(&rows[0]);
    for row in rows {
        eprintln!(
            "GROWTH {family} n={} tokens={} visits={} per_token={:.2}",
            row.0,
            row.2,
            row.1,
            per_token(row)
        );
    }
    for row in rows {
        assert!(
            per_token(row) <= LINEAR * base,
            "{family}: visits per token grow from {base:.2} at n = {} to {:.2} at n = {} (bound {LINEAR}x)",
            rows[0].0,
            per_token(row),
            row.0
        );
    }
}

#[test]
fn inline_conjunction_grows_linearly() {
    assert_linear("chain", &measured(chain, "Chain"));
}

#[test]
fn nested_calls_grow_linearly() {
    assert_linear("nested", &measured(nested, "Nest"));
}

#[test]
fn many_definitions_grow_linearly() {
    assert_linear("definitions", &measured(definitions, "Defs"));
}

#[test]
fn many_excepts_grow_linearly() {
    assert_linear("excepts", &measured(excepts, "Excepts"));
}

#[test]
fn many_instance_copies_grow_linearly() {
    let rows: Vec<_> = NS
        .iter()
        .map(|n| {
            let (visits, tokens) = copies(*n);
            (*n, visits, tokens)
        })
        .collect();
    assert_linear("copies", &rows);
}

#[test]
fn barriers_cost_is_reported() {
    let Some(corpus) = crate::test_tools::tla_examples::specifications() else {
        eprintln!("GROWTH Barriers skipped: TALIA_TLA_EXAMPLES is not set");
        return;
    };
    let path = corpus.join("barriers/Barriers.tla");
    assert!(path.is_file(), "missing corpus root: {}", path.display());
    super::cost::take();
    let graph = CheckedGraph::seal(&path);
    let visits = super::cost::take();
    let root = graph.source.root.expect("Barriers is loaded");
    let tokens = graph.source.module(root).raw.tokens.len();
    eprintln!("GROWTH Barriers tokens={tokens} visits={visits}");
}
