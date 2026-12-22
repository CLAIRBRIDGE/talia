use std::{fs, path::Path};

fn visit(path: &Path, output: &Path, counts: &mut [usize; 3]) {
    let mut entries: Vec<_> = fs::read_dir(path)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            visit(&path, output, counts);
        } else if path.extension().is_some_and(|ext| ext == "tal") {
            let text = fs::read_to_string(&path).unwrap();
            let parsed = talia::parser::parse_module(path.to_str().unwrap(), &text);
            counts[0] += 1;
            counts[if parsed.is_ok() { 1 } else { 2 }] += 1;
            let destination = output.join(&path).with_extension("debug");
            fs::create_dir_all(destination.parent().unwrap()).unwrap();
            fs::write(destination, format!("{parsed:#?}")).unwrap();
        }
    }
}

#[test]
#[ignore = "writes a corpus snapshot to TALIA_MODULES_SNAPSHOT"]
fn parser_corpus_snapshot() {
    let output = std::env::var("TALIA_MODULES_SNAPSHOT").unwrap();
    let mut counts = [0; 3];
    for root in ["examples", "tests/fixtures", "tests/compiler/fixtures"] {
        visit(Path::new(root), Path::new(&output), &mut counts);
    }
    println!(
        "parser snapshots: {} total, {} parsed, {} diagnostics",
        counts[0], counts[1], counts[2]
    );
}
