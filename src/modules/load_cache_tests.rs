use super::*;

#[test]
fn dag_cached_parser_relocates_every_corpus_span() {
    fn files(root: &Path, output: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(root).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                files(&path, output);
            } else if path.extension().is_some_and(|extension| extension == "tal") {
                output.push(path);
            }
        }
    }
    let mut paths = Vec::new();
    for root in ["examples", "tests/fixtures", "tests/compiler/fixtures"] {
        files(Path::new(root), &mut paths);
    }
    paths.sort();
    assert!(!paths.is_empty());
    let cache = load_cache::LoadCache::default();
    for path in paths {
        let text = fs::read_to_string(&path).unwrap();
        for suffix in [
            "",
            "[main.tal::outer]",
            "[inner.tal[main.tal::outer]::nested]",
        ] {
            let name = format!("{}{suffix}", path.display());
            assert_eq!(
                format!("{:?}", cache.parse(&name, &text)),
                format!("{:?}", parser::parse_module(&name, &text)),
                "{name}"
            );
        }
    }
}
