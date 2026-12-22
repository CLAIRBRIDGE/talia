use super::*;
use crate::{backend, check, parser};

#[test]
fn the_initial_states_do_not_need_the_parent_links_in_ram() {
    let source = include_str!("../../../tests/fixtures/level_disk/grid.tal");
    let checked = check::check(parser::parse("grid.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Grid").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let jobs: Vec<_> = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| job.spec == "live")
        .cloned()
        .collect();
    let scenario = jobs[0].scenario.clone();
    let options = Options {
        deterministic: true,
        ..Options::default()
    };
    let mut graph = explore_graph(&explorer, &scenario, &jobs, None, None, &options);
    assert!(graph.error.is_none() && !graph.incomplete);
    assert!(matches!(graph.parents, ParentTable::Memory(_)));
    let from_links: Vec<u32> = graph
        .parents
        .iter_in_memory()
        .enumerate()
        .filter_map(|(id, parent)| {
            (parent.is_none() && !graph.constraint_stopped.contains(&id)).then_some(id as u32)
        })
        .collect();
    assert_eq!(from_links, vec![0]);
    let folder = std::env::temp_dir().join(format!("talia-product-initial-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    graph
        .parents
        .move_to_disk(folder.join("parents.col"), false)
        .unwrap();
    assert!(matches!(graph.parents, ParentTable::Disk(_)));
    assert_eq!(initial_states(&graph).collect::<Vec<_>>(), from_links);
    let _ = std::fs::remove_dir_all(&folder);
}
