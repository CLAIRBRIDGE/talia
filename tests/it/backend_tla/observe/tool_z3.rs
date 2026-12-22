use super::profile_models;
use crate::support;
use std::collections::BTreeMap;
use std::time::Duration;
use talia::{backend, observe, symbolic};

fn smt_files(folder: &std::path::Path) -> BTreeMap<String, String> {
    std::fs::read_dir(folder)
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            (name, std::fs::read_to_string(&path).unwrap())
        })
        .collect()
}

#[test]
fn the_smt_text_is_the_same_with_the_session_on() {
    let test = "observe::tool_z3::the_smt_text_is_the_same_with_the_session_on";
    if support::skip_without("Z3", symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let folder = std::env::temp_dir().join(format!("talia-observe-smt-{}", std::process::id()));
    let mut compared = 0;
    for (index, model) in profile_models().iter().enumerate() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(model);
        let checked = super::checked(&path).expect("the model checks");
        let mut texts = vec![];
        for on in [false, true] {
            let save = folder.join(format!("{index}-{on}"));
            std::fs::create_dir_all(&save).unwrap();
            let session = on.then(|| observe::begin(true, true));
            let compilation = backend::compile(&checked, "Model").unwrap();
            symbolic::check(
                &compilation.source,
                &checked,
                &compilation.artifacts.jobs,
                4,
                Duration::from_secs(60),
                symbolic::DEFAULT_MEMORY_LIMIT_MB,
                Some(&save),
            );
            if session.is_some() {
                observe::end();
            }
            texts.push(smt_files(&save));
        }
        assert!(!texts[0].is_empty(), "{model}: no SMT job was written");
        assert!(
            texts[0] == texts[1],
            "{model}: the SMT text changed with the session on"
        );
        compared += texts[0].len();
    }
    eprintln!("observe smt: {compared} job texts compared");
    let _ = std::fs::remove_dir_all(&folder);
}
