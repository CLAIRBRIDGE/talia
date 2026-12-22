use super::*;

#[test]
fn opening_another_model_switches_the_session_and_tells_the_pages() {
    let folder = std::env::temp_dir().join(format!("talia-serve-open-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let first = folder.join("first.tal");
    let second = folder.join("second.tal");
    let broken = folder.join("broken.tal");
    std::fs::write(&first, "state a: 0..1\ninit { a = 0 }\naction go { next { a' = 1 - a } }\nstep { choose { go } }\nspec main {}\n").unwrap();
    std::fs::write(&second, "state b: 0..2\ninit { b = 0 }\naction go { next { b' = (b + 1) % 3 } }\nstep { choose { go } }\nspec main {}\n").unwrap();
    std::fs::write(&broken, "state b: 0..\n").unwrap();
    let app = app_without_model(None, Engine::Native, None);
    assert!(!app.has_model());
    assert!(app.model_json().contains("no model is open"));
    let opened = app.revisions.opened();
    let model = app.open(first.clone()).unwrap();
    assert!(model.contains("first.tal"), "{model}");
    assert_eq!(app.revisions.opened(), opened + 1);
    let before = app.revision();
    let refused = app.open(broken).unwrap_err();
    assert!(refused.contains("\"diagnostics\":[{"), "{refused}");
    assert_eq!(
        app.revisions.opened(),
        opened + 1,
        "an invalid model tells no page"
    );
    assert_eq!(app.revision(), before);
    let model = app.open(second).unwrap();
    assert!(
        model.contains("second.tal") && !model.contains("first.tal"),
        "{model}"
    );
    assert_eq!(app.revisions.opened(), opened + 2);
    assert!(
        app.revision() > before,
        "a new revision, so no result kept for the old model matches"
    );
    let _ = std::fs::remove_dir_all(folder);
}
