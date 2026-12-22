use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct Temporary(PathBuf);

impl Temporary {
    fn new(label: &str) -> Self {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "talia-git-deps-{label}-{}-{nonce}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for Temporary {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct Repository {
    work: PathBuf,
    bare: PathBuf,
}

impl Repository {
    fn new(parent: &Path, name: &str) -> Self {
        let work = parent.join(format!("{name}-work"));
        let bare = parent.join(format!("{name}.git"));
        git(parent, &["init", "--bare", bare.to_str().unwrap()]);
        git(parent, &["init", work.to_str().unwrap()]);
        git(&work, &["config", "user.name", "Talia tests"]);
        git(&work, &["config", "user.email", "tests@talia.invalid"]);
        git(&work, &["config", "commit.gpgsign", "false"]);
        git(&work, &["config", "tag.gpgsign", "false"]);
        git(
            &work,
            &[
                "remote",
                "add",
                "origin",
                &format!("file://{}", bare.display()),
            ],
        );
        Self { work, bare }
    }

    fn url(&self) -> String {
        format!("file://{}", self.bare.display())
    }

    fn version(&self, manifest: &str, files: &[(&str, &str)], tag: &str) -> String {
        fs::write(self.work.join("talia.toml"), manifest).unwrap();
        for (path, text) in files {
            let path = self.work.join(path);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::write(path, text).unwrap();
        }
        git(&self.work, &["add", "."]);
        git(&self.work, &["commit", "-m", tag]);
        let commit = git_text(&self.work, &["rev-parse", "HEAD"]);
        git(&self.work, &["tag", tag]);
        git(&self.work, &["push", "origin", "HEAD", "--tags"]);
        commit
    }

    fn move_tag(&self, manifest: &str, files: &[(&str, &str)], tag: &str) {
        fs::write(self.work.join("talia.toml"), manifest).unwrap();
        for (path, text) in files {
            fs::write(self.work.join(path), text).unwrap();
        }
        git(&self.work, &["add", "."]);
        git(&self.work, &["commit", "-m", "move tag"]);
        git(&self.work, &["tag", "--force", tag]);
        git(&self.work, &["push", "--force", "origin", tag]);
    }
}

fn git(directory: &Path, arguments: &[&str]) {
    let output = Command::new("git")
        .args(arguments)
        .current_dir(directory)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "git {arguments:?}: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn git_text(directory: &Path, arguments: &[&str]) -> String {
    let output = Command::new("git")
        .args(arguments)
        .current_dir(directory)
        .output()
        .unwrap();
    assert!(output.status.success());
    String::from_utf8(output.stdout).unwrap().trim().to_string()
}

fn manifest(name: &str, dependencies: &[(&str, &str, &str)]) -> String {
    let mut text = format!(
        "[project]\nname = \"{name}\"\nminimum-talia-version = \"{}\"\n",
        env!("CARGO_PKG_VERSION")
    );
    if !dependencies.is_empty() {
        text.push_str("\n[dependencies]\n");
        for (name, url, version) in dependencies {
            text.push_str(&format!(
                "{name} = {{ git = {url:?}, version = {version:?} }}\n"
            ));
        }
    }
    text
}

fn project(parent: &Path, name: &str, source: &str) -> PathBuf {
    let root = parent.join(name);
    fs::create_dir(&root).unwrap();
    fs::write(root.join("talia.toml"), manifest(name, &[])).unwrap();
    fs::write(root.join("model.tal"), source).unwrap();
    root
}

fn talia(root: &Path, cache: &Path, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(arguments)
        .current_dir(root)
        .env("XDG_CACHE_HOME", cache)
        .output()
        .unwrap()
}

fn success(output: &Output) {
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn locked(root: &Path) -> Value {
    serde_json::from_str(&fs::read_to_string(root.join("talia.lock")).unwrap()).unwrap()
}

fn copy_locked_project(source: &Path, destination: &Path) {
    fs::create_dir(destination).unwrap();
    for name in ["talia.toml", "talia.lock", "model.tal"] {
        fs::copy(source.join(name), destination.join(name)).unwrap();
    }
}

#[test]
fn add_supports_tags_commits_and_the_highest_semver_default() {
    let temporary = Temporary::new("add");
    let repository = Repository::new(&temporary.0, "zseq");
    let v1 = repository.version(
        &manifest("zseq", &[]),
        &[
            ("helper.tal", "const internal = 1\n"),
            (
                "rotate.tal",
                "use helper\npub const answer = helper.internal\n",
            ),
        ],
        "v1.0.0",
    );
    repository.version(
        &manifest("zseq", &[]),
        &[
            ("helper.tal", "const internal = 2\n"),
            (
                "rotate.tal",
                "use helper\npub const answer = helper.internal\n",
            ),
        ],
        "v2.0.0",
    );
    let source = "use zseq/rotate\nstate value: Int\ninit { value = rotate.answer }\nstep { next {} }\ninvariant exact { value >= 1 }\nspec main {}\n";

    let default = project(&temporary.0, "default", source);
    success(&talia(
        &default,
        &temporary.0.join("cache-default"),
        &["add", &repository.url()],
    ));
    assert!(
        fs::read_to_string(default.join("talia.toml"))
            .unwrap()
            .contains("version = \"v2.0.0\"")
    );
    success(&talia(
        &default,
        &temporary.0.join("cache-default"),
        &["validate", "model.tal"],
    ));

    let tagged = project(&temporary.0, "tagged", source);
    success(&talia(
        &tagged,
        &temporary.0.join("cache-tagged"),
        &["add", &format!("{}@v1.0.0", repository.url())],
    ));
    assert!(
        fs::read_to_string(tagged.join("talia.toml"))
            .unwrap()
            .contains("version = \"v1.0.0\"")
    );
    success(&talia(
        &tagged,
        &temporary.0.join("cache-tagged"),
        &["validate", "model.tal"],
    ));

    let committed = project(&temporary.0, "committed", source);
    success(&talia(
        &committed,
        &temporary.0.join("cache-commit"),
        &["add", &format!("{}@{v1}", repository.url())],
    ));
    assert_eq!(locked(&committed)["packages"][0]["commit"], v1);
    success(&talia(
        &committed,
        &temporary.0.join("cache-commit"),
        &["validate", "model.tal"],
    ));
}

#[test]
fn lock_reuses_the_commit_after_a_tag_moves() {
    let temporary = Temporary::new("lock");
    let repository = Repository::new(&temporary.0, "stable");
    repository.version(
        &manifest("stable", &[]),
        &[("value.tal", "pub const answer = 1\n")],
        "v1.0.0",
    );
    let source = "use stable/value\nstate value: Int\ninit { value = value.answer }\nstep { next {} }\ninvariant locked { value == 1 }\nspec main {}\n";
    let root = project(&temporary.0, "locked", source);
    let cache = temporary.0.join("cache");
    success(&talia(
        &root,
        &cache,
        &["add", &format!("{}@v1.0.0", repository.url())],
    ));
    let first_lock = fs::read_to_string(root.join("talia.lock")).unwrap();
    repository.move_tag(
        &manifest("stable", &[]),
        &[("value.tal", "pub const answer = 2\n")],
        "v1.0.0",
    );
    success(&talia(
        &root,
        &cache,
        &["check", "model.tal", "--engine", "native"],
    ));
    assert_eq!(
        fs::read_to_string(root.join("talia.lock")).unwrap(),
        first_lock
    );
}

#[test]
fn fresh_cache_fetches_the_locked_commit_and_rejects_a_hash_mismatch() {
    let temporary = Temporary::new("fresh-cache");
    let repository = Repository::new(&temporary.0, "stable");
    repository.version(
        &manifest("stable", &[]),
        &[("value.tal", "pub const answer = 1\n")],
        "v1.0.0",
    );
    let source = "use stable/value\nstate value: Int\ninit { value = value.answer }\nstep { next {} }\ninvariant exact { value == 1 }\nspec main {}\n";
    let seed = project(&temporary.0, "seed", source);
    success(&talia(
        &seed,
        &temporary.0.join("seed-cache"),
        &["add", &format!("{}@v1.0.0", repository.url())],
    ));

    let fresh = temporary.0.join("fresh");
    copy_locked_project(&seed, &fresh);
    let fresh_cache = temporary.0.join("fresh-cache");
    success(&talia(
        &fresh,
        &fresh_cache,
        &["check", "model.tal", "--engine", "native"],
    ));
    assert!(fresh_cache.join("talia/packages").is_dir());
    let content_hash = locked(&fresh)["packages"][0]["content_hash"]
        .as_str()
        .unwrap()
        .to_string();
    fs::write(
        fresh_cache
            .join("talia/packages")
            .join(content_hash)
            .join("value.tal"),
        "pub const answer = 99\n",
    )
    .unwrap();
    let output = talia(
        &fresh,
        &fresh_cache,
        &["check", "model.tal", "--engine", "native"],
    );
    assert!(!output.status.success());
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(error.contains("cached dependency stable"), "{error}");
    assert!(error.contains("content hash"), "{error}");

    let mismatch = temporary.0.join("mismatch");
    copy_locked_project(&seed, &mismatch);
    let mut lock = locked(&mismatch);
    lock["packages"][0]["content_hash"] = Value::String("0".repeat(64));
    fs::write(
        mismatch.join("talia.lock"),
        format!("{}\n", serde_json::to_string_pretty(&lock).unwrap()),
    )
    .unwrap();
    let output = talia(
        &mismatch,
        &temporary.0.join("mismatch-cache"),
        &["check", "model.tal", "--engine", "native"],
    );
    assert!(!output.status.success());
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(error.contains("stable at"), "{error}");
    assert!(error.contains("content hash"), "{error}");

    let offline = temporary.0.join("offline");
    copy_locked_project(&seed, &offline);
    fs::rename(&repository.bare, temporary.0.join("stable-offline.git")).unwrap();
    let output = talia(
        &offline,
        &temporary.0.join("offline-cache"),
        &["check", "model.tal", "--engine", "native"],
    );
    assert!(!output.status.success());
    let error = String::from_utf8_lossy(&output.stderr);
    let commit = locked(&offline)["packages"][0]["commit"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(error.contains("cannot fetch dependency stable"), "{error}");
    assert!(error.contains(&commit), "{error}");
}

#[test]
fn minimal_version_selection_uses_the_highest_requirement_in_a_diamond() {
    let temporary = Temporary::new("mvs");
    let base = Repository::new(&temporary.0, "base");
    base.version(
        &manifest("base", &[]),
        &[("value.tal", "pub const answer = 1\n")],
        "v1.0.0",
    );
    base.version(
        &manifest("base", &[]),
        &[("value.tal", "pub const answer = 2\n")],
        "v2.0.0",
    );
    let left = Repository::new(&temporary.0, "left");
    left.version(
        &manifest("left", &[("base", &base.url(), "v1.0.0")]),
        &[(
            "lib.tal",
            "use base/value\npub const left_value = value.answer\n",
        )],
        "v1.0.0",
    );
    let right = Repository::new(&temporary.0, "right");
    right.version(
        &manifest("right", &[("base", &base.url(), "v2.0.0")]),
        &[(
            "lib.tal",
            "use base/value\npub const right_value = value.answer\n",
        )],
        "v1.0.0",
    );
    let root = project(
        &temporary.0,
        "diamond",
        "use left/lib as left\nuse right/lib as right\nstate value: Int\ninit { value = left.left_value + right.right_value }\nstep { next {} }\ninvariant selected { value == 4 }\nspec main {}\n",
    );
    let cache = temporary.0.join("cache");
    success(&talia(
        &root,
        &cache,
        &["add", &format!("{}@v1.0.0", left.url())],
    ));
    success(&talia(
        &root,
        &cache,
        &["add", &format!("{}@v1.0.0", right.url())],
    ));
    let lock = locked(&root);
    let packages = lock["packages"].as_array().unwrap();
    let base_package = packages
        .iter()
        .find(|package| package["name"] == "base")
        .unwrap();
    assert_eq!(base_package["version"], "v2.0.0");
    success(&talia(
        &root,
        &cache,
        &["check", "model.tal", "--engine", "native"],
    ));

    fs::write(root.join("model.tal"), "use base/value\n").unwrap();
    let output = talia(&root, &cache, &["validate", "model.tal"]);
    assert!(!output.status.success());
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        error.contains(&format!(
            "base is a dependency of left, not of this project; run talia add {}",
            base.url()
        )),
        "{error}"
    );
}

#[test]
fn add_and_tidy_preserve_manifest_comments_and_formatting() {
    let temporary = Temporary::new("comments");
    let kept = Repository::new(&temporary.0, "kept");
    kept.version(
        &manifest("kept", &[]),
        &[("lib.tal", "pub const answer = 1\n")],
        "v1.0.0",
    );
    kept.version(
        &manifest("kept", &[]),
        &[("lib.tal", "pub const answer = 2\n")],
        "v2.0.0",
    );
    let removed = Repository::new(&temporary.0, "removed");
    removed.version(
        &manifest("removed", &[]),
        &[("lib.tal", "pub const answer = 3\n")],
        "v1.0.0",
    );
    let root = temporary.0.join("comments");
    fs::create_dir(&root).unwrap();
    let original = format!(
        "# header stays\n[project] # project table\nname    = \"comments\" # project name\nminimum-talia-version= \"{}\" # minimum\n\n# dependencies stay documented\n[dependencies] # dependency table\nkept={{git=\"{}\",version='v1.0.0'}} # keep formatting\nremoved = {{ git = \"{}\", version = \"v1.0.0\" }} # removed by tidy\n",
        env!("CARGO_PKG_VERSION"),
        kept.url(),
        removed.url()
    );
    fs::write(root.join("talia.toml"), &original).unwrap();
    fs::write(
        root.join("model.tal"),
        "use kept/lib\nstate value: Int\ninit { value = lib.answer }\nstep { next {} }\nspec main {}\n",
    )
    .unwrap();
    let cache = temporary.0.join("cache");
    success(&talia(
        &root,
        &cache,
        &["add", &format!("{}@v2.0.0", kept.url())],
    ));
    let after_add = fs::read_to_string(root.join("talia.toml")).unwrap();
    for preserved in [
        "# header stays",
        "[project] # project table",
        "name    = \"comments\" # project name",
        "minimum-talia-version=",
        "# dependencies stay documented",
        "[dependencies] # dependency table",
        "kept={git=",
        "# keep formatting",
        "# removed by tidy",
    ] {
        assert!(after_add.contains(preserved), "{after_add}");
    }
    assert!(after_add.contains("version='v2.0.0'"), "{after_add}");

    success(&talia(&root, &cache, &["tidy"]));
    let after_tidy = fs::read_to_string(root.join("talia.toml")).unwrap();
    assert!(after_tidy.contains("# header stays"), "{after_tidy}");
    assert!(
        after_tidy.contains("# dependencies stay documented"),
        "{after_tidy}"
    );
    assert!(after_tidy.contains("# keep formatting"), "{after_tidy}");
    assert!(!after_tidy.contains("removed ="), "{after_tidy}");
    assert!(!after_tidy.contains("# removed by tidy"), "{after_tidy}");
}

#[test]
fn tidy_removes_unused_dependencies_without_adding_unknown_ones() {
    let temporary = Temporary::new("tidy");
    let used = Repository::new(&temporary.0, "used");
    used.version(
        &manifest("used", &[]),
        &[("lib.tal", "pub const answer = 1\n")],
        "v1.0.0",
    );
    let unused = Repository::new(&temporary.0, "unused");
    unused.version(
        &manifest("unused", &[]),
        &[("lib.tal", "pub const answer = 2\n")],
        "v1.0.0",
    );
    let root = project(
        &temporary.0,
        "tidy",
        "use used/lib\nstate value: Int\ninit { value = lib.answer }\nstep { next {} }\nspec main {}\n",
    );
    let cache = temporary.0.join("cache");
    success(&talia(&root, &cache, &["add", &used.url()]));
    success(&talia(&root, &cache, &["add", &unused.url()]));
    success(&talia(&root, &cache, &["tidy"]));
    let manifest = fs::read_to_string(root.join("talia.toml")).unwrap();
    assert!(manifest.contains("used ="));
    assert!(!manifest.contains("unused ="));
    assert_eq!(locked(&root)["packages"].as_array().unwrap().len(), 1);

    fs::write(root.join("model.tal"), "use missing/lib\n").unwrap();
    let output = talia(&root, &cache, &["tidy"]);
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("missing is not a dependency; run talia add <git-url>")
    );
}

#[test]
fn unknown_dependencies_directory_clashes_and_pub_boundaries_are_errors() {
    let temporary = Temporary::new("errors");
    let unknown = project(&temporary.0, "unknown", "use zseq/rotate\n");
    let output = talia(
        &unknown,
        &temporary.0.join("cache-unknown"),
        &["validate", "model.tal"],
    );
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("zseq is not a dependency; run talia add <git-url>")
    );

    let repository = Repository::new(&temporary.0, "boundary");
    repository.version(
        &manifest("boundary", &[]),
        &[("lib.tal", "const hidden = 1\n")],
        "v1.0.0",
    );
    repository.version(
        &manifest("boundary", &[]),
        &[("lib.tal", "pub const hidden = 1\n")],
        "v2.0.0",
    );

    let unlocked = project(&temporary.0, "unlocked", "use boundary/lib\n");
    fs::write(
        unlocked.join("talia.toml"),
        manifest("unlocked", &[("boundary", &repository.url(), "v1.0.0")]),
    )
    .unwrap();
    let output = talia(
        &unlocked,
        &temporary.0.join("cache-unlocked"),
        &["check", "model.tal", "--engine", "native"],
    );
    assert!(String::from_utf8_lossy(&output.stderr).contains("run talia add or talia tidy"));

    let clash = project(&temporary.0, "clash", "");
    fs::create_dir(clash.join("boundary")).unwrap();
    let output = talia(
        &clash,
        &temporary.0.join("cache-clash"),
        &["add", &repository.url()],
    );
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("clashes with top-level project directory")
    );

    let boundary = project(
        &temporary.0,
        "visibility",
        "use boundary/lib\nstate value: Int\ninit { value = lib.hidden }\nstep { next {} }\nspec main {}\n",
    );
    let cache = temporary.0.join("cache-boundary");
    success(&talia(
        &boundary,
        &cache,
        &["add", &format!("{}@v1.0.0", repository.url())],
    ));
    let private = talia(&boundary, &cache, &["validate", "model.tal"]);
    assert!(
        String::from_utf8_lossy(&private.stderr).contains("hidden is not public in boundary/lib")
    );
    success(&talia(
        &boundary,
        &cache,
        &["add", &format!("{}@v2.0.0", repository.url())],
    ));
    success(&talia(&boundary, &cache, &["validate", "model.tal"]));
}
