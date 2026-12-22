use super::*;

pub(super) fn run_init(args: InitArgs) -> Result<(), String> {
    let directory = if args.directory.is_absolute() {
        args.directory
    } else {
        env::current_dir()
            .map_err(|error| error.to_string())?
            .join(args.directory)
    };
    fs::create_dir_all(&directory)
        .map_err(|error| format!("cannot create {}: {error}", directory.display()))?;
    let manifest = directory.join("talia.toml");
    let model = directory.join("model.tal");
    for path in [&manifest, &model] {
        if path.exists() {
            return Err(format!(
                "refusing to overwrite existing file: {}",
                path.display()
            ));
        }
    }
    let inside_git = talia::observe::account::output(
        process::Command::new("git")
            .args(["rev-parse", "--is-inside-work-tree"])
            .current_dir(&directory),
        "git",
    )
    .is_ok_and(|output| output.status.success());
    let gitignore = directory.join(".gitignore");
    if !inside_git && gitignore.exists() {
        return Err(format!(
            "refusing to overwrite existing file: {}",
            gitignore.display()
        ));
    }
    let name = directory
        .file_name()
        .and_then(|value| value.to_str())
        .filter(|value| !value.is_empty())
        .unwrap_or("talia-project");
    let name = serde_json::to_string(name).map_err(|error| error.to_string())?;
    fs::write(
        &manifest,
        format!(
            "[project]\nname = {name}\nminimum-talia-version = \"{}\"\n",
            env!("CARGO_PKG_VERSION")
        ),
    )
    .map_err(|error| format!("cannot write {}: {error}", manifest.display()))?;
    fs::write(
        &model,
        "state count: Int\n\ninit { count = 0 }\n\nstep { next { count' = count + 1 } }\n\ninvariant nonnegative { count >= 0 }\n\nspec main {}\n",
    )
    .map_err(|error| format!("cannot write {}: {error}", model.display()))?;
    if !inside_git {
        fs::write(&gitignore, ".talia/\n")
            .map_err(|error| format!("cannot write {}: {error}", gitignore.display()))?;
        let output = talia::observe::account::output(
            process::Command::new("git")
                .arg("init")
                .current_dir(&directory),
            "git",
        )
        .map_err(|error| format!("cannot run git init: {error}"))?;
        if !output.status.success() {
            return Err(format!(
                "git init failed: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
    }
    println!("Initialized Talia project in {}", directory.display());
    Ok(())
}

pub(super) fn run_add(args: AddArgs) -> Result<(), String> {
    let current = env::current_dir().map_err(|error| error.to_string())?;
    let root = dependencies::find_project_root(&current)?;
    let name = dependencies::add(&root, &args.dependency)?;
    println!("Added {name} and updated talia.lock");
    Ok(())
}

pub(super) fn run_tidy() -> Result<(), String> {
    let current = env::current_dir().map_err(|error| error.to_string())?;
    let root = dependencies::find_project_root(&current)?;
    dependencies::tidy(&root)?;
    println!("Updated talia.toml and talia.lock");
    Ok(())
}

pub(super) fn run_setup(args: SetupArgs) -> Result<(), String> {
    let result = tooling::setup(args.jar.as_deref())?;
    if result.already_installed {
        println!("Pinned TLC already installed: {}", result.path.display());
    } else {
        println!("Installed verified TLC: {}", result.path.display());
    }
    Ok(())
}

pub(super) fn run_doctor() {
    print!("{}", tooling::doctor(env!("CARGO_PKG_VERSION")));
}
