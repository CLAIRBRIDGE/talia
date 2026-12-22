use super::*;

fn lean_status() -> String {
    let configured = crate::certification::configured_lean();
    let path = if configured.components().count() > 1 {
        configured.is_file().then_some(configured)
    } else {
        find_executable("lean")
    };
    let Some(path) = path else {
        return "Lean: not configured (optional; set TALIA_LEAN to enable --certify-translation)"
            .into();
    };
    match crate::observe::account::output(Command::new(&path).arg("--version"), "Lean") {
        Ok(output) if output.status.success() => {
            let text = String::from_utf8_lossy(&output.stdout);
            let version = text.lines().next().unwrap_or("version unknown").trim();
            format!("Lean: {} ({version})", path.display())
        }
        Ok(_) => format!(
            "Lean: {} (configured, but version check failed)",
            path.display()
        ),
        Err(error) => format!(
            "Lean: {} (configured, but unavailable: {error})",
            path.display()
        ),
    }
}

fn checker_status() -> String {
    use crate::certification::results::{FORMAT, FORMAT_VERSION, open};
    match open() {
        Ok(checker) => format!(
            "Lean checker: {} ({FORMAT} {FORMAT_VERSION}, Lean {})",
            checker.path.display(),
            checker.lean
        ),
        Err(error) => unavailable("Lean checker", "talia check --certify", &error),
    }
}

fn unavailable(tool: &str, needed_for: &str, error: &str) -> String {
    format!("{tool}: unavailable (optional; needed only for {needed_for}): {error}")
}

fn tlc_status() -> String {
    let status = tlc_jar_path().and_then(|jar| {
        if jar.exists() {
            trace::verify_jar(&jar).map(|hash| (jar, hash))
        } else {
            Err(missing_jar_message(Some(&jar)))
        }
    });
    match status {
        Ok((jar, hash)) => format!("TLC: {} (SHA-256 {hash}, verified)", jar.display()),
        Err(error) => unavailable("TLC", "--engine tlc or parity", &error),
    }
}

fn apalache_status() -> String {
    let path = match trace::discover_apalache() {
        Ok(path) => path,
        Err(error) => {
            return unavailable("Apalache", "--engine apalache or parity-symbolic", &error);
        }
    };
    let scratch = match ScratchDirectory::new("apalache-version") {
        Ok(scratch) => scratch,
        Err(error) => {
            return format!(
                "Apalache: {} (version check failed: {error})",
                path.display()
            );
        }
    };
    match crate::observe::account::output(
        Command::new(&path)
            .arg("version")
            .current_dir(&scratch.0)
            .env("TMPDIR", &scratch.0),
        "Apalache",
    ) {
        Ok(output) if output.status.success() => {
            let text = String::from_utf8_lossy(&output.stdout);
            let version = text.lines().next().unwrap_or("").trim();
            if version.is_empty() {
                format!("Apalache: {} (version unknown)", path.display())
            } else {
                format!("Apalache: {} (version {version})", path.display())
            }
        }
        Ok(_) => format!("Apalache: {} (version check failed)", path.display()),
        Err(error) => format!("Apalache: unavailable ({}: {error})", path.display()),
    }
}

fn z3_status() -> String {
    format!("Z3: {} (linked)", crate::symbolic::solver::linked_version())
}

pub fn doctor(version: &str) -> String {
    let mut lines = vec![format!("Talia: {version}")];
    match java_status() {
        Ok(status) => lines.push(format!(
            "Java: {} (version {}, Java 11+: {})",
            status.path.display(),
            status.version,
            if status.major >= 11 { "yes" } else { "no" }
        )),
        Err(error) => lines.push(unavailable("Java", "--engine tlc or parity", &error)),
    }
    lines.push(tlc_status());
    lines.push(apalache_status());
    lines.push(z3_status());
    lines.push(match crate::symbolic::solver::configured_program() {
        Ok(None) => "Z3 selected: linked".into(),
        Ok(Some(path)) => format!("Z3 selected: {} (TALIA_Z3 fallback)", path.display()),
        Err(error) => format!("Z3 selected: unavailable ({error})"),
    });
    lines.push(lean_status());
    lines.push(checker_status());
    format!("{}\n", lines.join("\n"))
}
