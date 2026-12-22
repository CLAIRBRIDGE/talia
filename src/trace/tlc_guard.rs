use super::*;

const GUARD: &str = "TaliaLivenessGuard";

#[allow(clippy::too_many_arguments)]
pub(super) fn run_with_guard(
    java: &str,
    jar: &Path,
    build: &Build,
    job: &Job,
    index: usize,
    temporary: &Path,
    timeout: Duration,
    memory: JvmBudget,
    execution: TlcExecutionOptions,
) -> Option<Result<CommandResult, String>> {
    let end = build.source.rfind("\n====")?;
    let source = format!(
        "{}\n{GUARD} == <>(vars = vars)\n{}",
        &build.source[..end],
        &build.source[end..]
    );
    let directory = temporary.join(format!("guard_{index}"));
    let run = || {
        fs::create_dir(&directory).map_err(|error| error.to_string())?;
        fs::write(directory.join(format!("{}.tla", build.module)), &source)
            .map_err(|error| error.to_string())?;
        write_additional_modules(&directory, build)?;
        let mut guarded = job.clone();
        guarded.name = format!("guard_{index}");
        if !guarded.config.ends_with('\n') {
            guarded.config.push('\n');
        }
        guarded.config.push_str(&format!("PROPERTY {GUARD}\n"));
        run_tlc_job(
            java, jar, build, &guarded, &directory, timeout, memory, execution,
        )
    };
    Some(run())
}
