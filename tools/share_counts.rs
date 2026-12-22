use std::{fs, path::Path};
use talia::ast::DeclKind;

fn main() {
    let argument = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "talia-share-proof".into());
    let root = Path::new(&argument);
    let inputs: Vec<String> =
        serde_json::from_str(&fs::read_to_string(root.join("inputs.json")).unwrap()).unwrap();
    let mut primary = 0;
    let mut dependencies = 0;
    let mut errors = vec![];
    for (index, input) in inputs.iter().enumerate() {
        let path = root
            .join("before")
            .join(index.to_string())
            .join("report.json");
        if !path.exists() {
            continue;
        }
        let report: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
        let provider = talia::modules::DiskProvider::new(Path::new(input)).unwrap();
        let project = talia::modules::load(&provider, provider.entry()).unwrap();
        let model = talia::check::check_with_names(project.declarations, project.names).unwrap();
        let compilation = talia::backend::compile(&model, "Model").unwrap();
        let reports = report["jobs"].as_array().unwrap();
        assert_eq!(compilation.artifacts.jobs.len(), reports.len());
        for (job, result) in compilation.artifacts.jobs.iter().zip(reports) {
            let error = result["error"].as_str().unwrap_or("");
            assert!(
                !error.contains("Java not found")
                    && !error.contains("cannot run Java/TLC")
                    && !error.contains("interrupted")
                    && !error.contains("TLC jar"),
                "{input}: {error}"
            );
            primary += 1;
            if job.kind != "temporal" {
                continue;
            }
            if result["actual"] == "ToolError" {
                errors.push((input.clone(), job.property.clone(), error.to_string()));
            }
            if result["actual"] != "Holds"
                || result["reason"] == "tautology"
                || result["states"]
                    .as_u64()
                    .is_some_and(|states| states > talia::trace::DEPENDENCY_CHECK_STATE_LIMIT)
            {
                continue;
            }
            let declaration = model
                .declarations
                .iter()
                .find(|d| d.name == job.spec)
                .unwrap();
            if let DeclKind::Spec {
                alias,
                body,
                fairness,
                ..
            } = &declaration.kind
            {
                dependencies +=
                    talia::check::validate_spec(body.as_ref(), alias.as_deref(), fairness)
                        .unwrap()
                        .len();
            }
        }
    }
    let summary = serde_json::json!({"primary": primary, "dependency": dependencies,
        "total": primary + dependencies, "method": "reconstructed from saved outcomes and the launch rules of the TLC wrapper",
        "temporal_errors_to_audit": errors});
    fs::write(
        root.join("before-process-count.json"),
        serde_json::to_string_pretty(&summary).unwrap(),
    )
    .unwrap();
    println!("{summary}");
}
