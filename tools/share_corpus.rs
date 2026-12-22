use std::{env, fs, path::Path, time::Duration};

fn main() {
    let args: Vec<_> = env::args().collect();
    let entry = Path::new(&args[1]);
    let output = Path::new(&args[2]);
    let result = (|| -> Result<talia::trace::Report, String> {
        let provider = talia::modules::DiskProvider::new(entry)?;
        let project =
            talia::modules::load(&provider, provider.entry()).map_err(|error| error.to_string())?;
        let model = talia::check::check_with_names(project.declarations, project.names)
            .map_err(|error| error.to_string())?;
        let compilation =
            talia::backend::compile(&model, "Model").map_err(|error| error.to_string())?;
        talia::trace::check(
            &compilation.artifacts,
            &compilation.source,
            &model,
            Duration::from_secs(5),
            true,
        )
    })();
    fs::create_dir_all(output).unwrap();
    match result {
        Ok(report) => {
            fs::write(output.join("report.json"), report.json()).unwrap();
            fs::write(output.join("report.txt"), report.human()).unwrap();
        }
        Err(error) => fs::write(output.join("error.txt"), error).unwrap(),
    }
}
