use std::{env, fs, path::PathBuf};
use talia::{backend, check, parser};

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let out = PathBuf::from(
        args.next()
            .ok_or("usage: inspect_backend NEW-DIRECTORY SOURCE.tal [COMPANION.tal ...]")?,
    );
    let mut declarations = vec![];
    for source in args {
        declarations.extend(parser::parse(&source, &fs::read_to_string(&source)?)?);
    }
    let model = check::check(declarations)?;
    let compilation = backend::compile(&model, "Model")?;
    fs::create_dir(&out)?;
    let mut source = String::new();
    for (index, symbol) in compilation.source.symbols.iter().enumerate() {
        source.push_str(&format!("symbol {index}: {symbol:#?}\n"));
    }
    for (index, expression) in compilation.source.expressions.iter().enumerate() {
        source.push_str(&format!("expression {index}: {expression:#?}\n"));
    }
    for (index, action) in compilation.source.actions.iter().enumerate() {
        source.push_str(&format!("action {index}: {action:#?}\n"));
    }
    source.push_str(&format!(
        "definitions: {:#?}\n",
        compilation.source.definitions
    ));
    let mut target = String::new();
    for (index, node) in compilation.target.expressions.iter().enumerate() {
        target.push_str(&format!("node {index}: {node:#?}\n"));
    }
    target.push_str(&format!(
        "definitions: {:#?}\nsource-expression mapping: {:#?}\n",
        compilation.target.definitions, compilation.target.source_expressions
    ));
    fs::write(out.join("source-ir.txt"), source)?;
    fs::write(out.join("target-ir.txt"), target)?;
    fs::write(out.join("Model.tla"), &compilation.artifacts.source)?;
    for job in &compilation.artifacts.jobs {
        fs::write(out.join(format!("{}.cfg", job.name)), &job.config)?;
    }
    fs::write(out.join("manifest.json"), compilation.artifacts.manifest())?;
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(2);
    }
}
