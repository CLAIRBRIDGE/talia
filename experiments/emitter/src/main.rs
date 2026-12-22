use std::{env, fs, path::Path};
use talia_emitter_eval::{document, frontend, isle, module, rust_ast, scalar_backend, template};

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        [command, method, source, out, options @ ..]
            if command == "compile" && method == "scalar" =>
        {
            let options = scalar_backend::Options::parse(options)?;
            let text = fs::read_to_string(source).map_err(|error| error.to_string())?;
            scalar_backend::compile(source, &text, Path::new(out), &options)?;
        }
        [command, input, out, flag, lean] if command == "certify-ir" && flag == "--lean" => {
            scalar_backend::certify_ir(Path::new(input), Path::new(out), Path::new(lean))?;
        }
        [command, method, source, out] if command == "compile" => {
            let text = fs::read_to_string(source).map_err(|error| error.to_string())?;
            let model = frontend::read(source, &text)?;
            let output = match method.as_str() {
                "rust" => module(&model, rust_ast::lower(&model, &model.action)).to_string(),
                "isle" => module(&model, isle::lower(&model, &model.action)).to_string(),
                "template" => template::module(&model),
                "isle-pretty" => {
                    document::render(&module(&model, isle::lower(&model, &model.action)), 32)
                }
                "pretty" => {
                    document::render(&module(&model, rust_ast::lower(&model, &model.action)), 32)
                }
                _ => {
                    return Err("method must be rust, isle, template, pretty or isle-pretty".into());
                }
            };
            let path = Path::new(out);
            fs::create_dir_all(path.parent().unwrap()).map_err(|error| error.to_string())?;
            fs::create_dir(path).map_err(|error| error.to_string())?;
            fs::write(path.join("Model.tla"), output).map_err(|error| error.to_string())?;
            fs::write(
                path.join("Model.cfg"),
                "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n",
            )
            .map_err(|error| error.to_string())?;
        }
        [command, source, output] if command == "ir" => {
            let text = fs::read_to_string(source).map_err(|error| error.to_string())?;
            let packet = scalar_backend::packet(source, &text)?;
            let data = packet.json();
            use std::io::Write;
            let mut file = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(output)
                .map_err(|error| error.to_string())?;
            file.write_all(data.as_bytes())
                .map_err(|error| error.to_string())?;
        }
        [command, source, output] if command == "reprint" => {
            let text = fs::read_to_string(source).map_err(|error| error.to_string())?;
            let parsed = tla_syntax::parse_module(&text).map_err(|error| error.to_string())?;
            fs::write(output, parsed.to_string()).map_err(|error| error.to_string())?;
        }
        _ => {
            return Err(
                "usage: talia-emitter-eval compile METHOD SOURCE OUTPUT | reprint INPUT OUTPUT | ir SOURCE OUTPUT.json | compile scalar SOURCE OUTPUT [--certify --lean PATH] | certify-ir INPUT OUTPUT --lean PATH"
                    .into(),
            );
        }
    }
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(2);
    }
}
