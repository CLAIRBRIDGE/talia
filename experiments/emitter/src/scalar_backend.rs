use crate::{certification, ir::Packet, scalar_render};
use std::{
    fs,
    path::{Path, PathBuf},
};
use talia::{certification as shared, check, parser};

#[derive(Default)]
pub struct Options {
    pub certify: bool,
    pub lean: Option<PathBuf>,
}
impl Options {
    pub fn parse(arguments: &[String]) -> Result<Self, String> {
        let mut options = Self::default();
        let mut index = 0;
        while index < arguments.len() {
            match arguments[index].as_str() {
                "--certify" if !options.certify => options.certify = true,
                "--lean" if options.lean.is_none() && index + 1 < arguments.len() => {
                    index += 1;
                    options.lean = Some(arguments[index].clone().into());
                }
                value => return Err(format!("unknown or duplicate scalar option: {value}")),
            }
            index += 1;
        }
        if options.lean.is_some() && !options.certify {
            return Err("--lean requires --certify".into());
        }
        Ok(options)
    }
    fn lean(&self) -> PathBuf {
        self.lean
            .clone()
            .or_else(|| std::env::var_os("TALIA_LEAN").map(PathBuf::from))
            .unwrap_or_else(|| "lean".into())
    }
}
pub fn packet(file: &str, text: &str) -> Result<Packet, String> {
    let authored = parser::parse(file, text).map_err(|error| error.to_string())?;
    let checked = check::check(authored.clone()).map_err(|error| error.to_string())?;
    shared::packet(&authored, &checked)
}
fn preflight(out: &Path) -> Result<(), String> {
    if out.symlink_metadata().is_ok() {
        return Err(format!("refusing existing output path: {}", out.display()));
    }
    Ok(())
}
pub fn compile(file: &str, text: &str, out: &Path, options: &Options) -> Result<(), String> {
    preflight(out)?;
    let packet = packet(file, text)?;
    let json = packet.json();
    let source = scalar_render::render(&packet, 80)?;
    let config = b"SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n";
    let certificate = if options.certify {
        Some(certification::check(
            &json,
            &options.lean(),
            certification::Bindings {
                sources: vec![(file.into(), text.as_bytes().to_vec())],
                artifacts: vec![
                    ("Model.tla".into(), source.as_bytes().to_vec()),
                    ("Model.cfg".into(), config.to_vec()),
                    ("Model.json".into(), json.as_bytes().to_vec()),
                ],
            },
        )?)
    } else {
        None
    };
    // Publish only after the optional proof has succeeded. create_dir refuses
    // an output directory created concurrently, preserving overwrite protection.
    if let Some(parent) = out.parent().filter(|parent| !parent.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|error| error.to_string())?;
    }
    fs::create_dir(out).map_err(|error| error.to_string())?;
    for (name, bytes) in [
        ("Model.tla", source.as_bytes()),
        ("Model.json", json.as_bytes()),
        ("Model.cfg", config.as_slice()),
    ] {
        fs::write(out.join(name), bytes).map_err(|error| error.to_string())?;
    }
    if let Some(certificate) = certificate {
        certificate.copy_to(&out.join("certificate"))?;
    }
    Ok(())
}
pub fn certify_ir(input: &Path, out: &Path, lean: &Path) -> Result<(), String> {
    preflight(out)?;
    let json = fs::read_to_string(input).map_err(|error| error.to_string())?;
    let certificate = certification::check(&json, lean, certification::Bindings::empty())?;
    if let Some(parent) = out.parent().filter(|parent| !parent.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|error| error.to_string())?;
    }
    certificate.copy_to(out)
}
