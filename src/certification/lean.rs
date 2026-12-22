use serde::{Serialize, ser::SerializeMap};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

const CORE: &str = include_str!(concat!(env!("OUT_DIR"), "/ScalarNext.lean"));
const LOADER: &str = include_str!(concat!(env!("OUT_DIR"), "/ScalarCertificate.lean"));
const CHECK: &str = include_str!(concat!(env!("OUT_DIR"), "/CheckScalar.lean"));
static TEMP_ID: AtomicU64 = AtomicU64::new(0);

pub struct Bindings {
    pub sources: Vec<(String, Vec<u8>)>,
    pub artifacts: Vec<(String, Vec<u8>)>,
}

impl Bindings {
    pub fn empty() -> Self {
        Self {
            sources: vec![],
            artifacts: vec![],
        }
    }
}

struct TemporaryDirectory(PathBuf);

impl TemporaryDirectory {
    fn create() -> Result<Self, String> {
        let root = std::env::temp_dir();
        for _ in 0..100 {
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_err(|error| error.to_string())?
                .as_nanos();
            let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
            let path = root.join(format!(
                "talia-certificate-{}-{nanos}-{id}",
                std::process::id()
            ));
            match fs::create_dir(&path) {
                Ok(()) => {
                    crate::observe::account::folder_made(&path);
                    return Ok(Self(path));
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(format!("cannot create {}: {error}", path.display())),
            }
        }
        Err("cannot allocate a unique certification directory".into())
    }
}

impl Drop for TemporaryDirectory {
    fn drop(&mut self) {
        let removed = fs::remove_dir_all(&self.0);
        crate::observe::account::folder_removed(&self.0, removed.is_ok());
    }
}

pub struct Certificate {
    directory: TemporaryDirectory,
    pub lean_version: String,
}

impl Certificate {
    pub fn path(&self) -> &Path {
        &self.directory.0
    }

    pub fn copy_to(&self, destination: &Path) -> Result<(), String> {
        fs::create_dir(destination).map_err(|error| error.to_string())?;
        for entry in fs::read_dir(self.path()).map_err(|error| error.to_string())? {
            let entry = entry.map_err(|error| error.to_string())?;
            fs::copy(entry.path(), destination.join(entry.file_name()))
                .map_err(|error| error.to_string())?;
        }
        Ok(())
    }
}

pub fn configured_lean() -> PathBuf {
    std::env::var_os("TALIA_LEAN")
        .map(PathBuf::from)
        .unwrap_or_else(|| "lean".into())
}

pub fn checksum(bytes: &[u8]) -> String {
    crate::hash::checksum(bytes)
}

fn invoke(lean: &Path, directory: &Path, arguments: &[&str]) -> Result<String, String> {
    crate::test_tools::ran_child("Lean", lean);
    let result = crate::observe::account::output(
        crate::observe::account::end_with_parent(
            Command::new(lean)
                .args(arguments)
                .current_dir(directory)
                .env("LEAN_PATH", directory)
                .env("TALIA_SCALAR_IR", directory.join("packet.json")),
        ),
        "Lean",
    )
    .map_err(|error| {
        format!(
            "cannot run Lean at {}: {error}; set TALIA_LEAN to the Lean 4.24.0 executable",
            lean.display()
        )
    })?;
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    if !result.status.success() || log.contains("sorryAx") {
        return Err(format!("Lean certification rejected the scalar IR:\n{log}"));
    }
    Ok(log)
}

struct Hashes<'a>(&'a [(String, Vec<u8>)]);

impl Serialize for Hashes<'_> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (name, bytes) in self.0 {
            map.serialize_entry(name, &checksum(bytes))?;
        }
        map.end()
    }
}

fn manifest(json: &str, version: &str, bindings: &Bindings) -> String {
    #[derive(Serialize)]
    struct CertifiedScope {
        fragment: &'static str,
        theorem: &'static str,
        not_proven: [&'static str; 6],
    }
    #[derive(Serialize)]
    struct ProofHashes {
        #[serde(rename = "ScalarNext.lean")]
        scalar_next: String,
        #[serde(rename = "ScalarCertificate.lean")]
        scalar_certificate: String,
        #[serde(rename = "CheckScalar.lean")]
        check_scalar: String,
    }
    #[derive(Serialize)]
    struct TrustedBoundary {
        parser_and_checker: &'static str,
        source_to_scalar_ir_extraction: &'static str,
        json_decoding_and_typed_quotation: &'static str,
        lean_kernel_and_toolchain: &'static str,
        tla_printing: &'static str,
        tlc: &'static str,
    }
    #[derive(Serialize)]
    struct Manifest<'a> {
        format: &'static str,
        certified_scope: CertifiedScope,
        lean_version: &'a str,
        packet_sha256: String,
        proof_hashes: ProofHashes,
        source_hashes: Hashes<'a>,
        artifact_hashes: Hashes<'a>,
        trusted_boundary: TrustedBoundary,
    }
    let value = Manifest {
        format: "talia-certificate-v1",
        certified_scope: CertifiedScope {
            fragment: "Boolean/integer scalar state; literal initialization; one direct next block; literal or incoming-state-read RHSs; one recognized execution spec without fairness",
            theorem: "The supplied scalar source plan and scalar target IR denote the same Next relation for every before/after state",
            not_proven: [
                "initialization",
                "execution-spec or stuttering semantics",
                "typing of arbitrary states",
                "TLA+ text printing",
                "TLC",
                "business intent",
            ],
        },
        lean_version: version,
        packet_sha256: checksum(json.as_bytes()),
        proof_hashes: ProofHashes {
            scalar_next: checksum(CORE.as_bytes()),
            scalar_certificate: checksum(LOADER.as_bytes()),
            check_scalar: checksum(CHECK.as_bytes()),
        },
        source_hashes: Hashes(&bindings.sources),
        artifact_hashes: Hashes(&bindings.artifacts),
        trusted_boundary: TrustedBoundary {
            parser_and_checker: "trusted",
            source_to_scalar_ir_extraction: "trusted",
            json_decoding_and_typed_quotation: "trusted",
            lean_kernel_and_toolchain: "trusted",
            tla_printing: "trusted and not proved",
            tlc: "trusted when artifacts are model checked; not part of this certificate",
        },
    };
    format!(
        "{}\n",
        serde_json::to_string(&value).expect("manifest is JSON serializable")
    )
}

fn compatibility_report(json: &str, version: &str) -> String {
    #[derive(Serialize)]
    struct Report<'a> {
        format: u8,
        lean: &'a str,
        ir_sha256: String,
        validator_sha256: String,
        loader_sha256: String,
        scope: &'static str,
    }
    let value = Report {
        format: 1,
        lean: version,
        ir_sha256: checksum(json.as_bytes()),
        validator_sha256: checksum(CORE.as_bytes()),
        loader_sha256: checksum(LOADER.as_bytes()),
        scope: "All-state scalar next IR equivalence; source extraction, JSON decoding/quotation and text printing remain trusted",
    };
    format!(
        "{}\n",
        serde_json::to_string(&value).expect("report is JSON serializable")
    )
}

pub fn check(json: &str, lean: &Path, bindings: Bindings) -> Result<Certificate, String> {
    let lean = if lean.components().count() > 1 && !lean.is_absolute() {
        std::env::current_dir()
            .map_err(|error| error.to_string())?
            .join(lean)
    } else {
        lean.into()
    };
    let directory = TemporaryDirectory::create()?;
    let path = &directory.0;
    let version = invoke(&lean, path, &["--version"])?;
    if !version
        .split_whitespace()
        .any(|word| word.trim_end_matches(',') == "4.24.0")
    {
        return Err(format!(
            "certification requires Lean 4.24.0, got {}",
            version.trim()
        ));
    }
    for (name, text) in [
        ("ScalarNext.lean", CORE),
        ("ScalarCertificate.lean", LOADER),
        ("CheckScalar.lean", CHECK),
        ("packet.json", json),
    ] {
        fs::write(path.join(name), text).map_err(|error| error.to_string())?;
    }
    for module in ["ScalarNext", "ScalarCertificate", "CheckScalar"] {
        let source = format!("{module}.lean");
        let object = format!("{module}.olean");
        let log = invoke(
            &lean,
            path,
            &["-DwarningAsError=true", "-o", &object, &source],
        )?;
        fs::write(path.join(format!("{module}.log")), log).map_err(|error| error.to_string())?;
    }
    let version = version.trim().to_string();
    fs::write(
        path.join("manifest.json"),
        manifest(json, &version, &bindings),
    )
    .map_err(|error| error.to_string())?;
    fs::write(
        path.join("report.json"),
        compatibility_report(json, &version),
    )
    .map_err(|error| error.to_string())?;
    Ok(Certificate {
        directory,
        lean_version: version,
    })
}
