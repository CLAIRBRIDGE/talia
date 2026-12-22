mod annot;
pub mod ast;
mod cast;
mod cast_infer;
mod cast_target;
pub mod cfg;
mod cfg_check;
mod community;
mod community_report;
mod emit;
mod expand;
mod expr;
mod expr_forms;
mod expr_walk;
mod files;
mod infer;
mod infer_defs;
mod infer_flow;
mod infer_ops;
mod infer_opt;
mod infer_plan;
mod infer_sum;
mod infer_tag;
mod inst_param;
mod instance;
mod instance_enabled;
mod instance_local;
pub mod intern;
mod java_out;
pub mod judge;
mod judge_assume;
mod judge_tlc;
mod let_inst;
mod let_rec;
pub mod lexer;
mod load;
mod local;
mod measure_static;
mod measure_unused;
mod names;
mod ops;
pub mod parser;
pub mod raw;
mod recursion;
mod rule_tr1;
mod rule_tr2;
mod scope;
mod scoped;
pub mod semantic;
mod shadow;
mod sources;
mod subexpr;
mod sumty;
mod table_keys;
mod tlc_ops;
pub mod trace_map;
mod tuple_dom;
mod types;

pub use community::disable_table as disable_community_table;
pub use emit::disable_choose_points;
use std::{fmt, path::Path, sync::Arc};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub file: Arc<str>,
    pub line: usize,
    pub col: usize,
}

impl Place {
    pub fn new(file: &str, line: usize, col: usize) -> Self {
        Self {
            file: file.into(),
            line,
            col,
        }
    }
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}:{}", self.file, self.line, self.col)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefusalKind {
    Syntax,
    ParserCheck,
    Unsupported,
    Internal,
    Annotation,
}

#[derive(Clone, Debug)]
pub struct Refusal {
    pub place: Place,
    pub kind: RefusalKind,
    pub message: String,
}

impl Refusal {
    pub fn syntax(place: Place, message: &str) -> Self {
        Self {
            place,
            kind: RefusalKind::Syntax,
            message: message.into(),
        }
    }
    pub fn parser_check(place: Place, message: &str) -> Self {
        Self {
            place,
            kind: RefusalKind::ParserCheck,
            message: message.into(),
        }
    }
    pub fn unsupported(place: Place, construct: &str) -> Self {
        Self {
            place,
            kind: RefusalKind::Unsupported,
            message: construct.into(),
        }
    }
    pub fn internal(place: Place, message: &str) -> Self {
        Self {
            place,
            kind: RefusalKind::Internal,
            message: message.into(),
        }
    }
    pub fn annotation(place: Place, message: &str) -> Self {
        Self {
            place,
            kind: RefusalKind::Annotation,
            message: message.into(),
        }
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            RefusalKind::Syntax => write!(f, "{}: TLA+ syntax: {}", self.place, self.message),
            RefusalKind::ParserCheck => write!(
                f,
                "{}: not valid TLA+ (a check of TLC's parser SANY rejects it): {}",
                self.place, self.message
            ),
            RefusalKind::Unsupported => {
                write!(
                    f,
                    "{}: not supported by talia import yet: {}",
                    self.place, self.message
                )
            }
            RefusalKind::Annotation => write!(f, "{}: {}", self.place, self.message),
            RefusalKind::Internal => {
                write!(
                    f,
                    "{}: internal error of talia import: {}",
                    self.place, self.message
                )
            }
        }
    }
}

impl std::error::Error for Refusal {}

#[derive(Clone, Debug)]
pub struct Import {
    pub file_name: String,
    pub text: String,
    pub properties: Vec<(String, String)>,
    pub deadlock: bool,
    pub origins: Vec<(String, String, Place)>,
    pub notes: Vec<String>,
    pub members: Vec<(String, Place)>,
    pub fillers: Vec<(String, Place)>,
    pub warnings: Vec<Warning>,
    pub constant: bool,
    pub pinned_judge: bool,
    pub tlc_one_worker: bool,
    pub trace_map: trace_map::TraceMap,
}

#[derive(Clone, Debug)]
pub struct Warning {
    pub at: Place,
    pub lines: Vec<String>,
}

impl Warning {
    pub fn text(&self) -> String {
        format!(
            "warning: {}:{}: {}",
            self.at.file,
            self.at.line,
            self.lines.join("\n  ")
        )
    }

    pub fn json(&self) -> serde_json::Value {
        serde_json::json!({
            "kind": "tla_import",
            "message": self.lines.join(" "),
            "lines": self.lines,
            "source": {"file": self.at.file.as_ref(), "line": self.at.line,
                "column": self.at.col, "start": 0, "end": 0},
        })
    }
}

impl Import {
    pub fn origin_json(&self) -> String {
        let names: Vec<serde_json::Value> = self
            .origins
            .iter()
            .map(|(talia, tla, at)| {
                serde_json::json!({
                    "talia": talia, "tla": tla, "file": at.file.as_ref(),
                    "line": at.line, "col": at.col,
                })
            })
            .collect();
        serde_json::Value::Array(names).to_string()
    }

    pub fn origin_text(&self) -> String {
        let width = self
            .origins
            .iter()
            .map(|(talia, _, _)| talia.len())
            .max()
            .unwrap_or(0);
        let mut text = format!(
            "{} is the import of the .tla file; its names are, in TLA+:\n",
            self.file_name
        );
        for (talia, tla, at) in &self.origins {
            text.push_str(&format!("  {talia:<width$}  {tla} at {at}\n"));
        }
        text
    }
}

pub fn import(tla: &Path, cfg: Option<&Path>) -> Result<Import, Refusal> {
    import_with(tla, cfg, false)
}

pub fn import_with(
    tla: &Path,
    cfg: Option<&Path>,
    allow_deadlock: bool,
) -> Result<Import, Refusal> {
    let default_cfg = tla.with_extension("cfg");
    let cfg = cfg.unwrap_or(&default_cfg);
    let mut model = load::load(tla, cfg)?;
    let tlc = tlc_ops::apply(&mut model)?;
    if allow_deadlock {
        model.cfg.check_deadlock = false;
    }
    let attempt = |model: &load::Model| {
        emit::emit(model).and_then(|import| verify(&import, &model.root_place).map(|()| import))
    };
    let import = match attempt(&model) {
        Err(refusal) if refusal.kind == RefusalKind::Unsupported => {
            let tr1 = rule_tr1::candidates(&model);
            let tr2 = rule_tr2::candidates(&model);
            let mut result = None;
            if !tr1.is_empty() {
                model.tr1 = tr1;
                result = Some(attempt(&model));
            }
            if !tr2.is_empty() && !matches!(result, Some(Ok(_))) {
                model.tr2 = tr2;
                result = Some(attempt(&model));
            }
            match result {
                Some(Ok(import)) => Ok(import),
                _ => Err(refusal),
            }
        }
        other => other,
    };
    let mut import = import.map_err(|mut refusal| {
        for warning in &model.warnings {
            refusal.message.push('\n');
            refusal.message.push_str(&warning.text());
        }
        refusal
    })?;
    later_modules(&model, &mut import);
    import.pinned_judge |= tlc.pinned;
    import.tlc_one_worker = tlc.one_worker;
    Ok(import)
}

fn later_modules(model: &load::Model, import: &mut Import) {
    for (name, read) in &model.sources {
        if read.origin != sources::Origin::Embedded {
            continue;
        }
        let line = std::fs::read_to_string(&read.file)
            .ok()
            .and_then(|text| {
                text.lines().position(|line| {
                    let words: Vec<&str> = line.split_whitespace().collect();
                    words
                        .windows(2)
                        .any(|pair| pair == ["MODULE", name.as_str()])
                })
            })
            .map_or(1, |index| index + 1);
        import.warnings.push(Warning {
            at: Place::new(&read.file, line, 1),
            lines: vec![
                format!("this file contains a second module, \"{name}\"."),
                "TLC 1.7.4 stops with an error on a file with two modules.".into(),
                format!("Talia imported \"{name}\" and checked the spec with it."),
            ],
        });
        import.pinned_judge = true;
    }
}

pub fn read_cfg(path: &Path) -> Result<cfg::Cfg, Refusal> {
    let file = path.display().to_string();
    let text = std::fs::read_to_string(path).map_err(|error| {
        Refusal::syntax(
            Place::new(&file, 1, 1),
            &format!("cannot read the cfg: {error}"),
        )
    })?;
    cfg::parse(&file, &text)
}

fn verify(import: &Import, place: &Place) -> Result<(), Refusal> {
    let files = std::collections::BTreeMap::from([(import.file_name.clone(), import.text.clone())]);
    let project = crate::modules::FileMapProvider::new(files)
        .and_then(|provider| {
            crate::modules::load(&provider, &import.file_name).map_err(|error| error.to_string())
        })
        .map_err(|error| {
            Refusal::internal(
                place.clone(),
                &format!("the Talia text does not parse: {error}"),
            )
        })?;
    crate::check::check_with_names(project.declarations, project.names).map_err(|error| {
        if std::env::var_os("TALIA_IMPORT_DEBUG").is_some() {
            eprintln!("{}", import.text);
        }
        let error = error.to_string();
        if let Some(refusal) = symmetric_member(import, &error) {
            return refusal;
        }
        Refusal::internal(
            place.clone(),
            &format!("the Talia text does not check: {error}"),
        )
    })?;
    Ok(())
}

fn symmetric_member(import: &Import, error: &str) -> Option<Refusal> {
    let (_, rest) = error.split_once("symmetric ")?;
    let (_, rest) = rest.split_once(": ")?;
    let (member, _) = rest.split_once(" is named here")?;
    if let Some((_, place)) = import.members.iter().find(|(ctor, _)| ctor == member) {
        return Some(Refusal::unsupported(
            place.clone(),
            "a model value of a SYMMETRY set named in the model (Talia rejects it under symmetry; TLC accepts it, and its reduction may then miss states)",
        ));
    }
    let (_, place) = import.fillers.iter().find(|(ctor, _)| ctor == member)?;
    Some(Refusal::unsupported(
        place.clone(),
        &format!(
            "a value of a type with a SYMMETRY set that the import must fill with a fixed value (a field that some records lack, or a checked read): the import would write the member {member} of the symmetric set, and Talia rejects a named member under symmetry"
        ),
    ))
}

#[cfg(test)]
mod tests;
