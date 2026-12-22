use crate::ast::*;
use serde::Serialize;

pub fn quote(value: &str) -> String {
    serde_json::to_string(value).expect("strings are JSON serializable")
}
pub fn tla_diagnostic_text(value: &str) -> String {
    value.replace('`', &TLA_BACKTICK.to_string())
}
pub const TLA_BACKTICK: char = '\u{c}';
pub fn tla_plain_text(value: &str) -> String {
    value.replace('`', "'")
}
pub fn diagnostic_text(value: &str) -> String {
    value
        .chars()
        .map(|c| {
            if !c.is_ascii() || c.is_control() {
                c.escape_default().to_string()
            } else {
                c.to_string()
            }
        })
        .collect()
}
pub fn span_json(s: &Span) -> String {
    serde_json::to_string(s).expect("spans are JSON serializable")
}

pub const ASSERT_SELECTOR: &str = "talia__assert__selected";

pub const STOP_FLAG: &str = "talia__action__stopped";

pub const APALACHE_INDUCTIVE_REFUSAL: &str =
    "the inductive check is not available on Apalache for this type";

pub const INDUCTIVE_TYPES: &str = "TaliaInductiveTypes";

pub fn assert_flag(index: usize) -> String {
    format!("talia__assert__flag_{}", index + 1)
}

pub const MAPPED_ASSERT_SELECTOR: &str = "talia__mapped_assert__selected";

pub fn mapped_assert_flag(position: usize) -> String {
    format!("talia__mapped_assert__flag_{}", position + 1)
}

pub fn mapped_assert_invariant(position: usize) -> String {
    format!("talia__mapped_assert__invariant_{}", position + 1)
}

pub fn assert_invariant(index: usize) -> String {
    format!("talia__assert__invariant_{}", index + 1)
}

pub fn runtime_flag(index: usize) -> String {
    format!("talia__runtime__flag_{}", index + 1)
}

pub fn runtime_invariant(index: usize) -> String {
    format!("talia__runtime__invariant_{}", index + 1)
}

#[derive(Clone, Debug)]
pub struct RuntimeCheck {
    pub flag: String,
    pub invariant: String,
    pub message: String,
    pub source: Span,
    pub properties: Vec<String>,
    pub specs: Vec<String>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tla_texts_hold_no_backtick() {
        assert_eq!(
            tla_diagnostic_text("call `sum` at \\\"x\\\""),
            "call \u{c}sum\u{c} at \\\"x\\\""
        );
        assert_eq!(
            tla_plain_text("call `sum` at \\\"x\\\""),
            "call 'sum' at \\\"x\\\""
        );
        assert!(!tla_diagnostic_text("`name").contains('`'));
        assert!(!tla_plain_text("`name").contains('`'));
    }
}

#[derive(Clone, Debug)]
pub struct Job {
    pub name: String,
    pub scenario: String,
    pub spec: String,
    pub property: String,
    pub kind: String,
    pub step: bool,
    pub expected: Outcome,
    pub checked_operator: String,
    pub config: String,
    pub span: Span,
    pub names: crate::modules::NameTable,
    pub symmetry: Option<JobSymmetry>,
    pub refinement: Option<JobRefinement>,
    pub constraints: Vec<String>,
    pub view: Option<String>,
    pub frame: Option<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct JobRefinement {
    pub instance: String,
    pub init: String,
    pub step: String,
    pub abstract_spec: String,
    pub tlc_spec: String,
    pub index_domain: Option<String>,
    pub fairness: Vec<JobRefinementFairness>,
}

#[derive(Clone, Debug, Serialize)]
pub struct JobRefinementFairness {
    pub strong: bool,
    pub action: String,
    pub guard: String,
    pub arguments: Vec<String>,
    #[serde(skip)]
    pub values: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub index_domain: Option<String>,
    pub source: Span,
}

#[derive(Clone, Debug)]
pub struct JobSymmetry {
    pub group_size: u64,
    pub sets: Vec<crate::check::SymmetrySet>,
    pub applied: bool,
    pub operator: Option<String>,
    pub not_applied: Option<String>,
}

#[derive(Serialize)]
struct JobWire<'a> {
    name: &'a str,
    scenario: &'a str,
    spec: &'a str,
    property: &'a str,
    kind: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    step: Option<bool>,
    expected: String,
    operator: &'a str,
    config: String,
    source: &'a Span,
    #[serde(skip_serializing_if = "Option::is_none")]
    symmetry: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    group_size: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    refinement: Option<&'a JobRefinement>,
}

impl Serialize for Job {
    fn serialize<S>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        JobWire {
            name: &self.name,
            scenario: self.names.display(&self.scenario),
            spec: self.names.display(&self.spec),
            property: self.names.display(&self.property),
            kind: &self.kind,
            step: self.step.then_some(true),
            expected: format!("{:?}", self.expected),
            operator: &self.checked_operator,
            config: format!("{}.cfg", self.name),
            source: &self.span,
            symmetry: self.symmetry.as_ref().map(|symmetry| {
                if symmetry.applied {
                    "orbits"
                } else {
                    symmetry.not_applied.as_deref().unwrap_or("not applied")
                }
            }),
            group_size: self.symmetry.as_ref().map(|symmetry| symmetry.group_size),
            refinement: self.refinement.as_ref(),
        }
        .serialize(serializer)
    }
}

impl Job {
    pub fn json(&self) -> String {
        serde_json::to_string(self).expect("jobs are JSON serializable")
    }

    pub fn mapped_assert(&self) -> bool {
        self.names.is_mapped_assert_job(&self.property)
    }

    pub fn checked_property(&self) -> &str {
        self.refinement.as_ref().map_or_else(
            || self.frame.as_deref().unwrap_or(&self.property),
            |refinement| refinement.step.as_str(),
        )
    }
}
pub struct Build {
    pub module: String,
    pub source: String,
    pub modules: Vec<(String, String)>,
    pub mappings: Vec<(usize, String, Span)>,
    pub jobs: Vec<Job>,
    pub declarations: Vec<(String, String, Span)>,
    pub names: crate::modules::NameTable,
    pub runtime_checks: Vec<RuntimeCheck>,
    pub ranges: Vec<(String, Span)>,
    pub unforced: Vec<(Unforced, Span)>,
    pub tlc_property_sites: std::collections::BTreeMap<String, Vec<OperatorSite>>,
}

#[derive(Clone, Debug)]
pub struct OperatorSite {
    pub name: String,
    pub lines: std::ops::RangeInclusive<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unforced {
    LazyValue,
    UnreadArgument,
}
impl Build {
    pub fn manifest(&self) -> String {
        self.manifest_with_sources(&[])
    }

    pub fn manifest_with_sources(&self, sources: &[(String, Vec<u8>)]) -> String {
        #[derive(Serialize)]
        struct Declaration<'a> {
            name: &'a str,
            generated: &'a str,
            source: &'a Span,
        }
        #[derive(Serialize)]
        struct SourceMap<'a> {
            generated_line: usize,
            name: &'a str,
            source: &'a Span,
        }
        #[derive(Serialize)]
        struct SourceFile<'a> {
            path: &'a str,
            sha256: String,
        }
        #[derive(Serialize)]
        struct Manifest<'a> {
            format: u8,
            talia_version: &'static str,
            module: &'a str,
            sources: Vec<SourceFile<'a>>,
            jobs: &'a [Job],
            declarations: Vec<Declaration<'a>>,
            source_map: Vec<SourceMap<'a>>,
        }
        let manifest = Manifest {
            format: 1,
            talia_version: env!("CARGO_PKG_VERSION"),
            module: &self.module,
            sources: sources
                .iter()
                .map(|(path, bytes)| SourceFile {
                    path,
                    sha256: crate::hash::checksum(bytes),
                })
                .collect(),
            jobs: &self.jobs,
            declarations: self
                .declarations
                .iter()
                .map(|(name, generated, source)| Declaration {
                    name: self.names.display(name),
                    generated,
                    source,
                })
                .collect(),
            source_map: self
                .mappings
                .iter()
                .map(|(generated_line, name, source)| SourceMap {
                    generated_line: *generated_line,
                    name: self.names.display(name),
                    source,
                })
                .collect(),
        };
        format!(
            "{}\n",
            serde_json::to_string(&manifest).expect("manifest is JSON serializable")
        )
    }
}
