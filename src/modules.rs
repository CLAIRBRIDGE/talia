use crate::{
    ast::*,
    dependencies::{self, CachedPackage, Manifest},
    parser::{self, UseSelection},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
};

mod action_paths;
mod alone_check;
mod alone_step;
mod assert_jobs;
mod assert_names;
mod binder_names;
mod constraint_watch;
mod constructor_patterns;
mod deferred;
mod deferred_maps;
mod disk;
mod enabled_form;
mod fair_index;
mod file_map;
mod flatten;
mod generated_names;
mod guards;
mod index_lift;
mod index_names;
mod indexed_reach;
mod instance_assumes;
mod instance_frames;
mod instance_path;
mod instance_types;
mod instantiate;
mod load_cache;
mod loader;
mod mapped;
mod module_scope;
mod name_text;
mod names;
mod path_indices;
mod relation_expr;
mod relations;
mod resolution;
mod rewrite;
mod rewrite_enabled;
mod rewrite_expr;
mod rewrite_names;
mod rewrite_walk;
pub(crate) mod source_spans;
mod star_names;
mod temporal_reads;
mod update_paths;

#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub(crate) use action_paths::ActionPath;
use alone_step::record_alone_steps;
use assert_names::*;
use constraint_watch::*;
pub(crate) use constraint_watch::{ConstraintWatch, WATCH_MARK};
use constructor_patterns::*;
use deferred::{DeferredDecl, TemplateProject};
pub use disk::DiskProvider;
use enabled_form::EnabledGuards;
pub use file_map::FileMapProvider;
#[cfg(feature = "native")]
pub(crate) use flatten::type_only_parameter_check;
use flatten::*;
pub(crate) use generated_names::authored_name;
use guards::*;
use index_lift::*;
use index_names::*;
pub(crate) use indexed_reach::INDEXED_REACH_MARK;
use instance_assumes::*;
use instance_frames::*;
use instance_path::*;
use instance_types::*;
use instantiate::*;
use loader::*;
pub use loader::{load, load_with_expression};
use mapped::*;
use module_scope::*;
pub(crate) use names::MappedTraceInstance;
pub use names::NameTable;
pub(crate) use relation_expr::MAPPED_RANGE_MARKER;
use relation_expr::*;
use relations::*;
use resolution::*;
use rewrite::*;
pub(crate) use rewrite_names::{bare_read_callee, lifted_function, lifted_index};
use temporal_reads::*;
use update_paths::*;

const FUNCTIONS: &str = include_str!("../libraries/functions.tal");

const CHANNEL: &str = include_str!("../libraries/channel.tal");

const BITS: &str = include_str!("../libraries/bits.tal");

const BAGS: &str = include_str!("../libraries/bags.tal");

const DYADIC: &str = include_str!("../libraries/dyadic.tal");

const OPTION: &str = include_str!("../libraries/option.tal");

pub(crate) fn option_helper(name: &str) -> Option<&'static str> {
    match name {
        "option.unwrap_or" => Some("talia__option__unwrap_or"),
        "option.has_value" => Some("talia__option__has_value"),
        "option.map" => Some("talia__option__map"),
        _ => None,
    }
}

const GRAPHS: &str = include_str!("../libraries/graphs.tal");

const RELATION: &str = include_str!("../libraries/relation.tal");

pub(crate) fn inject_core_prelude(
    declarations: Vec<Decl>,
    mut names: NameTable,
) -> Result<(Vec<Decl>, NameTable)> {
    let mut prelude = parser::parse("talia:option", OPTION)?;
    for declaration in &mut prelude {
        match &mut declaration.kind {
            DeclKind::Message(constructors) => {
                names.insert_core("Option", "Option", "Option");
                for constructor in constructors {
                    names.insert_core(
                        constructor.name.clone(),
                        constructor.name.clone(),
                        constructor.name.clone(),
                    );
                }
            }
            DeclKind::Fn(_) => {
                let authored = declaration.name.clone();
                let qualified = format!("option.{authored}");
                let generated = option_helper(&qualified)
                    .expect("the embedded option prelude has only registered helpers")
                    .to_string();
                names.insert_core(generated.clone(), authored, qualified);
                declaration.name = generated;
            }
            _ => unreachable!("the option prelude contains one type and helper functions"),
        }
    }
    prelude.extend(declarations);
    Ok((prelude, names))
}

#[derive(Clone, Debug)]
pub struct ProvidedSource {
    pub name: String,
    pub canonical: String,
    pub text: String,
    pub watch_path: Option<PathBuf>,
    pub builtin: bool,
    pub package: Option<String>,
}

pub trait SourceProvider {
    fn read(&self, path: &str) -> std::result::Result<Option<ProvidedSource>, String>;
    fn is_dependency(&self, _name: &str) -> bool {
        false
    }
    fn inferred_root(&self) -> bool {
        false
    }
    fn validate_dependency_import(
        &self,
        _name: &str,
        _from_package: Option<&str>,
    ) -> std::result::Result<(), String> {
        Ok(())
    }
    fn root_description(&self) -> String;
}

#[derive(Clone, Debug)]
pub struct LoadedSource {
    pub name: String,
    pub text: String,
    pub watch_path: Option<PathBuf>,
    pub builtin: bool,
}

#[derive(Clone, Debug)]
pub struct Project {
    pub declarations: Vec<Decl>,
    pub sources: Vec<LoadedSource>,
    pub entry: String,
    pub names: NameTable,
}

impl Project {
    pub fn source_bindings(&self) -> Vec<(String, Vec<u8>)> {
        self.sources
            .iter()
            .map(|source| (source.name.clone(), source.text.as_bytes().to_vec()))
            .collect()
    }

    pub fn watch_paths(&self) -> Vec<PathBuf> {
        self.sources
            .iter()
            .filter_map(|source| source.watch_path.clone())
            .collect()
    }
}

#[derive(Clone)]
struct ModuleData {
    type_dependencies: std::cell::OnceCell<BTreeMap<String, Vec<String>>>,
    key: String,
    source: ProvidedSource,
    parsed: parser::Module,
    imports: Vec<String>,
}

#[derive(Clone)]
struct Symbol {
    generated: String,
    public: bool,
    span: Span,
}

struct UseSite {
    span: Span,
    package: Option<String>,
}

struct InstancePlan {
    owner: String,
    target: String,
    parsed: parser::Instance,
    symbols: BTreeMap<String, Symbol>,
    reference: InstanceRef,
    template_declarations: Option<Vec<Decl>>,
    template_bodies: Option<Vec<DeferredDecl>>,
    template_names: Option<NameTable>,
    template_sources: BTreeSet<String>,
}

mod symbol_scope;
use symbol_scope::SymbolScope;

struct Environment<'a> {
    globals: SymbolScope<'a>,
    namespaces: BTreeMap<String, Namespace<'a>>,
    instances: BTreeMap<String, InstanceRef>,
    hidden: Option<HiddenNames<'a>>,
    star_built_ins: BTreeMap<String, star_names::StarName>,
}

struct Namespace<'a> {
    package: String,
    symbols: &'a BTreeMap<String, Symbol>,
    boundary: bool,
    stateful_template: bool,
    parameters: Vec<String>,
}

#[derive(Clone, Default)]
struct InstanceRef {
    index: Option<(String, Expr)>,
    inner_indexed: BTreeMap<String, bool>,
    parameters: BTreeMap<String, Vec<String>>,
    module_parameters: BTreeSet<String>,
    members: BTreeMap<String, Symbol>,
    shared: BTreeSet<String>,
    states: BTreeSet<String>,
    actions: BTreeSet<String>,
    functions: BTreeSet<String>,
    updates: BTreeSet<String>,
    callables: BTreeSet<String>,
    indexed: bool,
    mapped: bool,
    external: bool,
    enabled: EnabledGuards,
}

#[cfg(test)]
mod load_cache_tests;

mod local_names;
use local_names::LocalNames;

#[cfg(test)]
mod cost_tests;

mod factored_guards;
mod factored_relations;
use factored_guards::*;

#[cfg(feature = "native")]
pub(crate) use load_cache::LoadCache;
#[cfg(feature = "native")]
pub(crate) use loader::load_cached;

#[cfg(feature = "native")]
pub(crate) fn rebase_module_file(module: &mut parser::Module, file: &str) {
    source_spans::module(module, &mut |span| span.file = file.to_owned());
}
