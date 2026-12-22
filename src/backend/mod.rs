pub(crate) mod bounded_cases;
pub mod core;
#[cfg(test)]
mod diamond_fixture;
pub(crate) mod inductive_types;
pub(crate) mod list_bounds;
pub mod lower;
mod name_order;
mod print;
pub(crate) mod recursion;
pub mod resolve;
pub mod rewrites;
pub(crate) mod text_stop;
pub mod tla;
pub mod validate;
use crate::{artifact::Build, ast, check, check::Checked};
pub use recursion::{TLC_CANNOT_CHECK, tlc_refusal};

const DEFAULT_APALACHE_HEAP_MB: usize = 2048;

pub fn emit(checked: &Checked, module: &str) -> ast::Result<Build> {
    Ok(compile(checked, module)?.artifacts)
}

pub struct Compilation {
    pub source: core::Model,
    pub target: tla::Module,
    pub artifacts: Build,
}

#[derive(Clone, Copy, Debug)]
pub struct CompileOptions {
    pub fold_constant_eventually: bool,
    pub simplify_temporal_negation: bool,
    pub tla_passes: TlaPasses,
    pub strict_tla: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct TlaPasses {
    pub constant_hoist: bool,
    pub membership: bool,
    pub let_share: bool,
    pub inline_state_args: bool,
    pub simplify: bool,
    pub range_proof: bool,
    pub facts: EmitterFacts,
    pub unions_by_type: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum EmitterFacts {
    #[default]
    Off,
    Facts,
    NoProofs,
}

impl TlaPasses {
    pub(crate) fn none() -> Self {
        Self {
            constant_hoist: false,
            membership: false,
            let_share: false,
            inline_state_args: false,
            simplify: false,
            range_proof: false,
            facts: EmitterFacts::Off,
            unions_by_type: false,
        }
    }

    pub fn no_proofs() -> Self {
        Self {
            membership: false,
            simplify: false,
            range_proof: false,
            facts: EmitterFacts::NoProofs,
            ..Self::default()
        }
    }

    pub fn facts() -> Self {
        Self {
            facts: EmitterFacts::Facts,
            ..Self::default()
        }
    }

    pub fn for_mode(mode: EmitterFacts) -> Self {
        match mode {
            EmitterFacts::Off => Self::default(),
            EmitterFacts::Facts => Self::facts(),
            EmitterFacts::NoProofs => Self::no_proofs(),
        }
    }
}

impl Default for TlaPasses {
    fn default() -> Self {
        Self {
            constant_hoist: true,
            membership: true,
            let_share: true,
            inline_state_args: true,
            simplify: true,
            range_proof: true,
            facts: EmitterFacts::Off,
            unions_by_type: false,
        }
    }
}

impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            fold_constant_eventually: true,
            simplify_temporal_negation: true,
            tla_passes: TlaPasses::default(),
            strict_tla: false,
        }
    }
}

pub fn compile(checked: &Checked, module: &str) -> ast::Result<Compilation> {
    compile_with_options(checked, module, CompileOptions::default())
}

pub fn compile_with_options(
    checked: &Checked,
    module: &str,
    options: CompileOptions,
) -> ast::Result<Compilation> {
    compile_with_mode(checked, module, None, None, options)
}

pub fn compile_apalache(
    checked: &Checked,
    module: &str,
    length: Option<usize>,
) -> ast::Result<Compilation> {
    compile_apalache_with_options(checked, module, length, CompileOptions::default())
}

pub fn compile_apalache_with_options(
    checked: &Checked,
    module: &str,
    length: Option<usize>,
    options: CompileOptions,
) -> ast::Result<Compilation> {
    compile_with_mode(
        checked,
        module,
        Some(DEFAULT_APALACHE_HEAP_MB),
        length,
        options,
    )
}

pub fn compile_apalache_with_heap(
    checked: &Checked,
    module: &str,
    length: Option<usize>,
    heap_mb: usize,
) -> ast::Result<Compilation> {
    compile_with_mode(
        checked,
        module,
        Some(heap_mb),
        length,
        CompileOptions::default(),
    )
}

pub fn compile_apalache_inductive(checked: &Checked, module: &str) -> ast::Result<Compilation> {
    compile_apalache_inductive_with_heap(checked, module, DEFAULT_APALACHE_HEAP_MB)
}

pub(crate) fn compile_apalache_inductive_with_heap(
    checked: &Checked,
    module: &str,
    heap_mb: usize,
) -> ast::Result<Compilation> {
    let source = resolve::resolve(checked)?;
    if let Some(refused) = inductive_types::refusal(&source) {
        return Err(refused);
    }
    compile_with_mode_inner(
        checked,
        module,
        Some(heap_mb),
        None,
        CompileOptions::default(),
        Some(source),
        true,
    )
    .map_err(|mut error| {
        error.message = checked.names.translate_text(&error.message);
        error
    })
}

fn compile_with_mode(
    checked: &Checked,
    module: &str,
    apalache_heap_mb: Option<usize>,
    length: Option<usize>,
    options: CompileOptions,
) -> ast::Result<Compilation> {
    compile_with_mode_inner(
        checked,
        module,
        apalache_heap_mb,
        length,
        options,
        None,
        false,
    )
    .map_err(|mut error| {
        error.message = checked.names.translate_text(&error.message);
        error
    })
}

#[cfg(feature = "native")]
pub(crate) fn compile_resolved(
    checked: &Checked,
    module: &str,
    source: core::Model,
) -> ast::Result<Compilation> {
    compile_with_mode_inner(
        checked,
        module,
        None,
        None,
        CompileOptions::default(),
        Some(source),
        false,
    )
    .map_err(|mut error| {
        error.message = checked.names.translate_text(&error.message);
        error
    })
}

fn compile_with_mode_inner(
    checked: &Checked,
    module: &str,
    apalache_heap_mb: Option<usize>,
    length: Option<usize>,
    options: CompileOptions,
    source: Option<core::Model>,
    inductive: bool,
) -> ast::Result<Compilation> {
    crate::ledger_scope!(Model);
    if !module
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic())
        || !module
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(checked.declarations[0]
            .span
            .error("invalid generated module name"));
    }
    let mut source = match source {
        Some(source) => source,
        None => {
            let mut span = crate::observe::span("resolve");
            let source = resolve::resolve(checked)?;
            if let Some(span) = &mut span {
                span.count("source_expressions", source.expressions.len() as u64);
                span.count("source_definitions", source.definitions.len() as u64);
                span.count("source_actions", source.actions.len() as u64);
            }
            source
        }
    };
    validate::source(&source)?;
    let apalache = apalache_heap_mb.is_some();
    if apalache && !inductive {
        bounded_cases::prune_invariant_arms(&mut source, checked);
    }
    let mut span = crate::observe::span("lower");
    let mut target = if let Some(heap_mb) = apalache_heap_mb {
        let bounds_profile = crate::observe::span("apalache-list-bounds");
        let bounds = list_bounds::analyze(&source, length).map_err(|error| {
            error.span.error(format!(
                "not supported on the Apalache engine yet: cannot compute the longest length of {}: {}",
                error.name, error.reason
            ))
        })?;
        drop(bounds_profile);
        lower::lower_apalache(
            &source, module, checked, &bounds, heap_mb, options, inductive,
        )?
    } else {
        lower::lower_with_workarounds(&source, module, checked, options)?
    };
    if target.name_order.is_some() {
        crate::plan::name_order::check_module_name(checked, &source, module)?;
    }
    if let Some(span) = &mut span {
        span.count("source_expressions_in", source.expressions.len() as u64);
        span.count("arena_nodes_out", target.expressions.len() as u64);
        span.count("definitions_out", target.definitions.len() as u64);
        span.count("reachable_nodes_out", lower::reachable_nodes(&target));
    }
    drop(span);
    let mut artifacts = observed_render(&target, checked)?;
    if target.text_moved && target.name_order.is_none() {
        let span = crate::observe::span("name-order");
        let without = CompileOptions {
            tla_passes: TlaPasses::none(),
            ..options
        };
        let baseline = lower::lower_with_workarounds(&source, module, checked, without)?;
        let baseline_text = print::render(&baseline, checked)?.source;
        if name_order::keep(&mut target, &baseline, &baseline_text, &artifacts.source) {
            rewrites::note_name_order(&mut target);
            artifacts = observed_render(&target, checked)?;
        }
        drop(span);
    }
    if !apalache
        && target.name_order.is_none()
        && wrong_tag_order(options.tla_passes, &source, &artifacts.source)
    {
        let options = CompileOptions {
            tla_passes: TlaPasses {
                unions_by_type: true,
                ..options.tla_passes
            },
            ..options
        };
        let _span = crate::observe::span("unions-by-type");
        return compile_with_mode_inner(
            checked,
            module,
            apalache_heap_mb,
            length,
            options,
            Some(source),
            inductive,
        );
    }
    if let Some(log) = &target.rewrites {
        crate::observe::keep_log(log.json_lines(&target));
    }
    if apalache {
        for job in &mut artifacts.jobs {
            job.config = job
                .config
                .lines()
                .filter(|line| {
                    !line.starts_with("CONSTRAINT ")
                        && !line.starts_with("ACTION_CONSTRAINT ")
                        && !line.starts_with("VIEW ")
                })
                .collect::<Vec<_>>()
                .join("\n")
                + "\n";
        }
    }
    Ok(Compilation {
        source,
        target,
        artifacts,
    })
}

fn observed_render(target: &tla::Module, checked: &Checked) -> ast::Result<Build> {
    let mut span = crate::observe::span("print");
    let build = print::render(target, checked)?;
    if let Some(span) = &mut span {
        span.count("main_bytes", build.source.len() as u64);
        let modules = build
            .modules
            .iter()
            .map(|(_, text)| text.len() as u64)
            .sum();
        span.count("module_bytes", modules);
        let configs = build.jobs.iter().map(|job| job.config.len() as u64).sum();
        span.count("config_bytes", configs);
        span.count("jobs", build.jobs.len() as u64);
    }
    Ok(build)
}

fn wrong_tag_order(passes: TlaPasses, source: &core::Model, text: &str) -> bool {
    passes.membership
        && !passes.unions_by_type
        && name_order::before_tag(text, &lower::order_dependent_fields(source))
}

pub(crate) fn compile_nested(
    declarations: Vec<ast::Decl>,
    names: crate::modules::NameTable,
    module: &str,
    symmetric_values: &std::collections::BTreeMap<(String, String), String>,
    facts: EmitterFacts,
    strict_tla: bool,
    name_order: Option<Vec<crate::plan::name_order::Item>>,
) -> ast::Result<Build> {
    let checked = check::check_with_names(declarations, names)?;
    let source = resolve::resolve(&checked)?;
    validate::source(&source)?;
    let passes = TlaPasses::for_mode(facts);
    let nested = |passes| {
        nested_build(
            &checked,
            &source,
            module,
            symmetric_values,
            passes,
            strict_tla,
            name_order.clone(),
        )
    };
    let build = nested(passes)?;
    if name_order.is_none() && wrong_tag_order(passes, &source, &build.source) {
        let passes = TlaPasses {
            unions_by_type: true,
            ..passes
        };
        return nested(passes);
    }
    Ok(build)
}

fn nested_build(
    checked: &Checked,
    source: &core::Model,
    module: &str,
    symmetric_values: &std::collections::BTreeMap<(String, String), String>,
    passes: TlaPasses,
    strict_tla: bool,
    name_order: Option<Vec<crate::plan::name_order::Item>>,
) -> ast::Result<Build> {
    let lower = |passes| {
        let options = CompileOptions {
            tla_passes: passes,
            strict_tla,
            ..Default::default()
        };
        lower::lower_with_symmetric_values(source, module, checked, symmetric_values, options)
    };
    let mut target = lower(passes)?;
    if name_order.is_some() {
        target.name_order = name_order;
    }
    let build = print::render_nested(&target, checked)?;
    if !target.text_moved || target.name_order.is_some() {
        return Ok(build);
    }
    let baseline = lower(TlaPasses::none())?;
    let baseline_text = print::render_nested(&baseline, checked)?.source;
    if name_order::keep(&mut target, &baseline, &baseline_text, &build.source) {
        print::render_nested(&target, checked)
    } else {
        Ok(build)
    }
}
