mod bind;
pub mod bindings;
pub(crate) mod boundary;
mod calls;
pub mod checked;
mod contexts;
pub(crate) mod cost;
mod discover;
mod expression_spans;
mod expressions;
mod functions;
pub mod graph;
mod instance_actuals;
mod instance_copies;
mod instance_defaults;
mod instance_graph;
mod instance_level_checks;
mod instance_level_composition;
pub mod instance_levels;
mod instance_syntax;
mod instances;
mod labels;
mod language;
mod level_calls;
mod level_diagnostics;
mod level_except;
mod level_expressions;
mod level_language;
mod level_recursion;
mod level_shapes;
pub mod levels;
mod module_levels;
mod pending_instances;
mod profile;
mod qualified_calls;
mod recursive_scope;
mod resolver;
mod selectors;
pub mod signatures;
pub mod source;
pub mod support;
mod syntax;

pub use profile::{
    OverrideClass, ResolverKind, ResolverProfile, Resource, SourceEntry, SourceOrigin,
    SourceOverlay, StandardArchive,
};

#[cfg(test)]
mod measured_diagnostics;
#[cfg(test)]
mod measured_replay_tests;
#[cfg(test)]
mod measured_roots;
#[cfg(test)]
pub(super) mod observe;
#[cfg(test)]
mod roots_measured_tests;
#[cfg(test)]
#[path = "tests.rs"]
mod s23_p02_sources;
#[cfg(test)]
mod shadow;
#[cfg(test)]
mod shadow_graph;
#[cfg(test)]
mod shadow_tests;
#[cfg(test)]
mod test_modules;

#[cfg(test)]
#[path = "scope_tests.rs"]
mod s23_p03_scope;

#[cfg(test)]
#[path = "instance_tests.rs"]
mod s23_p04_instances;

#[cfg(test)]
#[path = "signature_tests.rs"]
mod s23_p05_signatures;

#[cfg(test)]
#[path = "obligation_tests.rs"]
mod s23_p06_obligations;

#[cfg(test)]
#[path = "payload_tests.rs"]
mod s23_p07_payload;

#[cfg(test)]
#[path = "boundary_tests.rs"]
mod s23_p08_boundaries;

#[cfg(test)]
#[path = "growth_tests.rs"]
mod s23_p08_growth;
