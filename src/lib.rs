extern crate alloc;
pub mod artifact;
pub mod ast;
pub mod backend;
#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub mod bound;
#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub mod budget;
#[cfg(feature = "native")]
pub mod certification;
pub mod check;
pub(crate) mod clock;
mod community;
pub mod dependencies;
pub mod emit;
#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub mod explore;
#[cfg(feature = "native")]
pub mod format;
#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub mod graph_file;
pub(crate) mod hash;
pub mod legacy;
#[cfg(feature = "native")]
pub mod lsp;
#[cfg(feature = "native")]
pub mod mcp;
#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub mod memory;
pub mod modules;
pub mod observe;
pub mod panic_net;
pub mod parser;
pub mod plan;
#[cfg(feature = "native")]
pub mod serve;
pub mod source_record;
pub mod stack;
pub mod structure;
#[cfg(feature = "native")]
pub mod symbolic;
pub mod test_hook;
#[cfg(feature = "native")]
#[doc(hidden)]
pub mod test_tools;
#[cfg(feature = "native")]
pub mod tla_input;
#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub mod tooling;
#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub mod trace;
pub mod view;
pub mod wasm;

#[cfg(all(test, not(feature = "counters")))]
mod chain_cost_tests;
mod source_edits;
pub(crate) mod spec_trace;
#[cfg(all(test, not(feature = "counters")))]
mod test_allocation;
