pub use crate::artifact::{Build, Job, quote, span_json};
pub fn emit(model: &crate::check::Checked, module: &str) -> crate::ast::Result<Build> {
    crate::backend::emit(model, module)
}
