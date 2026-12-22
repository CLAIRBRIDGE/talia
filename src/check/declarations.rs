use super::*;

impl Checker<'_> {
    pub(super) fn run(&mut self) -> Result<()> {
        let decls = self.declarations;
        self.register_declarations(decls)?;
        self.register_global_types(decls)?;
        self.register_record_fields(decls)?;
        self.infer_function_signatures(decls)?;
        self.infer_state_annotations(decls)?;
        self.infer_declared_values(decls)?;
        self.infer_declaration_bodies(decls)?;
        self.validate_required_declarations(decls)?;
        self.validate_inferred_types(decls)?;
        self.validate_scenarios(decls)?;
        self.validate_annotations_and_cases(decls)?;
        self.enabled_cycles()?;
        self.fragment_cycles()?;
        self.derived_cycles()?;
        self.order_and_levels()?;
        Ok(())
    }
}
