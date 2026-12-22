use super::super::ast::Kind;
use super::super::{Import, Refusal};
use super::expr::Mode;
use super::{Emitter, R};

impl<'m> Emitter<'m> {
    pub(super) fn run_constant(&mut self) -> R<Import> {
        let cfg = &self.model.cfg;
        let named = cfg
            .specification
            .iter()
            .chain(&cfg.init)
            .chain(&cfg.next)
            .chain(&cfg.invariants)
            .chain(&cfg.properties)
            .chain(&cfg.constraints)
            .chain(&cfg.action_constraints)
            .chain(&cfg.symmetry)
            .chain(&cfg.view)
            .next();
        if let Some((name, at)) = named {
            return Err(Refusal::unsupported(
                at.clone(),
                &format!("{name} in the cfg of a model with no VARIABLE (census CFG11)"),
            ));
        }
        self.inf.pre_options()?;
        let computed = self.model.computed.iter().map(|(_, e)| e);
        for assumption in computed.chain(self.model.assumes.iter().map(|(_, e)| e)) {
            self.inf.expr(assumption)?;
        }
        self.inf.apply_annotations()?;
        self.inf.solve()?;
        self.name_enums()?;
        super::super::measure_unused::check(&self.inf)?;
        self.name_globals();
        self.name_records()?;
        self.assumes()?;
        self.definitions()?;
        let state = self.names.global("placeholder");
        self.out.states.push(format!("state {state}: Bool"));
        self.out.init = format!("init {{\n  {state} = True\n}}");
        self.out.step = "step {\n  next {}\n}".into();
        self.out.notes.push(format!(
            "the spec has no VARIABLE: the import adds the state {state}, which never changes, so the report counts 1 state where TLC counts 0"
        ));
        let mut import = self.assemble()?;
        import.origins = self.out.assume_names.clone();
        import.deadlock = false;
        import.constant = true;
        Ok(import)
    }

    pub(super) fn computed_at_start(&mut self) -> R<()> {
        for (entry, same) in &self.model.computed {
            let Kind::Binary(_, read, _) = &same.kind else {
                continue;
            };
            let Kind::Name(constant, _) = &read.kind else {
                continue;
            };
            if !self.may_stop_in(same, &None) {
                continue;
            }
            if !self.inf.u.complete(&self.ty_of(read)) {
                return Err(Refusal::unsupported(
                    same.at.clone(),
                    &format!(
                        "a cfg substitution {entry} whose value can stop and whose type inference cannot tell (TLC 1.7.4 computes it at the start)"
                    ),
                ));
            }
            let text = self.ex(same, &None, Mode::Plain)?;
            let talia = self.names.global(&format!("substitution_{constant}"));
            self.out
                .assumes
                .push(format!("assume {talia} {{\n  {}\n}}", text.0));
            self.out
                .assume_names
                .push((talia, entry.clone(), same.at.clone()));
        }
        Ok(())
    }
}
