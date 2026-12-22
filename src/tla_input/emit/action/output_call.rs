use super::super::super::Warning;
use super::super::super::ast::{Expr, Kind};
use super::super::super::java_out::marked_output;
use super::super::super::scope::Global;
use super::super::expr::{Mode, wrap};
use super::super::stmt::{Path, Stmt};
use super::super::{Emitter, Env, R};
use super::refuse;

impl<'m> Emitter<'m> {
    pub(super) fn output_line(
        &mut self,
        e: &'m Expr,
        env: &Env<'m>,
        path: &Path,
    ) -> R<Option<Vec<Stmt>>> {
        let Some((name, args)) = marked_output(e) else {
            return Ok(None);
        };
        if !matches!(self.model.global("PrintT", &e.at), Ok(Global::Builtin(_))) {
            return Ok(None);
        }
        let mut lines = Vec::new();
        for arg in args {
            if matches!(arg.kind, Kind::Str(_) | Kind::Num(_) | Kind::Bool(_)) {
                continue;
            }
            let value = self.ex(arg, env, Mode::Action(path))?;
            let value = wrap(value, 6);
            lines.push(Stmt::Line(format!("require {value} == {value}")));
        }
        self.out.warnings.push(Warning {
            at: e.at.clone(),
            lines: vec![
                format!("{name} writes a file in TLC; Talia does not write the file."),
                format!(
                    "{name} is TRUE in TLC and changes no state here (a line of an action): Talia keeps the value TRUE and evaluates its arguments."
                ),
                "When TLC cannot write the file, TLC stops; Talia goes on.".into(),
            ],
        });
        Ok(Some(lines))
    }

    pub(super) fn refuse_output_alternatives(&self, alternatives: &'m [Expr]) -> R<()> {
        for alternative in alternatives {
            if let Some((name, _)) = marked_output(alternative) {
                return refuse(
                    &alternative.at,
                    &format!(
                        "{name} as an alternative (\\/): its value TRUE decides the result; Talia drops a call that writes a file only as a line of an action. Check the real condition directly"
                    ),
                );
            }
        }
        Ok(())
    }
}

pub(in super::super) fn refuse_output_call(e: &Expr) -> R<()> {
    let Some((name, _)) = marked_output(e) else {
        return Ok(());
    };
    refuse(
        &e.at,
        &format!(
            "{name} writes a file in TLC, and here its value decides the result (an invariant, a property, an ASSUME, Init, a guard or a value; in TLC the file can be the only sign of a failure): Talia drops it only as a line of an action. Check the real invariant directly"
        ),
    )
}

pub(in super::super) fn refuse_unmarked(
    def: &super::super::super::ast::Def,
    at: &super::super::super::Place,
) -> R<()> {
    if !super::super::super::java_out::output_call(def) {
        return Ok(());
    }
    refuse(
        at,
        &format!(
            "{} writes a file in TLC, and Talia did not recognize this call: Talia drops it only as a line of an action",
            def.name
        ),
    )
}
