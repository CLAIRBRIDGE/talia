use super::super::ast::Def;
use super::super::{Place, Refusal};
use super::expr::Mode;
use super::{Bind, Emitter, Env, R, lookup};

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

impl<'m> Emitter<'m> {
    pub(super) fn measure(&mut self, def: &'m Def, env: &Env<'m>) -> R<String> {
        if let Some(measure) = self.model.measures.get(&def.name) {
            let text = self.ex(measure, env, Mode::Plain)?.0;
            return Ok(format!("\n  decreases {text}\n"));
        }
        let Some(param) = self.inf.measures.get(&def.name).cloned() else {
            return Ok(String::new());
        };
        let Some(Bind::Name(talia, _)) = lookup(env, &param) else {
            return refuse(&def.at, "a measure that names no parameter");
        };
        self.out.notes.push(format!(
            "{}: the recursion of {} decreases its parameter {param} (a division with a base case on it); the import writes \"decreases {talia}\", which each engine checks at each call",
            def.at, def.name
        ));
        Ok(format!("\n  decreases {talia}\n"))
    }
}
