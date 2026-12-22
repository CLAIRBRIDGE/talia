use super::super::ast::{DefBody, Expr, Kind};
use super::super::scope::Global;
use super::Emitter;

impl<'m> Emitter<'m> {
    pub(super) fn plain_live(&self, e: &'m Expr, depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        match &e.kind {
            Kind::Junction(_, items) => items.iter().all(|item| self.plain_live(item, depth + 1)),
            Kind::Quant(_, _, body) => self.plain_live(body, depth + 1),
            Kind::Eventually(inner) => {
                matches!(&inner.kind, Kind::Always(p) if self.level_of(p) <= 1)
            }
            Kind::Always(inner) => {
                matches!(&inner.kind, Kind::Eventually(p) if self.level_of(p) <= 1)
            }
            Kind::Name(name, args) if args.is_empty() => match self.model.global(name, &e.at) {
                Ok(Global::Def(def)) if def.params.is_empty() => {
                    matches!(&def.body, DefBody::Expr(body) if self.plain_live(body, depth + 1))
                }
                _ => false,
            },
            _ => false,
        }
    }
}
