use super::ir::{Clause, Formula, Rhs, Scalar, Slot, Term};

#[derive(Clone, Copy, Debug)]
pub struct ScalarId(usize);
#[derive(Clone, Copy, Debug)]
pub struct TermId(usize);
#[derive(Clone, Copy, Debug)]
pub struct FormulaId(usize);
#[derive(Clone, Copy, Debug)]
pub struct FormulasId;
#[derive(Clone, Copy, Debug)]
pub struct WritesId;

#[allow(dead_code, unreachable_patterns, unused_imports)]
#[allow(clippy::all, reason = "ISLE generates this module during the build")]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/certification_scalar.rs"));
}

struct Context<'a> {
    input: &'a [Slot],
    scalars: Vec<Scalar>,
    terms: Vec<Term>,
    formulas: Vec<Formula>,
    clauses: Vec<Formula>,
}

impl Context<'_> {
    fn term(&mut self, term: Term) -> TermId {
        let id = TermId(self.terms.len());
        self.terms.push(term);
        id
    }

    fn formula(&mut self, formula: Formula) -> FormulaId {
        let id = FormulaId(self.formulas.len());
        self.formulas.push(formula);
        id
    }

    fn slot(&mut self, slot: &Slot) -> generated::Slot {
        let rhs = match &slot.rhs {
            None => return generated::Slot::Keep { name: slot.key },
            Some(Rhs::Read(name)) => generated::Rhs::Read { name: *name },
            Some(Rhs::Literal(value)) => {
                let id = ScalarId(self.scalars.len());
                self.scalars.push(value.clone());
                generated::Rhs::Literal { value: id }
            }
        };
        generated::Slot::Assign {
            name: slot.key,
            rhs,
        }
    }
}

impl generated::Context for Context<'_> {
    fn literal(&mut self, value: ScalarId) -> TermId {
        self.term(Term::Literal(self.scalars[value.0].clone()))
    }

    fn before(&mut self, name: usize) -> TermId {
        self.term(Term::Before(name))
    }

    fn after(&mut self, name: usize) -> TermId {
        self.term(Term::After(name))
    }

    fn unchanged(&mut self, name: usize) -> FormulaId {
        self.formula(Formula::Atom(Clause::Unchanged(name)))
    }

    fn equal(&mut self, left: TermId, right: TermId) -> FormulaId {
        self.formula(Formula::Atom(Clause::Equal(
            self.terms[left.0].clone(),
            self.terms[right.0].clone(),
        )))
    }

    fn lower_slots(&mut self, _: WritesId) -> FormulasId {
        for slot in self.input {
            let source = self.slot(slot);
            let lowered = generated::constructor_lower_slot(self, &source);
            self.clauses.push(self.formulas[lowered.0].clone());
        }
        FormulasId
    }

    fn conjoin(&mut self, _: FormulasId) -> FormulaId {
        let output = self
            .clauses
            .iter()
            .cloned()
            .reduce(|left, right| Formula::Both(Box::new(left), Box::new(right)))
            .unwrap_or(Formula::Truth);
        self.formula(output)
    }
}

pub fn lower(input: &[Slot]) -> Formula {
    let mut context = Context {
        input,
        scalars: vec![],
        terms: vec![],
        formulas: vec![],
        clauses: vec![],
    };
    let output = generated::constructor_lower_next(&mut context, WritesId);
    context.formulas[output.0].clone()
}
