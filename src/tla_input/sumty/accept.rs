use super::decl::Payload;
use super::resolve::{Member, Resolver};
use super::ty::{Nil, STy, describe};

const MAX_DEPTH: usize = 16;

impl Resolver<'_> {
    pub fn ctors_for(&self, sum: usize, ty: &STy) -> Vec<usize> {
        self.ctors_for_at(sum, ty, 0)
    }

    fn ctors_for_at(&self, sum: usize, ty: &STy, depth: usize) -> Vec<usize> {
        let decl = &self.tables.sums[sum];
        let enum_payloads: Vec<usize> = (0..decl.ctors.len())
            .filter(|c| matches!(decl.ctors[*c].payload, Payload::One(STy::Enum(_))))
            .collect();
        match ty {
            STy::Enum(e) => enum_payloads
                .iter()
                .copied()
                .filter(|c| matches!(decl.ctors[*c].payload, Payload::One(STy::Enum(x)) if x == *e))
                .collect(),
            STy::Lone(_) if enum_payloads.len() == 1 => enum_payloads,
            STy::Unknown => Vec::new(),
            _ => (0..decl.ctors.len())
                .filter(|c| self.accepts(&decl.value_ty(*c), ty, depth + 1))
                .collect(),
        }
    }

    pub fn accepts(&self, slot: &STy, ty: &STy, depth: usize) -> bool {
        if depth > MAX_DEPTH {
            return false;
        }
        if slot == ty || matches!(ty, STy::Unknown) {
            return true;
        }
        match (slot, ty) {
            (STy::Sum(s), _) => !self.ctors_for_at(*s, ty, depth + 1).is_empty(),
            (STy::Opt(_, nil), STy::Atom(a)) => *nil == Nil::Atom(*a),
            (STy::Opt(_, nil), STy::Lone(l)) if *nil == Nil::Lone(*l) => true,
            (STy::Opt(payload, _), _) => self.accepts(payload, ty, depth + 1),
            (STy::Enum(_), STy::Enum(_) | STy::Lone(_)) => true,
            _ if slot.head() == ty.head() => slot
                .comps()
                .iter()
                .zip(ty.comps())
                .all(|(s, t)| self.accepts(s, &t, depth + 1)),
            _ => false,
        }
    }

    pub fn join(&mut self, a: &STy, b: &STy) -> Result<STy, String> {
        if a == b || matches!(b, STy::Unknown) {
            return Ok(a.clone());
        }
        if matches!(a, STy::Unknown) {
            return Ok(b.clone());
        }
        match (a, b) {
            (STy::Enum(_) | STy::Lone(_), STy::Enum(_) | STy::Lone(_)) => {
                let (x, y) = (member(a), member(b));
                let (low, high) = if x < y { (x, y) } else { (y, x) };
                self.aliases.insert((high, low));
                Ok(match low {
                    Member::Enum(e) => STy::Enum(e),
                    Member::Lone(l) => STy::Lone(l),
                })
            }
            (STy::Sum(_) | STy::Opt(..), _) if self.accepts(a, b, 0) => Ok(a.clone()),
            (_, STy::Sum(_) | STy::Opt(..)) if self.accepts(b, a, 0) => Ok(b.clone()),
            _ if a.head() == b.head() => {
                let mut comps = Vec::new();
                for (x, y) in a.comps().iter().zip(b.comps()) {
                    comps.push(self.join(x, &y)?);
                }
                Ok(STy::build(&a.head().expect("a known head"), comps))
            }
            _ => Err(format!(
                "one value has two kinds: {} and {} (typing class T2)",
                describe(&a.head().expect("known"), self.tables),
                describe(&b.head().expect("known"), self.tables)
            )),
        }
    }
}

fn member(ty: &STy) -> Member {
    match ty {
        STy::Enum(e) => Member::Enum(*e),
        STy::Lone(l) => Member::Lone(*l),
        _ => unreachable!("a model value"),
    }
}
