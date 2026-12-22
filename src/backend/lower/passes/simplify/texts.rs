use super::facts::LARGEST_FACT;
use super::*;

impl Simplify<'_, '_> {
    pub(super) fn fewest_visits(&self, id: TlaId) -> usize {
        if let Some(found) = self.fewest.borrow().get(&id.0) {
            return *found;
        }
        let count = crate::stack::maybe_grow(|| {
            use tla::Kind as K;
            let mut count = 1;
            let mut add = |child: TlaId| {
                if count <= LARGEST_FACT {
                    count += self.fewest_visits(child);
                }
            };
            let kind = self.kind(id);
            match kind {
                K::Name(_) => {}
                _ if prime_form(kind) || matches!(kind, K::Prime(_)) => {}
                K::Call(function, arguments)
                    if matches!(self.kind(*function), K::Builtin(tla::Builtin::Assert)) =>
                {
                    add(arguments[0]);
                }
                K::If { condition, yes, .. } if self.check_condition(*condition).is_some() => {
                    add(self.check_condition(*condition).unwrap());
                    add(*yes);
                }
                _ => {
                    let mut copy = kind.clone();
                    children(&mut copy, |child| add(*child));
                }
            }
            count.min(LARGEST_FACT + 1)
        });
        self.fewest.borrow_mut().insert(id.0, count);
        count
    }
}
