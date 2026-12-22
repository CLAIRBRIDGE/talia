use super::*;

pub(super) const MAX_READS: usize = 4;

pub(super) type Key = (usize, [[u64; 4]; MAX_READS]);
type Context = (usize, Instant);

#[derive(Default)]
pub(super) struct Memo {
    context: Option<Context>,
    passed: HashSet<Key>,
}

impl Memo {
    pub(super) fn parked_bytes(&self) -> usize {
        memory::eval_set_bytes(&self.passed)
    }
}

pub(super) fn key(expression: ExprId, reads: &[usize], state: &State<'_>) -> Key {
    let mut values = [[0; 4]; MAX_READS];
    for (value, slot) in values.iter_mut().zip(reads) {
        *value = state.0[*slot].cache_identity();
    }
    (expression.0, values)
}

impl Explorer<'_> {
    pub(super) fn invariant_memo_hit(&self, context: Context, key: &Key) -> bool {
        crate::ledger_scope!(Memo);
        self.invariant_memo.with(|memo| {
            if memo.context != Some(context) {
                memo.context = Some(context);
                memo.passed = HashSet::default();
            }
            memo.passed.contains(key)
        })
    }

    pub(super) fn invariant_memo_remember(&self, key: Key) {
        crate::ledger_scope!(Memo);
        self.invariant_memo.with(|memo| {
            if memo.passed.len() >= self.cache_bounds.memo {
                memo.passed = HashSet::default();
            }
            memo.passed.insert(key);
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{backend, check, parser};

    fn key(n: u64) -> Key {
        (1, [[n, 0, 0, 0]; MAX_READS])
    }

    #[test]
    fn overflow_replaces_the_table_and_returns_its_memory() {
        let source =
            "state x: Int\ninit { x = 0 }\nstep { next {} }\nspec main { allow Deadlock }\n";
        let checked = check::check(parser::parse("memo.tal", source).unwrap()).unwrap();
        let model = backend::resolve::resolve(&checked).unwrap();
        let arena = ValueArena::default();
        let mut explorer = Explorer::new(&model, &checked, &arena);
        explorer.cache_bounds.memo = 1000;
        let context = (7, Instant::now());
        assert!(!explorer.invariant_memo_hit(context, &key(0)));
        for n in 0..1000 {
            explorer.invariant_memo_remember(key(n));
        }
        let full = explorer.invariant_memo.lock().unwrap().passed.capacity();
        assert!(full >= 1000);
        explorer.invariant_memo_remember(key(1000));
        {
            let memo = explorer.invariant_memo.lock().unwrap();
            assert_eq!(memo.passed.len(), 1);
            assert!(
                memo.passed.capacity() < full / 8,
                "{}",
                memo.passed.capacity()
            );
        }
        assert!(explorer.invariant_memo_hit(context, &key(1000)));
        assert!(!explorer.invariant_memo_hit(context, &key(0)));
        let charged = explorer.invariant_memo.parked_bytes(Memo::parked_bytes);
        assert!(
            charged
                < memory::eval_set_bytes(&HashSet::<Key>::with_capacity_and_hasher(
                    1000,
                    Default::default()
                )) / 4
        );
    }

    #[test]
    fn a_new_search_context_replaces_the_table() {
        let source =
            "state x: Int\ninit { x = 0 }\nstep { next {} }\nspec main { allow Deadlock }\n";
        let checked = check::check(parser::parse("memo.tal", source).unwrap()).unwrap();
        let model = backend::resolve::resolve(&checked).unwrap();
        let arena = ValueArena::default();
        let explorer = Explorer::new(&model, &checked, &arena);
        let first = (1, Instant::now());
        assert!(!explorer.invariant_memo_hit(first, &key(0)));
        for n in 0..500 {
            explorer.invariant_memo_remember(key(n));
        }
        assert!(explorer.invariant_memo_hit(first, &key(7)));
        let second = (2, Instant::now());
        assert!(!explorer.invariant_memo_hit(second, &key(7)));
        assert_eq!(explorer.invariant_memo.lock().unwrap().passed.capacity(), 0);
    }
}
