use super::*;
use std::cell::RefCell;

const VALUE_CAP: usize = 1024;
const MEMO_CAP: usize = 64;

thread_local! {
    static VALUES: RefCell<Vec<Value<'static>>> = const { RefCell::new(Vec::new()) };
    static MEMO: RefCell<Option<super::range_checks::RangeMemo>> = const { RefCell::new(None) };
}

pub(super) fn with_values<'a, R>(f: impl FnOnce(&mut Vec<Value<'a>>) -> R) -> R {
    let parked = VALUES.with(|slot| std::mem::take(&mut *slot.borrow_mut()));
    // SAFETY: the parked vector is empty, so no value of the erased lifetime exists in
    // it. `Value<'a>` has one layout for every `'a`. The vector is cleared before it
    // is parked again.
    let mut values: Vec<Value<'a>> = unsafe { std::mem::transmute(parked) };
    let result = f(&mut values);
    values.clear();
    if values.capacity() > VALUE_CAP {
        values.shrink_to(VALUE_CAP);
    }
    // SAFETY: the same, the vector is empty.
    let parked: Vec<Value<'static>> = unsafe { std::mem::transmute(values) };
    VALUES.with(|slot| {
        let mut slot = slot.borrow_mut();
        if slot.capacity() < parked.capacity() {
            *slot = parked;
        }
    });
    result
}

pub(super) fn take_values<'a>() -> Vec<Value<'a>> {
    let parked = VALUES.with(|slot| std::mem::take(&mut *slot.borrow_mut()));
    // SAFETY: as in `with_values`: the parked vector is empty.
    unsafe { std::mem::transmute::<Vec<Value<'static>>, Vec<Value<'a>>>(parked) }
}

pub(super) fn put_values(mut values: Vec<Value<'_>>) {
    values.clear();
    if values.capacity() > VALUE_CAP {
        return;
    }
    // SAFETY: the vector is empty.
    let parked = unsafe { std::mem::transmute::<Vec<Value<'_>>, Vec<Value<'static>>>(values) };
    VALUES.with(|slot| {
        let mut slot = slot.borrow_mut();
        if slot.capacity() < parked.capacity() {
            *slot = parked;
        }
    });
}

pub(super) fn with_memo<R>(f: impl FnOnce(&mut super::range_checks::RangeMemo) -> R) -> R {
    let mut memo = MEMO
        .with(|slot| slot.borrow_mut().take())
        .unwrap_or_default();
    let result = f(&mut memo);
    memo.clear();
    if memo.capacity() > MEMO_CAP {
        memo.shrink_to(MEMO_CAP);
    }
    MEMO.with(|slot| *slot.borrow_mut() = Some(memo));
    result
}

const STATE_BUDGET: usize = 128 * 1024;

static STATE_PARKED_BYTES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
const VALUE_BYTES: usize = std::mem::size_of::<Value<'static>>();

#[allow(dead_code)]
pub(super) const STATE_PARKED_BYTES_PER_THREAD: usize = STATE_BUDGET;

#[allow(dead_code)]
pub(super) fn parked_state_bytes() -> usize {
    STATE_PARKED_BYTES.load(std::sync::atomic::Ordering::Relaxed)
}

struct StatePool(Vec<Vec<Value<'static>>>, usize);

impl Drop for StatePool {
    fn drop(&mut self) {
        let bytes: usize = self.0.iter().map(|v| v.capacity() * VALUE_BYTES).sum();
        STATE_PARKED_BYTES.fetch_sub(bytes, std::sync::atomic::Ordering::Relaxed);
    }
}

thread_local! {
    static STATES: RefCell<StatePool> = const { RefCell::new(StatePool(Vec::new(), 0)) };
}

pub(super) fn take_state_vec<'a>(fresh_capacity: usize) -> Vec<Value<'a>> {
    let parked = STATES.with(|pool| {
        let mut pool = pool.borrow_mut();
        let parked = pool.0.pop();
        if let Some(parked) = &parked {
            pool.1 -= parked.capacity() * VALUE_BYTES;
        }
        parked
    });
    #[cfg(feature = "counters")]
    {
        use crate::explore::counters::slots as c;
        let slot = if parked.is_some() {
            &c::state_pool_hits
        } else {
            &c::state_pool_misses
        };
        slot.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
    let Some(parked) = parked else {
        return Vec::with_capacity(fresh_capacity);
    };
    STATE_PARKED_BYTES.fetch_sub(
        parked.capacity() * VALUE_BYTES,
        std::sync::atomic::Ordering::Relaxed,
    );
    // SAFETY: a parked vector is empty, and `Value<'a>` has one layout for every `'a`.
    unsafe { std::mem::transmute::<Vec<Value<'static>>, Vec<Value<'a>>>(parked) }
}

pub(super) fn state_vec_from<'a>(values: &[Value<'a>]) -> Vec<Value<'a>> {
    let mut vec = take_state_vec(values.len());
    vec.extend_from_slice(values);
    vec
}

pub(super) fn recycle_state_vec(mut vec: Vec<Value<'_>>) {
    let bytes = vec.capacity() * VALUE_BYTES;
    if bytes == 0 || bytes > STATE_BUDGET {
        return;
    }
    vec.clear();
    // SAFETY: the vector is empty.
    let vec = unsafe { std::mem::transmute::<Vec<Value<'_>>, Vec<Value<'static>>>(vec) };
    let _len = STATES
        .try_with(|pool| {
            let mut pool = pool.borrow_mut();
            if pool.1 + bytes <= STATE_BUDGET {
                pool.0.push(vec);
                pool.1 += bytes;
                STATE_PARKED_BYTES.fetch_add(bytes, std::sync::atomic::Ordering::Relaxed);
                #[cfg(feature = "counters")]
                crate::explore::counters::slots::state_pool_peak
                    .fetch_max(pool.0.len() as u64, std::sync::atomic::Ordering::Relaxed);
                pool.0.len()
            } else {
                #[cfg(feature = "counters")]
                crate::explore::counters::slots::state_pool_full
                    .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                0
            }
        })
        .unwrap_or(0);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_values_scratch_is_independent_and_bounded() {
        let outer = with_values(|outer| {
            outer.push(Value::Int(1));
            let inner = with_values(|inner| {
                assert!(inner.is_empty());
                inner.push(Value::Int(2));
                inner.len()
            });
            assert_eq!(outer.len(), 1);
            inner
        });
        assert_eq!(outer, 1);
        with_values(|values| {
            assert!(values.is_empty());
            values.resize(VALUE_CAP * 4, Value::Bool(true));
        });
        let kept = VALUES.with(|slot| slot.borrow().capacity());
        assert!(kept <= VALUE_CAP, "kept capacity {kept} above the cap");
    }

    #[test]
    fn memo_scratch_starts_empty_and_stays_bounded() {
        for round in 0..3 {
            with_memo(|memo| {
                assert!(memo.is_empty(), "round {round}");
                for index in 0..MEMO_CAP * 8 {
                    memo.insert((index, round, Vec::new()), true);
                }
            });
        }
        let kept = MEMO.with(|slot| slot.borrow().as_ref().map_or(0, |memo| memo.capacity()));
        assert!(kept <= MEMO_CAP * 2, "kept capacity {kept} above the cap");
    }

    #[test]
    fn a_fresh_two_field_state_fits_two_slots_and_reuses_its_storage() {
        std::thread::spawn(|| {
            let pair = [Value::Int(1), Value::Int(2)];
            let fresh = state_vec_from(&pair);
            assert_eq!(fresh.capacity(), pair.len());
            let block = fresh.as_ptr();
            recycle_state_vec(fresh);
            assert_eq!(STATES.with(|pool| pool.borrow().1), 2 * VALUE_BYTES);
            let reused = state_vec_from(&pair);
            assert_eq!(reused.as_ptr(), block);
            assert_eq!(reused, pair);
            assert_eq!(STATES.with(|pool| pool.borrow().1), 0);
            recycle_state_vec(reused);
            let wider = [Value::Int(3); 5];
            assert_eq!(state_vec_from(&wider), wider);
        })
        .join()
        .unwrap();
    }

    #[test]
    fn dropped_states_park_their_vectors_within_the_budget() {
        let local = || STATES.with(|pool| pool.borrow().1);
        let fresh = std::thread::spawn(move || {
            assert_eq!(local(), 0);
            let state = State(state_vec_from(&[
                Value::Int(1),
                Value::Int(2),
                Value::Int(3),
            ]));
            let pointer = state.0.as_ptr();
            drop(state);
            assert!(local() >= 3 * VALUE_BYTES);
            let next = State(state_vec_from(&[Value::Int(7)]));
            assert_eq!(next.0.as_ptr(), pointer);
            assert_eq!(next.0, vec![Value::Int(7)]);
            drop(next);
            let many: Vec<_> = (0..4096)
                .map(|index| State(state_vec_from(&[Value::Int(index); 14])))
                .collect();
            drop(many);
            assert!(local() <= STATE_BUDGET, "parked {} bytes", local());
            assert!(local() + VALUE_BYTES * 14 > STATE_BUDGET);
            let before = local();
            drop(State(vec![Value::Bool(true); STATE_BUDGET]));
            assert_eq!(local(), before);
        });
        fresh.join().unwrap();
    }

    #[test]
    fn a_burst_of_states_within_the_budget_is_served_from_the_pool() {
        std::thread::spawn(|| {
            let burst = |count: usize| -> Vec<usize> {
                let states: Vec<_> = (0..count)
                    .map(|index| State(state_vec_from(&[Value::Int(index as i64); 4])))
                    .collect();
                let mut blocks: Vec<usize> = states
                    .iter()
                    .map(|state| state.0.as_ptr() as usize)
                    .collect();
                blocks.sort_unstable();
                blocks
            };
            let first = burst(900);
            let second = burst(900);
            assert_eq!(first, second, "the second burst allocated new blocks");
            let third = burst(900);
            assert_eq!(first, third);
        })
        .join()
        .unwrap();
    }
}
