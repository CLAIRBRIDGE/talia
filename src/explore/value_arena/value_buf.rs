use super::*;

const VALUE_BUF_INLINE: usize = 16;
const SPILL_KEEP: usize = 1024;
const SPILL_POOL: usize = 1;

static PARKED_BYTES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

const VALUE_BYTES: usize = std::mem::size_of::<Value<'static>>();

#[allow(dead_code)]
pub(in crate::explore) const PARKED_BYTES_PER_THREAD: usize = SPILL_POOL * SPILL_KEEP * VALUE_BYTES;

#[allow(dead_code)]
pub(in crate::explore) fn parked_bytes() -> usize {
    PARKED_BYTES.load(std::sync::atomic::Ordering::Relaxed)
}

struct Pool(Vec<Vec<Value<'static>>>);

impl Drop for Pool {
    fn drop(&mut self) {
        let bytes: usize = self.0.iter().map(|v| v.capacity() * VALUE_BYTES).sum();
        PARKED_BYTES.fetch_sub(bytes, std::sync::atomic::Ordering::Relaxed);
    }
}

thread_local! {
    static SPILLS: std::cell::RefCell<Pool> = const { std::cell::RefCell::new(Pool(Vec::new())) };
    #[cfg(feature = "counters")]
    static HELD: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn take_spill<'a>() -> Vec<Value<'a>> {
    let parked = SPILLS.with(|pool| pool.borrow_mut().0.pop());
    #[cfg(feature = "counters")]
    {
        use crate::explore::counters::slots as c;
        let depth = HELD.with(|held| {
            held.set(held.get() + 1);
            held.get()
        });
        let slot = match depth {
            1 => &c::spill_depth_1,
            2 => &c::spill_depth_2,
            3 => &c::spill_depth_3,
            4 => &c::spill_depth_4,
            5 => &c::spill_depth_5,
            _ => &c::spill_depth_6_or_more,
        };
        slot.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let hit = if parked.is_some() {
            &c::spill_pool_hits
        } else {
            &c::spill_pool_misses
        };
        hit.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
    let parked = parked.unwrap_or_default();
    PARKED_BYTES.fetch_sub(
        parked.capacity() * VALUE_BYTES,
        std::sync::atomic::Ordering::Relaxed,
    );
    // SAFETY: a parked vector is empty, so no value of the erased lifetime is in it, and
    // `Value<'a>` has one layout for every `'a`.
    unsafe { std::mem::transmute::<Vec<Value<'static>>, Vec<Value<'a>>>(parked) }
}

#[cfg(test)]
pub(in crate::explore) fn parked_spill_capacity() -> usize {
    SPILLS.with(|pool| pool.borrow().0.iter().map(Vec::capacity).sum())
}

pub(in crate::explore) struct ValueBuf<'a> {
    inline: [Value<'a>; VALUE_BUF_INLINE],
    len: usize,
    spill: Vec<Value<'a>>,
}
impl<'a> ValueBuf<'a> {
    pub(in crate::explore) fn new() -> Self {
        Self {
            inline: [Value::Bool(false); VALUE_BUF_INLINE],
            len: 0,
            spill: Vec::new(),
        }
    }
    pub(in crate::explore) fn push(&mut self, value: Value<'a>) {
        if self.len < VALUE_BUF_INLINE && self.spill.is_empty() {
            self.inline[self.len] = value;
            self.len += 1;
            return;
        }
        if self.spill.is_empty() {
            if self.spill.capacity() == 0 {
                self.spill = take_spill();
            }
            self.spill.reserve(self.len * 2);
            self.spill.extend_from_slice(&self.inline[..self.len]);
        }
        self.spill.push(value);
    }
    pub(in crate::explore) fn extend_from_slice(&mut self, values: &[Value<'a>]) {
        for value in values {
            self.push(*value);
        }
    }
    pub(in crate::explore) fn as_slice(&self) -> &[Value<'a>] {
        if self.spill.is_empty() {
            &self.inline[..self.len]
        } else {
            &self.spill
        }
    }
    pub(in crate::explore) fn as_mut_slice(&mut self) -> &mut [Value<'a>] {
        if self.spill.is_empty() {
            &mut self.inline[..self.len]
        } else {
            &mut self.spill
        }
    }
}

impl Drop for ValueBuf<'_> {
    fn drop(&mut self) {
        if self.spill.capacity() == 0 {
            return;
        }
        #[cfg(feature = "counters")]
        let _ = HELD.try_with(|held| held.set(held.get().saturating_sub(1)));
        if self.spill.capacity() > SPILL_KEEP {
            return;
        }
        let mut spill = std::mem::take(&mut self.spill);
        spill.clear();
        // SAFETY: the vector is empty; see `take_spill`.
        let spill = unsafe { std::mem::transmute::<Vec<Value<'_>>, Vec<Value<'static>>>(spill) };
        let bytes = spill.capacity() * VALUE_BYTES;
        let parked = SPILLS
            .try_with(|pool| {
                let mut pool = pool.borrow_mut();
                if pool.0.len() < SPILL_POOL {
                    pool.0.push(spill);
                    true
                } else {
                    false
                }
            })
            .unwrap_or(false);
        if parked {
            PARKED_BYTES.fetch_add(bytes, std::sync::atomic::Ordering::Relaxed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spill_is_reused_between_buffers_and_stays_bounded() {
        let fill = |count: usize| {
            let mut buf = ValueBuf::new();
            for index in 0..count {
                buf.push(Value::Int(index as i64));
            }
            assert_eq!(buf.as_slice().len(), count);
            assert!(
                buf.as_slice()
                    .iter()
                    .enumerate()
                    .all(|(i, v)| *v == Value::Int(i as i64))
            );
        };
        fill(100);
        let first = parked_spill_capacity();
        assert!(first >= 100, "the spill was not parked");
        fill(100);
        assert_eq!(
            parked_spill_capacity(),
            first,
            "the second buffer grew a new spill"
        );
        fill(SPILL_KEEP * 4);
        assert!(parked_spill_capacity() <= SPILL_POOL * SPILL_KEEP);
        let nested = |depth: usize| {
            fn go(depth: usize) {
                let mut buf = ValueBuf::new();
                for index in 0..40 {
                    buf.push(Value::Int(index));
                }
                if depth > 0 {
                    go(depth - 1);
                }
            }
            go(depth)
        };
        nested(12);
        assert!(parked_spill_capacity() <= SPILL_POOL * SPILL_KEEP);
    }

    #[test]
    fn parked_bytes_count_this_thread_and_respect_the_cap() {
        let local = |_: ()| parked_spill_capacity() * VALUE_BYTES;
        let mut buf = ValueBuf::new();
        for index in 0..SPILL_KEEP * 2 {
            buf.push(Value::Int(index as i64));
        }
        drop(buf);
        assert_eq!(local(()), 0);
        let mut buf = ValueBuf::new();
        for index in 0..100 {
            buf.push(Value::Int(index));
        }
        drop(buf);
        assert!(local(()) >= 100 * VALUE_BYTES);
        assert!(parked_bytes() >= local(()));
        assert!(local(()) <= PARKED_BYTES_PER_THREAD);
        let before = parked_bytes();
        let parked_in_thread = std::thread::spawn(|| {
            let mut buf = ValueBuf::new();
            for index in 0..100 {
                buf.push(Value::Int(index));
            }
            drop(buf);
            parked_spill_capacity() * VALUE_BYTES
        })
        .join()
        .unwrap();
        assert!(parked_in_thread >= 100 * VALUE_BYTES);
        assert!(parked_bytes() < before + parked_in_thread + PARKED_BYTES_PER_THREAD * 8);
    }
}
