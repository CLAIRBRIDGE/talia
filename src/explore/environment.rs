use super::*;
use std::cell::RefCell;
use std::ops::{Index, IndexMut};

#[derive(Default)]
struct Storage<'a> {
    slots: Vec<Option<Value<'a>>>,
    dirty: Vec<bool>,
    touched: Vec<usize>,
    undo: Vec<(usize, Option<Value<'a>>)>,
}
thread_local! {
    static ENVIRONMENTS: RefCell<Vec<Storage<'static>>> = const { RefCell::new(Vec::new()) };
}

pub(super) fn parked_thread_bytes() -> usize {
    ENVIRONMENTS.with_borrow(|pool| {
        pool.iter().fold(memory::vec_bytes(pool), |bytes, storage| {
            bytes
                .saturating_add(memory::vec_bytes(&storage.slots))
                .saturating_add(memory::vec_bytes(&storage.dirty))
                .saturating_add(memory::vec_bytes(&storage.touched))
                .saturating_add(memory::vec_bytes(&storage.undo))
        })
    })
}

pub(super) struct Environment<'a>(Storage<'a>);
impl<'a> Environment<'a> {
    pub fn new(symbols: usize) -> Self {
        let mut storage: Storage<'a> =
            ENVIRONMENTS.with(|pool| pool.borrow_mut().pop().unwrap_or_default());
        storage.slots.resize_with(symbols, || None);
        storage.dirty.resize(symbols, false);
        Self(storage)
    }
    pub fn iter(&self) -> std::slice::Iter<'_, Option<Value<'a>>> {
        self.0.slots.iter()
    }
    pub fn mark(&self) -> usize {
        self.0.undo.len()
    }
    pub fn bind(&mut self, symbol: usize, value: Option<Value<'a>>) {
        let old = std::mem::replace(&mut self[symbol], value);
        self.0.undo.push((symbol, old));
    }
    pub fn truncate(&mut self, mark: usize) {
        while self.0.undo.len() > mark {
            let (symbol, value) = self.0.undo.pop().unwrap();
            self.0.slots[symbol] = value;
        }
    }
}
impl<'a> Index<usize> for Environment<'a> {
    type Output = Option<Value<'a>>;
    fn index(&self, symbol: usize) -> &Self::Output {
        &self.0.slots[symbol]
    }
}
impl<'a> IndexMut<usize> for Environment<'a> {
    fn index_mut(&mut self, symbol: usize) -> &mut Self::Output {
        if !self.0.dirty[symbol] {
            self.0.dirty[symbol] = true;
            self.0.touched.push(symbol);
        }
        &mut self.0.slots[symbol]
    }
}
impl<'a> Drop for Environment<'a> {
    fn drop(&mut self) {
        let mut storage = std::mem::take(&mut self.0);
        for symbol in storage.touched.drain(..) {
            storage.slots[symbol] = None;
            storage.dirty[symbol] = false;
        }
        storage.undo.clear();
        // SAFETY: all value-bearing entries have been cleared above. Only
        // empty allocation buffers survive in TLS; no arena borrow escapes.
        let storage: Storage<'static> = unsafe { std::mem::transmute(storage) };
        ENVIRONMENTS.with(|pool| pool.borrow_mut().push(storage));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn nested_bindings_restore_and_recycled_storage_is_empty() {
        let mut env = Environment::new(10);
        env[3] = Some(Value::Int(1));
        let outer = env.mark();
        env.bind(3, Some(Value::Int(2)));
        let inner = env.mark();
        env.bind(3, Some(Value::Int(3)));
        env.truncate(inner);
        assert_eq!(env[3], Some(Value::Int(2)));
        env.truncate(outer);
        assert_eq!(env[3], Some(Value::Int(1)));
        env.bind(5, Some(Value::Int(5)));
        drop(env);
        assert!(Environment::new(6).iter().all(Option::is_none));
    }
}
