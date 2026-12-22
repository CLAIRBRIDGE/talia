use super::*;

pub(super) struct SymbolScope<'a> {
    base: Option<&'a BTreeMap<String, Symbol>>,
    layers: &'a [std::sync::Arc<super::deferred_maps::SymbolLayer>],
    overlay: BTreeMap<String, Symbol>,
}
impl<'a> SymbolScope<'a> {
    pub(super) fn new() -> Self {
        Self {
            base: None,
            layers: &[],
            overlay: BTreeMap::new(),
        }
    }
    pub(super) fn borrowed(base: &'a BTreeMap<String, Symbol>) -> Self {
        Self {
            base: Some(base),
            layers: &[],
            overlay: BTreeMap::new(),
        }
    }
    pub(super) fn layered(layers: &'a [std::sync::Arc<super::deferred_maps::SymbolLayer>]) -> Self {
        Self {
            base: None,
            layers,
            overlay: BTreeMap::new(),
        }
    }
    pub(super) fn get(&self, name: &str) -> Option<&Symbol> {
        self.overlay.get(name).or_else(|| {
            self.base
                .and_then(|base| base.get(name))
                .or_else(|| super::deferred_maps::resolve(self.layers, name))
        })
    }
    pub(super) fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }
    pub(super) fn insert(&mut self, name: String, symbol: Symbol) -> Option<Symbol> {
        let previous = self.get(&name).cloned();
        self.overlay.insert(name, symbol);
        previous
    }
}
impl From<BTreeMap<String, Symbol>> for SymbolScope<'_> {
    fn from(overlay: BTreeMap<String, Symbol>) -> Self {
        Self {
            base: None,
            layers: &[],
            overlay,
        }
    }
}
impl FromIterator<(String, Symbol)> for SymbolScope<'_> {
    fn from_iter<T: IntoIterator<Item = (String, Symbol)>>(items: T) -> Self {
        BTreeMap::from_iter(items).into()
    }
}
impl std::ops::Index<&str> for SymbolScope<'_> {
    type Output = Symbol;
    fn index(&self, key: &str) -> &Symbol {
        self.get(key).expect("resolved symbol")
    }
}
