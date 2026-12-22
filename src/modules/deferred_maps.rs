use super::*;
use std::sync::Arc;

pub(super) struct SymbolLayer {
    symbols: BTreeMap<String, Symbol>,
    generated: BTreeSet<String>,
}

impl SymbolLayer {
    fn new(symbols: BTreeMap<String, Symbol>) -> Arc<Self> {
        #[cfg(test)]
        super::deferred::work::add(super::deferred::work::SYMBOLS_COPIED, symbols.len());
        let generated = symbols
            .values()
            .map(|symbol| symbol.generated.clone())
            .collect();
        Arc::new(Self { symbols, generated })
    }
}

pub(super) fn resolve<'a>(layers: &'a [Arc<SymbolLayer>], name: &str) -> Option<&'a Symbol> {
    let mut resolved: Option<&'a Symbol> = None;
    for layer in layers {
        let key = resolved.map_or(name, |symbol| symbol.generated.as_str());
        if let Some(symbol) = layer.symbols.get(key) {
            resolved = Some(symbol);
        }
    }
    resolved
}

#[derive(Clone, Default)]
pub(super) struct RewriteMap {
    layers: Vec<Arc<SymbolLayer>>,
    pub(super) values: BTreeMap<String, Expr>,
    pub(super) types: BTreeMap<String, TypeSyntax>,
}

impl RewriteMap {
    pub(super) fn new(
        symbols: BTreeMap<String, Symbol>,
        values: BTreeMap<String, Expr>,
        types: BTreeMap<String, TypeSyntax>,
    ) -> Self {
        let layers = if symbols.is_empty() {
            Vec::new()
        } else {
            vec![SymbolLayer::new(symbols)]
        };
        Self {
            layers,
            values,
            types,
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.layers.is_empty() && self.values.is_empty() && self.types.is_empty()
    }

    pub(super) fn has_syntax(&self) -> bool {
        !self.values.is_empty() || !self.types.is_empty()
    }

    pub(super) fn symbol(&self, name: &str) -> Option<&Symbol> {
        resolve(&self.layers, name)
    }

    pub(super) fn environment(&self) -> Environment<'_> {
        Environment {
            globals: SymbolScope::layered(&self.layers),
            namespaces: BTreeMap::new(),
            instances: BTreeMap::new(),
            hidden: None,
            star_built_ins: BTreeMap::new(),
        }
    }

    fn flattened(&self) -> Self {
        let mut flat: BTreeMap<String, Symbol> = BTreeMap::new();
        for layer in &self.layers {
            let mut next = layer.symbols.clone();
            for (name, symbol) in flat {
                let renamed = layer
                    .symbols
                    .get(&symbol.generated)
                    .cloned()
                    .unwrap_or(symbol);
                next.insert(name, renamed);
            }
            flat = next;
        }
        Self::new(flat, self.values.clone(), self.types.clone())
    }

    pub(super) fn compose(&self, outer: &Self) -> Result<Self> {
        let reaches_outer_syntax = outer.values.keys().chain(outer.types.keys()).any(|key| {
            self.layers
                .iter()
                .any(|layer| layer.generated.contains(key))
        });
        if outer.layers.len() > 1 || reaches_outer_syntax {
            return self.flattened().compose_flat(&outer.flattened());
        }
        let mut composed = outer.clone();
        let mut layers = self.layers.clone();
        layers.append(&mut composed.layers);
        composed.layers = layers;
        composed
            .values
            .retain(|name, _| self.symbol(name).is_none());
        composed.types.retain(|name, _| self.symbol(name).is_none());
        self.rewrite_syntax_into(outer, &mut composed)?;
        Ok(composed)
    }

    fn compose_flat(&self, outer: &Self) -> Result<Self> {
        let mut symbols = outer
            .layers
            .first()
            .map(|layer| layer.symbols.clone())
            .unwrap_or_default();
        let mut composed = Self {
            layers: Vec::new(),
            values: outer.values.clone(),
            types: outer.types.clone(),
        };
        let inner = self.layers.first().map(|layer| &layer.symbols);
        for (name, symbol) in inner.into_iter().flatten() {
            symbols.insert(
                name.clone(),
                outer.symbol(&symbol.generated).unwrap_or(symbol).clone(),
            );
            composed.values.remove(name);
            if let Some(value) = outer.values.get(&symbol.generated) {
                composed.values.insert(name.clone(), value.clone());
            }
            composed.types.remove(name);
            if let Some(ty) = outer.types.get(&symbol.generated) {
                composed.types.insert(name.clone(), ty.clone());
            }
        }
        if !symbols.is_empty() {
            composed.layers.push(SymbolLayer::new(symbols));
        }
        self.rewrite_syntax_into(outer, &mut composed)?;
        Ok(composed)
    }

    fn rewrite_syntax_into(&self, outer: &Self, composed: &mut Self) -> Result<()> {
        let environment = outer.environment();
        let mut rewrite = Rewriter {
            environment: &environment,
            locals: LocalNames::default(),
            type_variables: BTreeSet::new(),
            values: &outer.values,
            types: &outer.types,
            current_index: None,
            lift: &IndexLift::default(),
            write_target: false,
            initial_write: false,
            fairness_target: false,
            value_names: None,
        };
        for (name, value) in &self.values {
            let mut value = value.clone();
            rewrite.expr(&mut value)?;
            composed.values.insert(name.clone(), value);
        }
        for (name, ty) in &self.types {
            let mut ty = ty.clone();
            rewrite.type_syntax(&mut ty)?;
            composed.types.insert(name.clone(), ty);
        }
        Ok(())
    }

    pub(super) fn relocate(&mut self, visit: &mut dyn FnMut(&mut Span)) {
        for value in self.values.values_mut() {
            source_spans::expr(value, visit);
        }
        for ty in self.types.values_mut() {
            source_spans::ty(ty, visit);
        }
    }
}
