use super::*;

use crate::modules::index_names::pattern_names_mut as pattern_names;

fn rename_in_block(block: &mut Block, first: usize, from: &str, to: &str) {
    for (name, value) in block.bindings.iter_mut().skip(first) {
        crate::modules::index_names::rename_index(value, from, to);
        if name == from {
            return;
        }
    }
    crate::modules::index_names::rename_index(&mut block.value, from, to);
}

impl TemporalReads<'_> {
    fn formula_reads(&self) -> BTreeSet<String> {
        self.formulas
            .values()
            .flat_map(crate::check::scoped::free_names)
            .collect()
    }

    fn fresh(name: &str, scope: &Block, reads: &BTreeSet<String>) -> String {
        let used = value_names(
            scope
                .bindings
                .iter()
                .map(|(_, value)| value)
                .chain([&scope.value]),
        );
        (1..)
            .map(|count| crate::modules::generated_names::local(name, count))
            .find(|fresh| !used.contains(fresh) && !reads.contains(fresh))
            .expect("an unused name")
    }

    pub(super) fn free_binder(
        &self,
        binder: Option<&mut String>,
        pattern: Option<&mut Pattern>,
        scope: &mut Block,
    ) {
        if self.formulas.is_empty() {
            return;
        }
        let reads = self.formula_reads();
        let names = match pattern {
            Some(pattern) => pattern_names(pattern),
            None => binder.into_iter().collect(),
        };
        for name in names {
            if reads.contains(name.as_str()) {
                let fresh = Self::fresh(name, scope, &reads);
                rename_in_block(scope, 0, name, &fresh);
                *name = fresh;
            }
        }
    }

    pub(super) fn free_lets(&self, block: &mut Block) {
        if self.formulas.is_empty() {
            return;
        }
        let reads = self.formula_reads();
        for position in 0..block.bindings.len() {
            let name = block.bindings[position].0.clone();
            if reads.contains(&name) {
                let fresh = Self::fresh(&name, block, &reads);
                rename_in_block(block, position + 1, &name, &fresh);
                block.bindings[position].0 = fresh;
            }
        }
    }
}
