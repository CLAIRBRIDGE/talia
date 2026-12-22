use super::*;

mod constant_hoist;
mod inline_args;
mod membership;
pub(crate) use membership::order_dependent_fields;
mod simplify;
pub(super) use simplify::prime_form;

struct Pass {
    name: &'static str,
    enabled: fn(&Lowering<'_>) -> bool,
    run: fn(&mut Lowering<'_>),
}

const BEFORE_VALIDATION: &[Pass] = &[
    Pass {
        name: "pick-guards",
        enabled: |_| true,
        run: |lowering| lowering.drop_proved_pick_guards(),
    },
    Pass {
        name: "pick-filters",
        enabled: |_| true,
        run: |lowering| lowering.share_total_pick_filters(),
    },
    Pass {
        name: "simplify",
        enabled: |lowering| {
            !lowering.apalache && lowering.tla_passes.simplify && lowering.proofs_on()
        },
        run: simplify::run,
    },
    Pass {
        name: "constant-hoist",
        enabled: |lowering| {
            !lowering.apalache && !lowering.nested && lowering.tla_passes.constant_hoist
        },
        run: constant_hoist::run,
    },
];

impl Lowering<'_> {
    pub(super) fn finish_module(&mut self) -> ast::Result<()> {
        for pass in BEFORE_VALIDATION {
            if (pass.enabled)(self) {
                self.observed_pass(pass.name, pass.run);
            }
        }
        self.module.source_expressions = self
            .expressions
            .iter()
            .enumerate()
            .filter_map(|(index, value)| value.map(|id| (CoreExprId(index), id)))
            .collect();
        let incoming_roots = self
            .module
            .source_expressions
            .iter()
            .copied()
            .filter(|(source_id, _)| {
                let expression = self.source.expression(*source_id);
                expression.effect.base != source::Level::Action
            })
            .collect::<Vec<_>>();
        super::validate::incoming(&self.module, &incoming_roots)?;
        let span = crate::observe::span("let-share");
        self.share_values();
        drop(span);
        if !self.apalache && self.tla_passes.simplify && self.proofs_on() {
            self.observed_pass("simplify", simplify::run);
        }
        self.distinct_binders();
        Ok(())
    }

    pub(super) fn observed_pass(&mut self, name: &'static str, run: fn(&mut Lowering<'_>)) {
        let mut span = crate::observe::span(name);
        if let Some(span) = &mut span {
            span.count("arena_nodes_in", self.module.expressions.len() as u64);
            span.count("definitions_in", self.module.definitions.len() as u64);
            span.count("reachable_nodes_in", reachable_nodes(&self.module));
        }
        let entries = self.module.rewrites.as_ref().map(|log| log.entries.len());
        self.begin_pass(name);
        run(self);
        self.end_pass();
        if let Some(span) = &mut span {
            span.count("arena_nodes_out", self.module.expressions.len() as u64);
            span.count("definitions_out", self.module.definitions.len() as u64);
            span.count("reachable_nodes_out", reachable_nodes(&self.module));
            if let (Some(before), Some(log)) = (entries, &self.module.rewrites) {
                span.count("rewrites", (log.entries.len() - before) as u64);
            }
        }
    }
}

pub(crate) fn reachable_nodes(module: &tla::Module) -> u64 {
    let mut seen = vec![false; module.expressions.len()];
    let mut pending = module
        .definitions
        .iter()
        .map(|definition| definition.value)
        .collect::<Vec<_>>();
    let mut count = 0;
    while let Some(id) = pending.pop() {
        if std::mem::replace(&mut seen[id.0], true) {
            continue;
        }
        count += 1;
        let mut kind = module.expressions[id.0].kind.clone();
        super::sharing::children(&mut kind, |child| pending.push(*child));
    }
    count
}
