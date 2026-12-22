use super::*;
use crate::backend::rewrites::{Before, Entry, Log, Snapshot, short_text};

impl Lowering<'_> {
    pub(super) fn new_log() -> Option<Box<Log>> {
        crate::observe::rewrites_on().then(Box::default)
    }

    pub(super) fn begin_pass(&mut self, pass: &'static str) {
        if self.module.rewrites.is_none() {
            return;
        }
        let snapshot = Snapshot::of(&self.module);
        if let Some(log) = &mut self.module.rewrites {
            log.begin(pass, snapshot);
        }
    }

    pub(super) fn end_pass(&mut self) {
        if let Some(mut log) = self.module.rewrites.take() {
            log.end(&self.module, None);
            self.module.rewrites = Some(log);
        }
    }

    pub(super) fn end_pass_at(&mut self, before: TlaId, after: TlaId) {
        if let Some(mut log) = self.module.rewrites.take() {
            log.end(&self.module, Some((before.0, after.0)));
            self.module.rewrites = Some(log);
        }
    }

    pub(super) fn last_entry(&self) -> Option<usize> {
        let log = self.module.rewrites.as_ref()?;
        log.entries.len().checked_sub(1)
    }

    pub(super) fn note_rewrite(
        &mut self,
        rule: &'static str,
        before: Before,
        after: TlaId,
        parts: impl FnOnce() -> Vec<(TlaId, TlaId)>,
    ) {
        let Some(entry) = self.rewrite_entry(rule, before, after, parts) else {
            return;
        };
        if let Some(log) = &mut self.module.rewrites {
            log.note(entry);
        }
    }

    pub(super) fn complete_entry(
        &mut self,
        index: Option<usize>,
        before: Before,
        after: TlaId,
        parts: impl FnOnce() -> Vec<(TlaId, TlaId)>,
    ) {
        let Some(index) = index else {
            return;
        };
        let rule = match &self.module.rewrites {
            Some(log) => log.entries[index].rule,
            None => return,
        };
        let Some(entry) = self.rewrite_entry(rule, before, after, parts) else {
            return;
        };
        if let Some(log) = &mut self.module.rewrites {
            let slot = &mut log.entries[index];
            slot.before = entry.before;
            slot.after = entry.after;
            slot.parts = entry.parts;
            slot.before_text = entry.before_text;
            slot.after_text = entry.after_text;
        }
    }

    fn rewrite_entry(
        &self,
        rule: &'static str,
        before: Before,
        after: TlaId,
        parts: impl FnOnce() -> Vec<(TlaId, TlaId)>,
    ) -> Option<Entry> {
        let log = self.module.rewrites.as_ref()?;
        Some(Entry {
            pass: log.pass(),
            run: 0,
            rule,
            ledger: None,
            origin: self.module.expressions[after.0].origin.clone(),
            source: None,
            before: Some(before),
            after: Some(after.0),
            parts: parts().into_iter().map(|(p, q)| (p.0, q.0)).collect(),
            before_text: Some(log.before_text(&self.module, before)),
            after_text: Some(short_text(&self.module, after)),
        })
    }

    pub(super) fn note_lowering(
        &mut self,
        rule: &'static str,
        source: Option<CoreExprId>,
        after: TlaId,
    ) {
        let Some(log) = &self.module.rewrites else {
            return;
        };
        let origin = match source {
            Some(source) => self.source.expression(source).origin.clone(),
            None => self.origin.clone(),
        };
        let entry = Entry {
            pass: log.pass(),
            run: 0,
            rule,
            ledger: None,
            origin,
            source: source.map(|source| source.0),
            before: None,
            after: Some(after.0),
            parts: vec![],
            before_text: None,
            after_text: Some(short_text(&self.module, after)),
        };
        if let Some(log) = &mut self.module.rewrites {
            log.note(entry);
        }
    }

    pub(super) fn input_choose(&self, id: TlaId) -> Option<(TlaId, TlaId)> {
        match self.module.rewrites.as_ref()?.input_kind(id.0)? {
            tla::Kind::Choose {
                domain, predicate, ..
            } => Some((*domain, *predicate)),
            _ => None,
        }
    }

    pub(super) fn note_ledger(
        &mut self,
        rule: &'static str,
        class: tla::FactClass,
        origin: &ast::Span,
    ) {
        if let Some(log) = &mut self.module.rewrites {
            log.ledger(rule, class, origin);
        }
    }
}
