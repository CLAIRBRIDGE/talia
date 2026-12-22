use super::{bind::BinderPass, calls::ArgumentPosition, graph::*, source::ModuleId};
use crate::tla_input::{
    ast::Expr,
    raw::{RawLabel, RawSource, SourceSpan},
};
use std::collections::BTreeSet;

struct Frame {
    set: usize,
    binders: Vec<SymbolId>,
    names: Vec<String>,
}
pub(super) struct LabelState {
    labels: Vec<RawLabel>,
    used: BTreeSet<usize>,
    frames: Vec<Frame>,
    pub except: usize,
}
impl LabelState {
    pub fn new(labels: Vec<RawLabel>, definition: bool, seed: usize) -> Self {
        Self {
            labels,
            used: BTreeSet::new(),
            frames: if definition {
                vec![Frame {
                    set: seed,
                    binders: Vec::new(),
                    names: Vec::new(),
                }]
            } else {
                Vec::new()
            },
            except: 0,
        }
    }
    pub fn take(&mut self, raw: &RawSource, expr: &Expr) -> Option<RawLabel> {
        if self.used.len() == self.labels.len() {
            return None;
        }
        let span = super::expression_spans::syntax_span(raw, expr);
        let (i, label) = self.labels.iter().enumerate().find(|(i, l)| {
            !self.used.contains(i)
                && l.body.bytes.start <= span.bytes.start
                && span.bytes.end <= l.body.bytes.end
        })?;
        let label = label.clone();
        self.used.insert(i);
        Some(label)
    }
    pub fn push_binders(&mut self, ids: &[SymbolId]) {
        if let Some(frame) = self.frames.last_mut() {
            frame.binders.extend(ids);
        }
    }
    pub fn pop_binders(&mut self, count: usize) {
        if let Some(frame) = self.frames.last_mut() {
            frame.binders.truncate(frame.binders.len() - count);
        }
    }
}
impl BinderPass<'_> {
    pub(super) fn label_set(&mut self) -> usize {
        let id = self.next_label_set;
        self.next_label_set += 1;
        id
    }
    pub(super) fn label(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        expr: &Expr,
        state: &mut LabelState,
        label: RawLabel,
        expected: ArgumentPosition,
    ) -> ExprId {
        let name = &label.name.text;
        let span = SourceSpan {
            bytes: label.header.bytes.start..label.body.bytes.end,
            at: label.header.at.clone(),
        };
        let active = state
            .frames
            .last()
            .map_or_else(Vec::new, |f| f.binders.clone());
        if state.frames.is_empty() {
            self.error(
                ScopeRule::S13,
                "Label not in definition or proof step.".into(),
                &span,
            );
        }
        if state.except > 0 {
            self.error(
                ScopeRule::S13,
                "Labels inside EXCEPT clauses are not yet implemented.".into(),
                &span,
            );
        }
        let set = state
            .frames
            .last()
            .map(|f| f.set)
            .unwrap_or_else(|| self.label_set());
        let nested_set = self.label_set();
        state.frames.push(Frame {
            set: nested_set,
            binders: Vec::new(),
            names: Vec::new(),
        });
        let body = self.walk(owner, scope, expr, state, expected);
        state.frames.pop();
        let mut params = Vec::new();
        for p in &label.params {
            let id = match self.out.lookup(scope, &p.text) {
                Some(id)
                    if matches!(
                        self.out.symbol(id).kind,
                        SymbolKind::Formal | SymbolKind::Bound
                    ) =>
                {
                    id
                }
                _ => {
                    self.error(
                        ScopeRule::S13,
                        format!("Illegal parameter {} of label `{name}'.", p.text),
                        &p.span,
                    );
                    self.symbol(owner, scope, p, &p.span, SymbolKind::Formal, 0, false)
                }
            };
            if params.contains(&id) {
                self.error(
                    ScopeRule::S13,
                    format!("Repeated formal parameter {} \nin label `{name}'.", p.text),
                    &span,
                );
            }
            params.push(id);
        }
        let mut remaining: BTreeSet<_> = params.iter().copied().collect();
        for id in &active {
            if !remaining.remove(id) {
                self.error(
                    ScopeRule::S13,
                    format!(
                        "Label {name} must contain formal parameter `{}'.",
                        self.out.symbol(*id).name
                    ),
                    &span,
                );
            }
        }
        if !remaining.is_empty() {
            let mut message = format!("Label {name} declares extra parameter(s)  ");
            for id in remaining {
                message.push_str(&self.out.symbol(id).name);
                message.push_str("  ");
            }
            self.error(ScopeRule::S13, message, &span);
        }
        if let Some(frame) = state.frames.last_mut() {
            if frame.names.contains(name) {
                self.error(ScopeRule::S13, format!("Duplicate label `{name}'."), &span);
            } else {
                frame.names.push(name.clone());
            }
        }
        let coverage = self.out.expressions[body.0].coverage;
        let wrapper = self.node(owner, scope, span.clone(), "Label".into(), None, coverage);
        self.out.expressions[wrapper.0].children.push(body);
        self.out.labels.push(LabelRecord {
            name: name.clone(),
            params,
            active_binders: active,
            set,
            span,
            body,
        });
        wrapper
    }
}
