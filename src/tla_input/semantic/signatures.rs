use super::graph::{ExprId, GapId, SymbolId};
use crate::tla_input::raw::SourceSpan;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum Level {
    #[default]
    Constant = 0,
    State = 1,
    Action = 2,
    Temporal = 3,
}
impl std::fmt::Display for Level {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", *self as u8)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ParameterPosition {
    pub operator: SymbolId,
    pub argument: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ParameterLink {
    pub position: ParameterPosition,
    pub parameter: SymbolId,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LevelSummary {
    pub level: Level,
    pub contributing: BTreeSet<SymbolId>,
    pub upper_bounds: BTreeMap<SymbolId, Level>,
    pub minima: BTreeMap<ParameterPosition, Level>,
    pub links: BTreeSet<ParameterLink>,
    pub all_parameters: BTreeSet<SymbolId>,
    pub non_leibniz: BTreeSet<SymbolId>,
    pub weights: BTreeMap<SymbolId, bool>,
    pub maxima: BTreeMap<SymbolId, Level>,
    pub parameter_minima: BTreeMap<ParameterPosition, Level>,
    pub parameter_links: BTreeSet<ParameterLink>,
    pub leibniz: BTreeMap<SymbolId, bool>,
    pub non_leibniz_positions: BTreeSet<usize>,
}
impl LevelSummary {
    pub fn constant() -> Self {
        Self::default()
    }
    pub fn is_leibniz(&self) -> bool {
        self.non_leibniz_positions.is_empty() && self.leibniz.values().all(|v| *v)
    }
    pub(super) fn bound(&mut self, parameter: SymbolId, level: Level) {
        self.upper_bounds
            .entry(parameter)
            .and_modify(|v| *v = (*v).min(level))
            .or_insert(level);
    }
    pub(super) fn minimum(&mut self, position: ParameterPosition, level: Level) {
        self.minima
            .entry(position)
            .and_modify(|v| *v = (*v).max(level))
            .or_insert(level);
    }
    pub(super) fn constraints(&mut self, other: &Self) {
        for (p, l) in &other.upper_bounds {
            self.bound(*p, *l);
        }
        for (p, l) in &other.minima {
            self.minimum(*p, *l);
        }
        self.links.extend(&other.links);
    }
    pub(super) fn merge(&mut self, other: &Self) {
        self.level = self.level.max(other.level);
        self.contributing.extend(&other.contributing);
        self.all_parameters.extend(&other.all_parameters);
        self.non_leibniz.extend(&other.non_leibniz);
        self.constraints(other);
    }
    pub(super) fn hide(&mut self, bound: &[SymbolId]) {
        for p in bound {
            self.contributing.remove(p);
            self.all_parameters.remove(p);
            self.non_leibniz.remove(p);
            self.upper_bounds.remove(p);
        }
        self.links.retain(|l| !bound.contains(&l.parameter));
    }
    pub(super) fn definition(mut self, formals: &[SymbolId]) -> Self {
        self.non_leibniz_positions.clear();
        for (index, p) in formals.iter().enumerate() {
            self.weights.insert(*p, self.contributing.contains(p));
            self.maxima.insert(
                *p,
                self.upper_bounds.get(p).copied().unwrap_or(Level::Temporal),
            );
            self.leibniz.insert(*p, !self.non_leibniz.contains(p));
            if self.non_leibniz.contains(p) {
                self.non_leibniz_positions.insert(index);
            }
        }
        self.parameter_minima = self
            .minima
            .iter()
            .filter(|(p, _)| formals.contains(&p.operator))
            .map(|(p, l)| (*p, *l))
            .collect();
        self.parameter_links = self
            .links
            .iter()
            .filter(|l| formals.contains(&l.position.operator) && formals.contains(&l.parameter))
            .copied()
            .collect();
        self.minima.retain(|p, _| !formals.contains(&p.operator));
        self.links
            .retain(|l| !formals.contains(&l.position.operator) || !formals.contains(&l.parameter));
        for p in formals {
            self.contributing.remove(p);
            self.all_parameters.remove(p);
            self.non_leibniz.remove(p);
            self.upper_bounds.remove(p);
        }
        self
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
#[expect(
    clippy::large_enum_variant,
    reason = "Keep the common exact level summary inline and preserve the public payload type"
)]
pub enum SourceLevel {
    Exact(LevelSummary),
    RetainedGap(GapId),
}
impl SourceLevel {
    pub fn exact(&self) -> Option<&LevelSummary> {
        match self {
            Self::Exact(s) => Some(s),
            Self::RetainedGap(_) => None,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LevelSubject {
    Expression(ExprId),
    Definition(SymbolId),
}
#[derive(Clone, Debug)]
pub struct KnownLevelFacts {
    pub subject: LevelSubject,
    pub summary: LevelSummary,
    pub span: SourceSpan,
    pub derivation: &'static str,
}
