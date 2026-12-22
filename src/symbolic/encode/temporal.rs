mod context;
mod fairness;
mod formula_build;
mod jobs;
mod lasso;
mod refinement_fairness;
use super::*;
pub(crate) use jobs::{check_refinement_fairness_job, check_temporal_job};

const TRUE: usize = 0;
const FALSE: usize = 1;

const WITNESS_DEPTH: usize = 1 << 40;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct TemporalRef {
    id: ExprId,
    bindings: Vec<(SymbolId, Term)>,
    substitutions: Vec<(SymbolId, Box<TemporalRef>)>,
}

impl TemporalRef {
    fn plain(id: ExprId) -> Self {
        Self {
            id,
            bindings: vec![],
            substitutions: vec![],
        }
    }

    fn child(&self, id: ExprId) -> Self {
        Self {
            id,
            bindings: self.bindings.clone(),
            substitutions: self.substitutions.clone(),
        }
    }

    fn substitution(&self, symbol: SymbolId) -> Option<&TemporalRef> {
        self.substitutions
            .iter()
            .find(|(candidate, _)| *candidate == symbol)
            .map(|(_, value)| value.as_ref())
    }

    fn key(&self) -> String {
        let mut key = self.id.0.to_string();
        for (symbol, value) in &self.bindings {
            key.push_str(&format!("|{}={}", symbol.0, value.text));
        }
        for (symbol, value) in &self.substitutions {
            key.push_str(&format!("|{}<{}>", symbol.0, value.key()));
        }
        key
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Node {
    True,
    False,
    Atom(usize, bool),
    Fixed(String),
    And(usize, usize),
    Or(usize, usize),
    Always(usize),
    Eventually(usize),
}

struct Formula {
    nodes: Vec<Node>,
    ids: HashMap<Node, usize>,
    atoms: Vec<TemporalRef>,
    steps: Vec<Option<bool>>,
    atom_ids: HashMap<String, usize>,
    root: usize,
    built: BTreeMap<(TemporalRef, bool), usize>,
}

impl Formula {
    fn new() -> Self {
        let mut formula = Self {
            nodes: vec![],
            ids: HashMap::new(),
            atoms: vec![],
            steps: vec![],
            atom_ids: HashMap::new(),
            root: TRUE,
            built: BTreeMap::new(),
        };
        formula.intern(Node::True);
        formula.intern(Node::False);
        formula
    }

    fn intern(&mut self, node: Node) -> usize {
        if let Some(id) = self.ids.get(&node) {
            return *id;
        }
        let id = self.nodes.len();
        self.nodes.push(node.clone());
        self.ids.insert(node, id);
        id
    }

    fn atom(&mut self, reference: TemporalRef, positive: bool) -> usize {
        self.atom_of(reference, None, positive)
    }

    fn atom_of(&mut self, reference: TemporalRef, step: Option<bool>, positive: bool) -> usize {
        let key = match step {
            None => reference.key(),
            Some(inner) => format!("step:{inner}:{}", reference.key()),
        };
        let atom = match self.atom_ids.get(&key) {
            Some(atom) => *atom,
            None => {
                let atom = self.atoms.len();
                self.atoms.push(reference);
                self.steps.push(step);
                self.atom_ids.insert(key, atom);
                atom
            }
        };
        self.intern(Node::Atom(atom, positive))
    }

    fn and(&mut self, left: usize, right: usize) -> usize {
        if left == FALSE || right == FALSE {
            FALSE
        } else if left == TRUE {
            right
        } else if right == TRUE || left == right {
            left
        } else {
            self.intern(Node::And(left, right))
        }
    }

    fn or(&mut self, left: usize, right: usize) -> usize {
        if left == TRUE || right == TRUE {
            TRUE
        } else if left == FALSE {
            right
        } else if right == FALSE || left == right {
            left
        } else {
            self.intern(Node::Or(left, right))
        }
    }

    fn compound_nodes(&self) -> Vec<usize> {
        let mut seen = vec![false; self.nodes.len()];
        let mut stack = vec![self.root];
        while let Some(node) = stack.pop() {
            if std::mem::replace(&mut seen[node], true) {
                continue;
            }
            match self.nodes[node] {
                Node::And(left, right) | Node::Or(left, right) => {
                    stack.push(left);
                    stack.push(right);
                }
                Node::Always(value) | Node::Eventually(value) => stack.push(value),
                _ => {}
            }
        }
        (0..self.nodes.len())
            .filter(|node| {
                seen[*node]
                    && matches!(
                        self.nodes[*node],
                        Node::And(..) | Node::Or(..) | Node::Always(_) | Node::Eventually(_)
                    )
            })
            .collect()
    }
}

struct FairInstance {
    strong: bool,
    target: SymbolId,
    arguments: Vec<Term>,
    frame: Vec<SymbolId>,
    condition: String,
}

struct RefinementFairInstance {
    strong: bool,
    action: ExprId,
    action_parameters: Vec<SymbolId>,
    guard: ExprId,
    guard_parameters: Vec<SymbolId>,
    arguments: Vec<Term>,
    condition: String,
}

pub(crate) struct TemporalResult {
    pub result: CheckResult,
    pub states: Option<Vec<BTreeMap<String, trace::Value>>>,
    pub tautology: bool,
    pub stopped_not_checked: bool,
}

fn atom_name(atom: usize, depth: usize) -> String {
    format!("temporal_atom_{atom}@{depth}")
}

fn enabled_name(instance: usize, depth: usize) -> String {
    format!("fair_enabled_{instance}@{depth}")
}

fn taken_name(instance: usize, depth: usize) -> String {
    format!("fair_taken_{instance}@{depth}")
}

fn refinement_enabled_name(instance: usize, depth: usize) -> String {
    format!("refinement_fair_enabled_{instance}@{depth}")
}

fn refinement_taken_name(instance: usize, depth: usize) -> String {
    format!("refinement_fair_taken_{instance}@{depth}")
}

fn live_name(depth: usize) -> String {
    format!("live@{depth}")
}

const LOOP: &str = "loop_start";

fn in_loop(position: usize) -> String {
    format!("(<= {LOOP} {position})")
}

#[cfg(test)]
mod cost_tests;
