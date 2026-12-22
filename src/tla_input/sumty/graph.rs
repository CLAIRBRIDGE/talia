use super::super::Place;
use super::decl::Tables;
use super::ty::{Head, STy, earlier};
use std::collections::{BTreeMap, HashMap, HashSet};

pub type Cls = usize;
pub type NodeId = usize;

#[derive(Clone, Debug)]
pub struct Entry {
    pub comps: Vec<Cls>,
    pub place: Place,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    Value,
    Elements,
}

#[derive(Clone, Debug)]
pub struct Flow {
    pub from: Cls,
    pub to: Cls,
    pub at: Place,
}

#[derive(Clone, Debug)]
pub enum React {
    Elements {
        set: Cls,
        into: Cls,
        at: Place,
    },
    Apply {
        f: Cls,
        args: Vec<(Cls, NodeId)>,
        result: Cls,
        at: Place,
    },
    Read {
        cls: Cls,
        head: Head,
        comps: Vec<Cls>,
        at: Place,
    },
    Field {
        rec: Cls,
        field: String,
        result: Cls,
        at: Place,
        node: NodeId,
    },
    Sub {
        parent: Cls,
        step: Step,
        child: Cls,
        at: Place,
    },
}

#[derive(Clone, Debug)]
pub enum Step {
    Index(Vec<(Cls, NodeId)>),
    Field(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompareKind {
    Eq,
    In,
}

#[derive(Clone, Debug)]
pub struct Compare {
    pub a: (Cls, NodeId),
    pub b: (Cls, NodeId),
    pub kind: CompareKind,
    pub at: Place,
}

#[derive(Clone, Debug)]
pub struct Key {
    pub node: NodeId,
    pub key: Cls,
    pub except: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Need {
    Head(Head),
    Field(String),
}

#[derive(Clone, Debug)]
pub struct Read {
    pub node: NodeId,
    pub cls: Cls,
    pub need: Need,
    pub at: Place,
    pub result: Option<Cls>,
}

#[derive(Default)]
pub struct Graph {
    pub(super) parent: Vec<Cls>,
    pub heads: Vec<BTreeMap<Head, Entry>>,
    pub frozen: Vec<Option<STy>>,
    pub flows: Vec<Flow>,
    pub flow_index: HashMap<(Cls, Cls), usize>,
    pub expects: Vec<(NodeId, Cls, Expect)>,
    pub eqs: Vec<(Cls, Cls, Place)>,
    pub reacts: Vec<React>,
    pub compares: Vec<Compare>,
    pub keys: Vec<Key>,
    pub key_set: HashSet<(NodeId, Cls, bool)>,
    pub reads: Vec<Read>,
    pub read_set: HashSet<(NodeId, Need)>,
    pub tuples: Vec<(Cls, Vec<Cls>, Place)>,
    pub occurs: Vec<Cls>,
    pub refusals: BTreeMap<String, (Place, String)>,
    pub payloads: Vec<Vec<Cls>>,
    pub by_kind: Vec<bool>,
}

impl Graph {
    pub fn new(tables: &Tables) -> Self {
        let mut graph = Graph::default();
        for (sum, decl) in tables.sums.iter().enumerate() {
            let classes = (0..decl.ctors.len())
                .map(|ctor| graph.freeze(&decl.value_ty(ctor), &decl.at))
                .collect();
            graph.payloads.push(classes);
            graph
                .by_kind
                .push(decl.mapping == super::decl::Mapping::Kind);
            debug_assert_eq!(graph.payloads.len(), sum + 1);
        }
        graph
    }

    pub fn fresh(&mut self) -> Cls {
        self.parent.push(self.parent.len());
        self.heads.push(BTreeMap::new());
        self.frozen.push(None);
        self.parent.len() - 1
    }

    pub fn find(&self, mut c: Cls) -> Cls {
        while self.parent[c] != c {
            c = self.parent[c];
        }
        c
    }

    pub(super) fn compress(&mut self, c: Cls) -> Cls {
        let root = self.find(c);
        let mut at = c;
        while self.parent[at] != root {
            let next = self.parent[at];
            self.parent[at] = root;
            at = next;
        }
        root
    }

    pub fn refuse(&mut self, key: String, at: &Place, text: String) {
        match self.refusals.get_mut(&key) {
            Some((known, _)) if !earlier(at, known) => {}
            Some(entry) => entry.0 = at.clone(),
            None => {
                self.refusals.insert(key, (at.clone(), text));
            }
        }
    }

    pub fn freeze(&mut self, ty: &STy, at: &Place) -> Cls {
        let c = self.fresh();
        self.frozen[c] = Some(ty.clone());
        if let Some(head) = ty.head() {
            let comps = ty
                .comps()
                .iter()
                .map(|comp| self.freeze(comp, at))
                .collect();
            self.heads[c].insert(
                head,
                Entry {
                    comps,
                    place: at.clone(),
                },
            );
        }
        c
    }

    pub fn seed(&mut self, ty: &STy, at: &Place) -> Cls {
        let c = self.fresh();
        if let Some(head) = ty.head() {
            let comps = ty.comps().iter().map(|comp| self.seed(comp, at)).collect();
            self.heads[c].insert(
                head,
                Entry {
                    comps,
                    place: at.clone(),
                },
            );
        }
        c
    }

    pub fn with_head(&mut self, head: Head, comps: Vec<Cls>, at: &Place) -> Cls {
        let c = self.fresh();
        self.heads[c].insert(
            head,
            Entry {
                comps,
                place: at.clone(),
            },
        );
        c
    }

    pub fn ensure(&mut self, c: Cls, head: Head, at: &Place) -> Vec<Cls> {
        let root = self.find(c);
        if let Some(entry) = self.heads[root].get(&head) {
            return entry.comps.clone();
        }
        if let Some(ty) = self.frozen[root].clone() {
            if let STy::Opt(..) = ty {
                let payload = self.heads[root].values().next().map(|entry| entry.comps[0]);
                if let Some(payload) = payload {
                    return self.ensure(payload, head, at);
                }
            }
            if let STy::Sum(sum) = ty {
                if let Some(comps) = self.payload_of(sum, &head) {
                    return comps;
                }
            } else {
                self.refuse(
                    format!("frozen-read {root} {head:?}"),
                    at,
                    format!("a value of the annotated type is read as {head:?}"),
                );
            }
            return (0..head.arity()).map(|_| self.fresh()).collect();
        }
        let comps: Vec<Cls> = (0..head.arity()).map(|_| self.fresh()).collect();
        self.heads[root].insert(
            head,
            Entry {
                comps: comps.clone(),
                place: at.clone(),
            },
        );
        comps
    }

    pub fn payload_of(&self, sum: usize, head: &Head) -> Option<Vec<Cls>> {
        if !self.by_kind.get(sum).copied().unwrap_or(false) {
            return None;
        }
        let mut found = self.payloads[sum]
            .iter()
            .filter_map(|class| self.heads[self.find(*class)].get(head));
        match (found.next(), found.next()) {
            (Some(entry), None) => Some(entry.comps.clone()),
            _ => None,
        }
    }

    pub fn flow(&mut self, from: Cls, to: Cls, at: &Place, node: Option<NodeId>) {
        self.flows.push(Flow {
            from,
            to,
            at: at.clone(),
        });
        if let Some(node) = node {
            self.expects.push((node, to, Expect::Value));
        }
    }

    pub fn add_flow(&mut self, from: Cls, to: Cls, at: &Place) -> bool {
        let pair = (self.find(from), self.find(to));
        if pair.0 == pair.1 {
            return false;
        }
        match self.flow_index.get(&pair) {
            Some(&index) => {
                if earlier(at, &self.flows[index].at) {
                    self.flows[index].at = at.clone();
                    return true;
                }
                false
            }
            None => {
                self.flow_index.insert(pair, self.flows.len());
                self.flows.push(Flow {
                    from,
                    to,
                    at: at.clone(),
                });
                true
            }
        }
    }

    pub fn add_read(
        &mut self,
        node: NodeId,
        cls: Cls,
        need: Need,
        at: &Place,
        result: Option<Cls>,
    ) {
        if self.read_set.insert((node, need.clone())) {
            self.reads.push(Read {
                node,
                cls,
                need,
                at: at.clone(),
                result,
            });
        }
    }

    pub fn eq(&mut self, a: Cls, b: Cls, at: &Place) {
        self.eqs.push((a, b, at.clone()));
    }

    pub fn frozen_ty(&self, c: Cls) -> Option<STy> {
        self.frozen[self.find(c)].clone()
    }

    pub fn kinds(&self, c: Cls) -> &BTreeMap<Head, Entry> {
        &self.heads[self.find(c)]
    }

    pub fn add_key(&mut self, node: NodeId, key: Cls, except: bool) {
        let key_root = self.find(key);
        if self.key_set.insert((node, key_root, except)) {
            self.keys.push(Key { node, key, except });
        }
    }
}
