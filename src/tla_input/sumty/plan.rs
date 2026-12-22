use super::super::Place;
use super::super::Refusal;
use super::super::annot::Annotation;
use super::super::ast::Expr;
use super::super::load::Model;
use super::decl::Tables;
use super::expect::Conv;
use super::graph::{Need, NodeId};
use super::relgen::Gen;
use super::resolve::{Member, Resolver};
use super::ty::{Head, STy};
use std::cell::Cell;
use std::collections::{BTreeMap, HashMap};

pub struct Plan {
    pub tables: Tables,
    pub node_ty: HashMap<NodeId, STy>,
    pub convs: HashMap<NodeId, (Conv, STy)>,
    pub reads: HashMap<NodeId, (Conv, STy, &'static str)>,
    pub field_of: HashMap<NodeId, NodeId>,
    pub vars: Vec<STy>,
    pub defs: HashMap<String, (Vec<STy>, STy)>,
    pub lets: Vec<(String, Place, STy)>,
    pub binders: HashMap<usize, STy>,
    pub aliases: Vec<(Member, Member)>,
    pub copies: HashMap<(String, STy), Vec<(NodeId, Conv, STy)>>,
    pub dominated: std::collections::HashSet<NodeId>,
}

thread_local! {
    pub static PLANS: Cell<usize> = const { Cell::new(0) };
}

pub fn declares_sum(model: &Model) -> bool {
    model
        .declared
        .iter()
        .any(|item| matches!(item.annotation, Annotation::TypeDecl(_)))
}

pub struct Roots<'m> {
    pub init: Option<&'m Expr>,
    pub heads: Vec<&'m Expr>,
    pub names: Vec<(String, super::super::Place)>,
    pub tail: Vec<&'m Expr>,
}

pub fn plan<'m>(model: &'m Model, roots: &Roots<'m>) -> Result<Plan, Refusal> {
    PLANS.with(|count| count.set(count.get() + 1));
    super::run(model, super::Order::Normal, Some(roots)).map(|(_, plan)| plan)
}

pub(super) fn build(
    r: &mut Resolver,
    rel: &Gen,
    tables: &Tables,
    convs: &BTreeMap<NodeId, Conv>,
    reads: &BTreeMap<NodeId, Conv>,
    copies: &BTreeMap<(String, STy), BTreeMap<NodeId, (Conv, STy)>>,
    expected: &BTreeMap<NodeId, STy>,
) -> Plan {
    let mut node_ty = HashMap::new();
    let mut nodes: Vec<(&NodeId, &usize)> = rel.nodes.iter().map(|(n, (c, _))| (n, c)).collect();
    nodes.sort();
    for (node, class) in nodes {
        node_ty.insert(*node, r.ty(*class));
    }
    let mut plan_reads = HashMap::new();
    for read in &rel.g.reads {
        let Some(conv) = reads.get(&read.node) else {
            continue;
        };
        let found = r.ty(read.cls);
        let field = match (&read.need, read.result) {
            (Need::Field(name), Some(result)) => Some((name.clone(), r.ty(result))),
            _ => None,
        };
        let what = match &read.need {
            Need::Field(_) | Need::Head(Head::Record(_)) => "a record",
            Need::Head(Head::Int) => "an integer",
            Need::Head(Head::Set) => "a set",
            Need::Head(Head::Map) => "a function",
            Need::Head(Head::Seq) => "a sequence",
            Need::Head(_) => "a value of another kind",
        };
        plan_reads.insert(
            read.node,
            (conv.clone(), read_ty(tables, &found, conv, &field), what),
        );
    }
    let mut defs = HashMap::new();
    let mut names: Vec<&String> = rel.defs.keys().collect();
    names.sort();
    for name in names {
        let classes = &rel.defs[name];
        let params = classes.params.iter().map(|c| r.ty(*c)).collect();
        defs.insert(name.clone(), (params, r.ty(classes.result)));
    }
    let mut binders: Vec<(&usize, &usize)> = rel.binders.iter().collect();
    binders.sort();
    Plan {
        tables: tables.clone(),
        node_ty,
        convs: convs
            .iter()
            .filter_map(|(node, conv)| Some((*node, (conv.clone(), expected.get(node)?.clone()))))
            .collect(),
        reads: plan_reads,
        field_of: rel.field_of.clone(),
        vars: rel.vars.iter().map(|c| r.ty(*c)).collect(),
        defs,
        lets: rel
            .lets
            .iter()
            .map(|(name, at, c)| (name.clone(), at.clone(), r.ty(*c)))
            .collect(),
        binders: binders.into_iter().map(|(b, c)| (*b, r.ty(*c))).collect(),
        aliases: Vec::new(),
        dominated: rel.dominated.clone(),
        copies: copies
            .iter()
            .map(|(key, convs)| {
                (
                    key.clone(),
                    convs
                        .iter()
                        .map(|(n, (c, t))| (*n, c.clone(), t.clone()))
                        .collect(),
                )
            })
            .collect(),
    }
}

pub fn read_ty(tables: &Tables, found: &STy, conv: &Conv, field: &Option<(String, STy)>) -> STy {
    match (conv, found) {
        (Conv::Narrow { sum, ctor, inner }, _) => {
            read_ty(tables, &tables.sums[*sum].value_ty(*ctor), inner, field)
        }
        (Conv::Unwrap(inner), STy::Opt(payload, _)) => read_ty(tables, payload, inner, field),
        (Conv::Field { .. }, _) => match field {
            Some((name, ty)) => STy::Record(BTreeMap::from([(name.clone(), ty.clone())])),
            None => found.clone(),
        },
        _ => found.clone(),
    }
}
