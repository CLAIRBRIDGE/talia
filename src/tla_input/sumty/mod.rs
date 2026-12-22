mod accept;
mod convert;
mod decl;
mod decl_types;
mod defaults;
mod expect;
mod fix;
mod graph;
mod lazy;
mod limits;
mod merge;
mod plan;
mod relgen;
mod relgen_defs;
mod relgen_ops;
mod resolve;
mod ty;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_d;
#[cfg(test)]
mod tests_drift;
#[cfg(test)]
mod tests_probe;
#[cfg(test)]
mod tests_small;
#[cfg(test)]
mod tests_table;

pub use decl::{Mapping, Payload};
pub use expect::Conv;
pub use fix::Order;
pub use plan::{Plan, Roots, declares_sum, plan};
pub use resolve::Member;
pub use ty::STy;

use super::ast::{Expr, Kind};
use super::load::Model;
use super::scope;
use super::{Place, Refusal};
use expect::Pass;
use resolve::Resolver;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use ty::{Names, earlier};

#[derive(Debug, PartialEq, Eq)]
pub struct Solved {
    pub types: BTreeMap<String, String>,
    pub convs: BTreeMap<String, String>,
    pub reads: BTreeMap<String, String>,
    pub copies: BTreeMap<String, String>,
    pub enums: Vec<String>,
}

pub fn node_key(e: &Expr) -> String {
    let file = e.at.file.rsplit('/').next().unwrap_or_default();
    let label = match &e.kind {
        Kind::Name(name, _) => name.clone(),
        Kind::Field(_, field) => format!(".{field}"),
        Kind::Apply(..) => "apply".into(),
        Kind::SetEnum(_) => "{}".into(),
        Kind::Tuple(_) => "<<>>".into(),
        Kind::Record(_) => "record".into(),
        Kind::RecordSet(_) => "record set".into(),
        Kind::FnSet(..) => "function set".into(),
        Kind::FnCons(..) => "function".into(),
        Kind::Binary(op, ..) => op.clone(),
        Kind::If(..) => "IF".into(),
        Kind::Except(..) => "EXCEPT".into(),
        Kind::Choose(..) => "CHOOSE".into(),
        Kind::Str(text) => format!("\"{text}\""),
        Kind::Num(value) => value.to_string(),
        other => format!("{other:?}")
            .split(['(', ' ', '{'])
            .next()
            .unwrap_or("expr")
            .to_string(),
    };
    format!("{file}:{}:{} {label}", e.at.line, e.at.col)
}

#[cfg(test)]
pub fn solve(model: &Model, order: Order) -> Result<Solved, Refusal> {
    run(model, order, None).map(|(solved, _)| solved)
}

fn run<'m>(
    model: &'m Model,
    order: Order,
    given: Option<&Roots<'m>>,
) -> Result<(Solved, Plan), Refusal> {
    let tables = decl::tables(model)?;
    let mut rel = relgen::Gen::new(model, &tables);
    rel.mark_primed_params();
    let init = match given {
        Some(given) => given.init,
        None => rel.init_root()?,
    };
    if let Some(init) = init {
        rel.mark_init_writes(init);
    }
    let roots = match given {
        Some(given) => given.heads.clone(),
        None => rel.roots()?,
    };
    if order == Order::Reversed {
        for name in rel.reachable_defs(&roots).iter().rev() {
            if let Some(def) = model.defs.get(name) {
                let _ = rel.def(def);
            }
        }
    }
    for root in &roots {
        rel.expr(root)?;
    }
    if let Some(given) = given {
        for (name, at) in &given.names {
            if let Ok(scope::Global::Def(def)) = model.global(name, at) {
                rel.def(def)?;
            }
        }
        for root in &given.tail {
            rel.expr(root)?;
        }
    }
    rel.spread_lazy();
    let mut rng = fix::Rng::new(order);
    rel.g.solve(&tables, &mut rng);
    let mut r = Resolver::new(&rel.g, &tables);
    r.max_depth = tables.deepest() + 2 * rel.deepest + 2;
    let mut refusals: Vec<(Place, String)> = rel.g.refusals.values().cloned().collect();
    for slot in rel.g.occurs.clone() {
        refusals.push((
            rel.g.occurs_place(slot),
            "a value that contains itself (typing class T2)".into(),
        ));
    }
    let mut types: BTreeMap<String, STy> = BTreeMap::new();
    for (index, (name, _)) in model.variables.iter().enumerate() {
        let ty = r.ty(rel.vars[index]);
        if tables.vars[index].is_none()
            && let Some(place) = joined_place(&r, &rel.g, rel.vars[index])
        {
            refusals.push((
                    place,
                    format!(
                        "the variable {name} has no annotation and holds values of two kinds; the import types such a value only by an annotation: write `{name}: {}` in the .types file of its module",
                        ty::show(&ty, &tables as &dyn Names)
                    ),
                ));
        }
        types.insert(format!("var {name}"), ty);
    }
    let mut defs: Vec<(String, relgen::DefCls)> = rel
        .defs
        .iter()
        .map(|(n, d)| (n.clone(), d.clone()))
        .collect();
    defs.sort_by(|a, b| a.0.cmp(&b.0));
    for (name, classes) in defs {
        let ty = r.ty(classes.result);
        types.insert(format!("def {name}"), ty);
    }
    for (name, at, class) in &rel.lets {
        let ty = r.ty(*class);
        types.insert(format!("let {name} {}:{}", at.line, at.col), ty);
    }
    let mut pass = Pass {
        r: &mut r,
        rel: &rel,
        convs: BTreeMap::new(),
        reads: BTreeMap::new(),
        copies: BTreeMap::new(),
        refusals: Vec::new(),
        expected: BTreeMap::new(),
    };
    pass.run();
    let (convs, reads, copies, expected) = (pass.convs, pass.reads, pass.copies, pass.expected);
    refusals.extend(pass.refusals);
    let plan = plan::build(&mut r, &rel, &tables, &convs, &reads, &copies, &expected);
    refusals.extend(r.refusals.iter().cloned());
    if let Some((place, text)) = refusals.into_iter().reduce(|a, b| {
        if earlier(&b.0, &a.0) || (b.0 == a.0 && b.1 < a.1) {
            b
        } else {
            a
        }
    }) {
        return Err(Refusal::unsupported(place, &text));
    }
    let shown = Shown::new(&tables, &r.aliases);
    let key = |node: &usize| {
        rel.nodes
            .get(node)
            .map(|(_, e)| node_key(e))
            .unwrap_or_default()
    };
    let shown = &shown;
    let plan = Plan {
        aliases: r.aliases.iter().copied().collect(),
        ..plan
    };
    let solved = Solved {
        types: types
            .into_iter()
            .map(|(k, t)| (k, ty::show(&t, shown)))
            .collect(),
        convs: convs
            .iter()
            .map(|(n, c)| (key(n), show_conv(c, shown)))
            .collect(),
        reads: reads
            .iter()
            .map(|(n, c)| (key(n), show_conv(c, shown)))
            .collect(),
        copies: copies
            .iter()
            .flat_map(|((def, ty), convs)| {
                let head = format!("copy {def} as {}", ty::show(ty, shown));
                convs
                    .iter()
                    .map(move |(n, (c, _))| (format!("{head} @ {}", key(n)), show_conv(c, shown)))
                    .collect::<Vec<_>>()
            })
            .collect(),
        enums: shown.groups(),
    };
    Ok((solved, plan))
}

fn joined_place(r: &Resolver, g: &graph::Graph, var: graph::Cls) -> Option<Place> {
    let mut stack = vec![g.find(var)];
    let mut seen = HashSet::new();
    let mut found: Option<Place> = None;
    while let Some(c) = stack.pop() {
        if !seen.insert(c) || g.frozen_ty(c).is_some() {
            continue;
        }
        if let Some(place) = r.joined.get(&c) {
            found = Some(match found {
                Some(known) if !earlier(place, &known) => known,
                _ => place.clone(),
            });
        }
        stack.extend(
            g.kinds(c)
                .values()
                .flat_map(|e| e.comps.iter().map(|comp| g.find(*comp))),
        );
    }
    found
}

struct Shown<'t> {
    tables: &'t decl::Tables,
    root: BTreeMap<Member, Member>,
}

impl<'t> Shown<'t> {
    fn new(tables: &'t decl::Tables, aliases: &BTreeSet<(Member, Member)>) -> Self {
        let mut root: BTreeMap<Member, Member> = BTreeMap::new();
        let find = |root: &BTreeMap<Member, Member>, mut m: Member| {
            while let Some(next) = root.get(&m) {
                m = *next;
            }
            m
        };
        for (a, b) in aliases {
            let (ra, rb) = (find(&root, *a), find(&root, *b));
            if ra != rb {
                let (low, high) = if ra < rb { (ra, rb) } else { (rb, ra) };
                root.insert(high, low);
            }
        }
        let flat = root.keys().map(|m| (*m, find(&root, *m))).collect();
        Self { tables, root: flat }
    }

    fn root_name(&self, m: Member) -> String {
        match self.root.get(&m).copied().unwrap_or(m) {
            Member::Enum(e) => self.tables.enums[e].0.clone(),
            Member::Lone(l) => self.tables.lones[l].0.clone(),
        }
    }

    fn groups(&self) -> Vec<String> {
        let mut groups: BTreeMap<Member, Vec<String>> = BTreeMap::new();
        for (member, root) in &self.root {
            groups
                .entry(*root)
                .or_default()
                .push(self.members(*member).join(", "));
        }
        groups
            .into_iter()
            .map(|(root, rest)| {
                let mut all = self.members(root);
                all.extend(rest);
                format!("{} = {{{}}}", self.root_name(root), all.join(", "))
            })
            .collect()
    }

    fn members(&self, m: Member) -> Vec<String> {
        match m {
            Member::Enum(e) => self.tables.enums[e].1.clone(),
            Member::Lone(l) => vec![self.tables.lones[l].1.clone()],
        }
    }
}

impl Names for decl::Tables {
    fn sum_name(&self, sum: usize) -> String {
        self.sums[sum].name.clone()
    }
    fn enum_name(&self, index: usize) -> String {
        self.enums[index].0.clone()
    }
    fn lone_name(&self, index: usize) -> String {
        self.lones[index].0.clone()
    }
    fn atom_name(&self, index: usize) -> String {
        self.atoms[index].name.clone()
    }
}

impl Names for Shown<'_> {
    fn sum_name(&self, sum: usize) -> String {
        self.tables.sum_name(sum)
    }
    fn enum_name(&self, index: usize) -> String {
        self.root_name(Member::Enum(index))
    }
    fn lone_name(&self, index: usize) -> String {
        self.root_name(Member::Lone(index))
    }
    fn atom_name(&self, index: usize) -> String {
        self.tables.atom_name(index)
    }
}

fn show_conv(conv: &Conv, names: &Shown) -> String {
    let t = names.tables;
    let inner = |c: &Conv| show_conv(c, names);
    let ctor =
        |sum: usize, ctor: usize| format!("{}.{}", t.sums[sum].name, t.sums[sum].ctors[ctor].name);
    match conv {
        Conv::Same => ".".into(),
        Conv::InPlace => "in place".into(),
        Conv::Ctor {
            sum,
            ctor: c,
            inner: i,
        } => match t.sums[*sum].ctors[*c].payload {
            decl::Payload::Nil(_) => ctor(*sum, *c),
            _ => format!("{}({})", ctor(*sum, *c), inner(i)),
        },
        Conv::Some(i) => format!("Some({})", inner(i)),
        Conv::NoneValue => "None".into(),
        Conv::Record(fields) => format!(
            "[{}]",
            fields
                .iter()
                .map(|(f, c)| format!("{f}: {}", inner(c)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Conv::Tuple(items) => format!(
            "({})",
            items.iter().map(inner).collect::<Vec<_>>().join(", ")
        ),
        Conv::Image(i) => format!("image({})", inner(i)),
        Conv::Values(i) => format!("values({})", inner(i)),
        Conv::List(i) => format!("list({})", inner(i)),
        Conv::Copy { def, ty } => format!("copy {def} as {}", ty::show(ty, names)),
        Conv::Narrow {
            sum,
            ctor: c,
            inner: i,
        } => format!("chk {}({})", ctor(*sum, *c), inner(i)),
        Conv::Unwrap(i) => format!("unwrap({})", inner(i)),
        Conv::Field {
            sum,
            field,
            missing,
        } => {
            format!(
                "field {field} of {}{}",
                t.sums[*sum].name,
                if *missing { ", missing" } else { "" }
            )
        }
        Conv::Skip(i) => format!("skip {}", inner(i)),
    }
}
