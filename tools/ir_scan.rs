use serde_json::json;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use talia::backend::{
    self,
    core::SymbolId,
    tla::{Binary, Builtin, Id, Kind, Literal, Module, Unary},
};
use talia::{check, modules};

const STEP: u8 = 1;
const INIT: u8 = 2;
const INVARIANT: u8 = 4;
const PROPERTY: u8 = 8;
const CONSTRAINT: u8 = 16;
const VIEW: u8 = 32;
const PRIME: u8 = 64;
const ENABLED: u8 = 128;
const NAMES: [(u8, &str); 8] = [
    (STEP, "step"),
    (INIT, "init"),
    (INVARIANT, "invariant"),
    (PROPERTY, "property"),
    (CONSTRAINT, "constraint"),
    (VIEW, "view"),
    (PRIME, "prime"),
    (ENABLED, "enabled"),
];

struct Edge {
    id: Id,
    binds: Vec<SymbolId>,
    frame: bool,
    arm: Option<u32>,
}

fn plain(id: Id) -> Edge {
    Edge {
        id,
        binds: vec![],
        frame: false,
        arm: None,
    }
}

fn under(id: Id, binds: Vec<SymbolId>) -> Edge {
    Edge {
        id,
        binds,
        frame: true,
        arm: None,
    }
}

fn edges(kind: &Kind) -> Vec<Edge> {
    use Kind::*;
    let mut out = vec![];
    match kind {
        Literal(_) | Name(_) | Builtin(_) | Prime(_) => {}
        After(v) | Unary(_, v) | Enabled(v) | Field(v, _) => out.push(plain(*v)),
        Binary(_, a, b) | Index(a, b) => out.extend([plain(*a), plain(*b)]),
        And(v) | Or(v) | Tuple(v) | Set(v) => out.extend(v.iter().copied().map(plain)),
        Record(f) | RecordSet(f) => out.extend(f.iter().map(|(_, v)| plain(*v))),
        FunctionLiteral(e) => {
            for (k, v) in e {
                out.extend([plain(*k), plain(*v)]);
            }
        }
        FunctionSet { domain, range } => out.extend([plain(*domain), plain(*range)]),
        Lambda { parameters, body } => out.push(under(*body, parameters.clone())),
        Except { source, fields } => {
            out.push(plain(*source));
            out.extend(fields.iter().map(|(_, v)| plain(*v)));
        }
        FunctionExcept { source, entries } => {
            out.push(plain(*source));
            for (keys, value) in entries {
                out.extend(keys.iter().copied().map(plain));
                out.push(plain(*value));
            }
        }
        Call(f, args) => {
            out.push(plain(*f));
            out.extend(args.iter().copied().map(plain));
        }
        If { condition, yes, no } => {
            out.push(plain(*condition));
            out.push(Edge {
                arm: Some(0),
                ..plain(*yes)
            });
            out.push(Edge {
                arm: Some(1),
                ..plain(*no)
            });
        }
        Map { binders, value } | SetMapCartesian { binders, value } => {
            out.extend(binders.iter().map(|(_, d)| plain(*d)));
            out.push(under(*value, binders.iter().map(|(s, _)| *s).collect()));
        }
        SetMap {
            binders,
            value,
            predicate,
        } => {
            out.extend(binders.iter().map(|(_, d)| plain(*d)));
            let names: Vec<_> = binders.iter().map(|(s, _)| *s).collect();
            out.push(under(*value, names.clone()));
            if let Some(p) = predicate {
                out.push(under(*p, names));
            }
        }
        SetFilter {
            binder,
            domain,
            predicate,
        }
        | Choose {
            binder,
            domain,
            predicate,
        } => {
            out.push(plain(*domain));
            out.push(under(*predicate, vec![*binder]));
        }
        Quant {
            binder,
            domain,
            value,
            ..
        } => {
            out.push(plain(*domain));
            out.push(under(*value, vec![*binder]));
        }
        Case(arms) => {
            for (index, (guard, value)) in arms.iter().enumerate() {
                if let Some(g) = guard {
                    out.push(plain(*g));
                }
                out.push(Edge {
                    arm: Some(index as u32),
                    ..plain(*value)
                });
            }
        }
        Let { bindings, value } => {
            let mut names = vec![];
            for (name, bound) in bindings {
                out.push(Edge {
                    binds: names.clone(),
                    ..plain(*bound)
                });
                names.push(*name);
            }
            out.push(Edge {
                binds: names,
                ..plain(*value)
            });
        }
        LetOperator {
            name,
            parameters,
            body,
            value,
        } => {
            let mut names = vec![*name];
            names.extend(parameters.iter().copied());
            out.push(Edge {
                frame: !parameters.is_empty(),
                ..under(*body, names)
            });
            out.push(Edge {
                binds: vec![*name],
                ..plain(*value)
            });
        }
        LetFunction {
            name,
            binder,
            domain,
            body,
            value,
        } => {
            out.push(Edge {
                binds: vec![*name],
                ..plain(*domain)
            });
            out.push(under(*body, vec![*name, *binder]));
            out.push(Edge {
                binds: vec![*name],
                ..plain(*value)
            });
        }
        Stutter { action, frame }
        | TemporalStep { action, frame, .. }
        | Fairness { action, frame, .. } => out.extend([plain(*action), plain(*frame)]),
    }
    out
}

fn tag(kind: &Kind) -> String {
    use Kind::*;
    match kind {
        Literal(v) => format!("{v:?}"),
        Builtin(v) => format!("{v:?}"),
        Unary(u, _) => format!("U{u:?}"),
        Binary(b, ..) => format!("B{b:?}"),
        Field(_, f) => format!("F.{f}"),
        Record(f) | RecordSet(f) => {
            let names: Vec<_> = f.iter().map(|(n, _)| n.as_str()).collect();
            format!(
                "{}{names:?}",
                if matches!(kind, Record(_)) { "R" } else { "RS" }
            )
        }
        Except { fields, .. } => {
            let names: Vec<_> = fields.iter().map(|(n, _)| n.as_str()).collect();
            format!("X{names:?}")
        }
        FunctionExcept { entries, .. } => {
            let shape: Vec<_> = entries.iter().map(|(k, _)| k.len()).collect();
            format!("FX{shape:?}")
        }
        Quant { universal, .. } => format!("Q{universal}"),
        Case(arms) => {
            let shape: Vec<_> = arms.iter().map(|(g, _)| g.is_some()).collect();
            format!("C{shape:?}")
        }
        TemporalStep { persistent, .. } => format!("TS{persistent}"),
        Fairness { strong, .. } => format!("FA{strong}"),
        Lambda { parameters, .. } => format!("L{}", parameters.len()),
        Map { binders, .. } => format!("M{}", binders.len()),
        SetMap {
            binders, predicate, ..
        } => format!("SM{}{}", binders.len(), predicate.is_some()),
        SetMapCartesian { binders, .. } => format!("SC{}", binders.len()),
        Let { bindings, .. } => format!("LET{}", bindings.len()),
        LetOperator { parameters, .. } => format!("LO{}", parameters.len()),
        other => format!("{:?}", std::mem::discriminant(other)),
    }
}

#[derive(Default, Clone)]
struct Occurrence {
    id: usize,
    path: Vec<(usize, u32)>,
}

struct Scan<'a> {
    m: &'a Module,
    tag: String,
    defs: HashMap<SymbolId, usize>,
    lets: HashMap<SymbolId, Id>,
    domains: HashMap<SymbolId, Id>,
    variables: BTreeSet<SymbolId>,
    constants: BTreeSet<SymbolId>,
    free: Vec<Option<BTreeSet<SymbolId>>>,
    size: Vec<u64>,
    reads_state: BTreeSet<SymbolId>,
    acts: BTreeSet<SymbolId>,
    intern: HashMap<String, u32>,
    memo: HashMap<(usize, Vec<(SymbolId, u32)>), u32>,
    flags: HashMap<usize, (bool, bool)>,
    reach: Vec<u8>,
    out: Vec<serde_json::Value>,
}

impl<'a> Scan<'a> {
    fn new(m: &'a Module, tag: String) -> Self {
        let count = m.expressions.len();
        let defs = m
            .definitions
            .iter()
            .enumerate()
            .map(|(index, d)| (d.name, index))
            .collect();
        let mut lets = HashMap::new();
        let mut domains = HashMap::new();
        for node in &m.expressions {
            match &node.kind {
                Kind::Let { bindings, .. } => lets.extend(bindings.iter().copied()),
                Kind::Map { binders, .. }
                | Kind::SetMap { binders, .. }
                | Kind::SetMapCartesian { binders, .. } => {
                    domains.extend(binders.iter().copied());
                }
                Kind::Quant { binder, domain, .. }
                | Kind::SetFilter { binder, domain, .. }
                | Kind::Choose { binder, domain, .. } => {
                    domains.insert(*binder, *domain);
                }
                _ => {}
            }
        }
        let mut scan = Scan {
            m,
            tag,
            defs,
            lets,
            domains,
            variables: m.variables.iter().copied().collect(),
            constants: m.constants.iter().copied().collect(),
            free: vec![None; count],
            size: vec![0; count],
            reads_state: BTreeSet::new(),
            acts: BTreeSet::new(),
            intern: HashMap::new(),
            memo: HashMap::new(),
            flags: HashMap::new(),
            reach: vec![0; count],
            out: vec![],
        };
        scan.definition_levels();
        scan
    }

    fn kind(&self, id: Id) -> &'a Kind {
        &self.m.expressions[id.0].kind
    }

    fn free(&mut self, id: Id) -> BTreeSet<SymbolId> {
        if let Some(found) = &self.free[id.0] {
            return found.clone();
        }
        let kind = self.kind(id);
        let mut names = BTreeSet::new();
        if let Kind::Name(s) | Kind::Prime(s) = kind {
            names.insert(*s);
        }
        let mut size = 1u64;
        for edge in edges(kind) {
            let mut inner = self.free(edge.id);
            for bound in &edge.binds {
                inner.remove(bound);
            }
            names.extend(inner);
            size = size.saturating_add(self.size[edge.id.0]);
        }
        self.size[id.0] = size;
        self.free[id.0] = Some(names.clone());
        names
    }

    fn size(&mut self, id: Id) -> u64 {
        self.free(id);
        self.size[id.0]
    }

    fn definition_levels(&mut self) {
        let m = self.m;
        let mut direct_state = BTreeSet::new();
        let mut direct_act = BTreeSet::new();
        let mut calls: BTreeMap<SymbolId, BTreeSet<SymbolId>> = BTreeMap::new();
        for d in &m.definitions {
            let mut stack = vec![d.value];
            let mut seen = BTreeSet::new();
            while let Some(id) = stack.pop() {
                if !seen.insert(id.0) {
                    continue;
                }
                let kind = self.kind(id);
                match kind {
                    Kind::Name(s) if self.variables.contains(s) => {
                        direct_state.insert(d.name);
                    }
                    Kind::Name(s) if self.defs.contains_key(s) => {
                        calls.entry(d.name).or_default().insert(*s);
                    }
                    Kind::Prime(_)
                    | Kind::After(_)
                    | Kind::Enabled(_)
                    | Kind::Stutter { .. }
                    | Kind::TemporalStep { .. }
                    | Kind::Fairness { .. }
                    | Kind::Unary(Unary::Unchanged, _) => {
                        direct_state.insert(d.name);
                        direct_act.insert(d.name);
                    }
                    _ => {}
                }
                stack.extend(edges(kind).into_iter().map(|e| e.id));
            }
        }
        self.reads_state = closure(direct_state, &calls);
        self.acts = closure(direct_act, &calls);
    }

    fn walk_flags(&mut self, id: Id) -> (bool, bool) {
        if let Some(found) = self.flags.get(&id.0) {
            return *found;
        }
        let mut state = false;
        let mut act = false;
        let mut stack = vec![id];
        let mut seen = BTreeSet::new();
        while let Some(at) = stack.pop() {
            if !seen.insert(at.0) {
                continue;
            }
            let kind = self.kind(at);
            match kind {
                Kind::Name(s) => {
                    state |= self.variables.contains(s) || self.reads_state.contains(s);
                    act |= self.acts.contains(s);
                }
                Kind::Prime(_)
                | Kind::After(_)
                | Kind::Enabled(_)
                | Kind::Stutter { .. }
                | Kind::TemporalStep { .. }
                | Kind::Fairness { .. }
                | Kind::Unary(Unary::Unchanged, _) => {
                    state = true;
                    act = true;
                }
                _ => {}
            }
            stack.extend(edges(kind).into_iter().map(|e| e.id));
        }
        self.flags.insert(id.0, (state, act));
        (state, act)
    }

    fn is_local(&self, s: SymbolId) -> bool {
        !self.defs.contains_key(&s) && !self.constants.contains(&s) && !self.variables.contains(&s)
    }

    fn closed(&mut self, id: Id) -> bool {
        let (state, _) = self.walk_flags(id);
        !state && !self.free(id).iter().any(|s| self.is_local(*s))
    }

    fn key(&mut self, id: Id, env: &mut Vec<SymbolId>) -> u32 {
        let free = self.free(id);
        let relevant: Vec<(SymbolId, u32)> = env
            .iter()
            .enumerate()
            .filter(|(_, s)| free.contains(s))
            .map(|(level, s)| (*s, level as u32))
            .collect();
        let memo = (id.0, relevant);
        if let Some(found) = self.memo.get(&memo) {
            return *found;
        }
        let kind = self.kind(id);
        let mut text = match kind {
            Kind::Name(s) | Kind::Prime(s) => {
                let prefix = if matches!(kind, Kind::Prime(_)) {
                    "'"
                } else {
                    ""
                };
                match env.iter().rposition(|bound| bound == s) {
                    Some(level) => format!("{prefix}b{level}"),
                    None => format!("{prefix}s{}", s.0),
                }
            }
            other => tag(other),
        };
        let message = match kind {
            Kind::Call(f, args) if matches!(self.kind(*f), Kind::Builtin(Builtin::Assert)) => {
                args.get(1).copied()
            }
            _ => None,
        };
        for edge in edges(kind) {
            if message.is_some_and(|m| m.0 == edge.id.0) {
                continue;
            }
            let depth = env.len();
            env.extend(edge.binds.iter().copied());
            let child = self.key(edge.id, env);
            env.truncate(depth);
            text.push_str(&format!(",{child}"));
        }
        let next = self.intern.len() as u32;
        let key = *self.intern.entry(text).or_insert(next);
        self.memo.insert(memo, key);
        key
    }

    fn root_key(&mut self, id: Id) -> u32 {
        self.key(id, &mut vec![])
    }

    fn resolve(&self, mut id: Id) -> Id {
        for _ in 0..16 {
            let Kind::Name(s) = self.kind(id) else {
                return id;
            };
            if let Some(value) = self.lets.get(s) {
                id = *value;
            } else if let Some(index) = self.defs.get(s) {
                let d = &self.m.definitions[*index];
                if !d.parameters.is_empty() {
                    return id;
                }
                id = d.value;
            } else {
                return id;
            }
        }
        id
    }

    fn callee(&self, id: Id) -> Option<usize> {
        let Kind::Call(f, _) = self.kind(id) else {
            return None;
        };
        let Kind::Name(s) = self.kind(*f) else {
            return None;
        };
        self.defs.get(s).copied()
    }

    fn spread(&mut self, id: Id, mask: u8) {
        if self.reach[id.0] | mask == self.reach[id.0] {
            return;
        }
        self.reach[id.0] |= mask;
        let mask = self.reach[id.0];
        let kind = self.kind(id);
        if let Kind::Name(s) = kind {
            if let Some(index) = self.defs.get(s).copied() {
                self.spread(self.m.definitions[index].value, mask);
            }
            if let Some(value) = self.lets.get(s).copied() {
                self.spread(value, mask);
            }
            return;
        }
        match kind {
            Kind::After(v) | Kind::Unary(Unary::Unchanged, v) => self.spread(*v, mask | PRIME),
            Kind::Enabled(v) => self.spread(*v, mask | ENABLED),
            Kind::Stutter { action, frame } => {
                self.spread(*action, (mask & !INIT) | STEP);
                self.spread(*frame, (mask & !INIT) | STEP | PRIME);
            }
            Kind::Fairness { action, frame, .. } => {
                self.spread(*action, (mask & !INIT) | PROPERTY | ENABLED);
                self.spread(*frame, (mask & !INIT) | PROPERTY | PRIME);
            }
            Kind::TemporalStep { action, frame, .. } => {
                self.spread(*action, (mask & !INIT) | PROPERTY);
                self.spread(*frame, (mask & !INIT) | PROPERTY | PRIME);
            }
            _ => {
                for edge in edges(kind) {
                    self.spread(edge.id, mask);
                }
            }
        }
    }

    fn show(&self, id: Id, depth: usize) -> String {
        use Kind::*;
        if depth == 0 {
            return "...".into();
        }
        let s = |i: &Id| self.show(*i, depth - 1);
        let list = |v: &[Id]| {
            v.iter()
                .map(|i| self.show(*i, depth - 1))
                .collect::<Vec<_>>()
                .join(", ")
        };
        match self.kind(id) {
            Literal(self::Literal::Int(v)) => v.clone(),
            Literal(self::Literal::Bool(v)) => v.to_string(),
            Literal(self::Literal::String(v)) => format!("{v:?}"),
            Name(n) => self.m.name(*n).to_string(),
            Builtin(b) => format!("{b:?}"),
            Prime(n) => format!("{}'", self.m.name(*n)),
            After(v) => format!("({})'", s(v)),
            Unary(u, v) => format!("{u:?}({})", s(v)),
            Binary(b, x, y) => format!("({} {b:?} {})", s(x), s(y)),
            And(v) => format!("/\\[{}]", list(v)),
            Or(v) => format!("\\/[{}]", list(v)),
            Tuple(v) => format!("<<{}>>", list(v)),
            Set(v) => format!("{{{}}}", list(v)),
            Call(f, a) => format!("{}({})", s(f), list(a)),
            Field(v, f) => format!("{}.{f}", s(v)),
            Index(f, k) => format!("{}[{}]", s(f), s(k)),
            If { condition, yes, no } => {
                format!("IF {} THEN {} ELSE {}", s(condition), s(yes), s(no))
            }
            Choose {
                binder,
                domain,
                predicate,
            } => {
                format!(
                    "CHOOSE {} \\in {}: {}",
                    self.m.name(*binder),
                    s(domain),
                    s(predicate)
                )
            }
            Quant {
                universal,
                binder,
                domain,
                value,
            } => format!(
                "{} {} \\in {}: {}",
                if *universal { "\\A" } else { "\\E" },
                self.m.name(*binder),
                s(domain),
                s(value)
            ),
            SetFilter {
                binder,
                domain,
                predicate,
            } => {
                format!(
                    "{{{} \\in {}: {}}}",
                    self.m.name(*binder),
                    s(domain),
                    s(predicate)
                )
            }
            Map { binders, value } => {
                let b: Vec<_> = binders
                    .iter()
                    .map(|(n, d)| format!("{} \\in {}", self.m.name(*n), s(d)))
                    .collect();
                format!("[{} |-> {}]", b.join(", "), s(value))
            }
            SetMap { binders, value, .. } | SetMapCartesian { binders, value } => {
                let b: Vec<_> = binders
                    .iter()
                    .map(|(n, d)| format!("{} \\in {}", self.m.name(*n), s(d)))
                    .collect();
                format!("{{{}: {}}}", s(value), b.join(", "))
            }
            Record(f) => {
                let b: Vec<_> = f.iter().map(|(n, v)| format!("{n} |-> {}", s(v))).collect();
                format!("[{}]", b.join(", "))
            }
            Except { source, .. } => format!("[{} EXCEPT ...]", s(source)),
            FunctionExcept { source, .. } => format!("[{} EXCEPT ...]", s(source)),
            Let { value, .. } => format!("LET ... IN {}", s(value)),
            LetOperator { name, .. } | LetFunction { name, .. } => {
                format!("LET {} ...", self.m.name(*name))
            }
            Case(arms) => format!("CASE<{}>", arms.len()),
            other => {
                let text = format!("{other:?}");
                text.chars().take(24).collect()
            }
        }
    }

    fn emit(&mut self, class: &str, sub: &str, def: &str, id: Id, count: u64) {
        let size = self.size(id);
        let mask = self.reach[id.0];
        let contexts: Vec<&str> = NAMES
            .iter()
            .filter(|(bit, _)| mask & bit != 0)
            .map(|(_, n)| *n)
            .collect();
        let origin = &self.m.expressions[id.0].origin;
        let mut text = self.show(id, 5);
        if text.len() > 260 {
            let mut end = 260;
            while !text.is_char_boundary(end) {
                end -= 1;
            }
            text.truncate(end);
        }
        self.out.push(json!({
            "spec": self.tag, "class": class, "sub": sub, "def": def, "ctx": contexts,
            "size": size, "count": count, "file": origin.file, "line": origin.line, "text": text,
        }));
    }

    fn built_set(&self, id: Id) -> Option<&'static str> {
        match self.kind(self.resolve(id)) {
            Kind::SetFilter { .. } => Some("filter"),
            Kind::SetMap { .. } | Kind::SetMapCartesian { .. } => Some("image"),
            Kind::Binary(Binary::Union | Binary::Intersect | Binary::Difference, ..) => {
                Some("set_op")
            }
            _ => None,
        }
    }

    fn reads_through(&self, id: Id) -> Option<&'static str> {
        let target = self.resolve(id);
        let top = |kind: &Kind| match kind {
            Kind::Map { .. } => Some("map"),
            Kind::Record(_) => Some("record"),
            Kind::FunctionLiteral(_) => Some("function_literal"),
            Kind::Tuple(_) => Some("tuple"),
            Kind::Except { .. } | Kind::FunctionExcept { .. } => Some("except"),
            _ => None,
        };
        if let Some(found) = top(self.kind(target)) {
            return Some(found);
        }
        let index = self.callee(target)?;
        let mut body = self.m.definitions[index].value;
        while let Kind::Let { value, .. } = self.kind(body) {
            body = *value;
        }
        top(self.kind(body)).map(|name| match name {
            "map" => "call_map",
            "record" => "call_record",
            _ => "call_other",
        })
    }

    fn is_simple(&self, id: Id) -> bool {
        match self.kind(id) {
            Kind::Literal(_) => true,
            Kind::Name(s) => {
                self.variables.contains(s)
                    || self.constants.contains(s)
                    || self
                        .m
                        .definitions
                        .iter()
                        .any(|d| d.name == *s && d.parameters.is_empty())
            }
            _ => false,
        }
    }

    fn node_classes(&mut self, def: &str, id: Id) {
        let kind = self.kind(id);
        if self.reach[id.0] == 0 {
            return;
        }
        match kind {
            Kind::Binary(Binary::In | Binary::NotIn, _, set) if !self.closed(*set) => {
                if let Some(built) = self.built_set(*set) {
                    self.emit("c3_built_set", &format!("member_{built}"), def, id, 1);
                }
            }
            Kind::Binary(Binary::SubsetEq, set, _) if !self.closed(*set) => {
                if let Some(built) = self.built_set(*set) {
                    self.emit("c3_built_set", &format!("subset_{built}"), def, id, 1);
                }
            }
            Kind::Binary(Binary::Equal | Binary::NotEqual, a, b) => {
                let empty =
                    |scan: &Self, x: Id| matches!(scan.kind(x), Kind::Set(v) if v.is_empty());
                for (set, other) in [(*a, *b), (*b, *a)] {
                    if empty(self, other)
                        && !self.closed(set)
                        && let Some(built) = self.built_set(set)
                    {
                        self.emit("c3_built_set", &format!("empty_{built}"), def, id, 1);
                    }
                }
                if self.root_key(*a) == self.root_key(*b) {
                    self.emit("c5_check", "force_self_equal", def, id, 1);
                }
                if let Kind::Field(_, field) = self.kind(*a)
                    && field == "tag"
                {
                    self.emit("c10_tag_compare", "tag_equal", def, id, 1);
                }
            }
            Kind::Binary(Binary::Override, ..) if !self.closed(id) => {
                self.emit("c11_rebuild", "override", def, id, 1);
            }
            Kind::SetFilter { domain, .. } if !self.closed(*domain) => {
                if let Some(built) = self.built_set(*domain) {
                    self.emit("c3_built_set", &format!("filter_over_{built}"), def, id, 1);
                }
            }
            Kind::Quant { domain, .. } => {
                self.predicate_type_check(def, id);
                if !self.closed(*domain)
                    && let Some(built) = self.built_set(*domain)
                {
                    self.emit("c3_built_set", &format!("quant_{built}"), def, id, 1);
                }
            }
            Kind::Choose { domain, .. } => {
                if let Some(built) = self.built_set(*domain) {
                    self.emit("c6_choose", &format!("over_{built}"), def, id, 1);
                }
            }
            Kind::Map { binders, value } => {
                if let Kind::If { condition, .. } = self.kind(*value)
                    && let Kind::Binary(Binary::Equal, a, b) = self.kind(*condition)
                {
                    let binder = binders.iter().map(|(s, _)| *s).collect::<Vec<_>>();
                    let is_binder = |scan: &Self, x: Id| matches!(scan.kind(x), Kind::Name(s) if binder.contains(s));
                    if is_binder(self, *a) || is_binder(self, *b) {
                        self.emit("c11_rebuild", "map_with_key_test", def, id, 1);
                    }
                }
            }
            Kind::Index(x, _) | Kind::Field(x, _) | Kind::Unary(Unary::Domain, x) => {
                if !self.closed(*x)
                    && let Some(through) = self.reads_through(*x)
                {
                    self.emit("c4_build_read", through, def, id, 1);
                }
            }
            Kind::If { yes, no, .. } => {
                if self.root_key(*yes) == self.root_key(*no) {
                    self.emit("c12_same_arms", "if", def, id, 1);
                }
            }
            Kind::Call(f, args) => {
                if matches!(self.kind(*f), Kind::Builtin(Builtin::Assert)) {
                    let message = match args.get(1).map(|a| self.kind(*a)) {
                        Some(Kind::Literal(Literal::String(m))) => message_class(m),
                        _ => "other".into(),
                    };
                    if message.ends_with("is outside its declared range") {
                        let scans = args.first().is_some_and(|c| self.has_quantifier(*c));
                        let primed = args.first().is_some_and(|c| self.has_prime(*c));
                        let sub = match (primed, scans) {
                            (true, true) => "write_scans_all_entries",
                            (true, false) => "write_value",
                            (false, true) => "built_value_scans_all_entries",
                            (false, false) => "built_value",
                        };
                        self.emit("c13_range_check", sub, def, id, 1);
                    } else if message.ends_with("does not have its declared fixed key set") {
                        self.emit("c13_range_check", "fixed_key_set", def, id, 1);
                    } else {
                        self.emit("c5_check", &format!("assert: {message}"), def, id, 1);
                    }
                } else if matches!(self.kind(*f), Kind::Builtin(Builtin::Cardinality)) {
                    if let Some(set) = args.first().copied()
                        && !self.closed(set)
                        && let Some(built) = self.built_set(set)
                    {
                        self.emit("c3_built_set", &format!("cardinality_{built}"), def, id, 1);
                    }
                } else if let Some(index) = self.callee(id) {
                    let d = &self.m.definitions[index];
                    if !self.m.recursive.contains(&d.name)
                        && !args.is_empty()
                        && args.iter().all(|a| self.is_simple(*a))
                    {
                        let value = d.value;
                        let size = self.size(value);
                        let sub = if size > 200 {
                            "simple_args_body_over_200"
                        } else {
                            "simple_args_not_inlined"
                        };
                        self.emit("c7_call", sub, def, id, 1);
                    }
                }
            }
            Kind::Let { bindings, .. }
                if bindings
                    .iter()
                    .any(|(_, v)| matches!(self.kind(*v), Kind::Name(_))) =>
            {
                let aliases = bindings
                    .iter()
                    .filter(|(_, v)| matches!(self.kind(*v), Kind::Name(_)))
                    .count();
                self.emit(
                    "c14_let_alias",
                    "binding_is_a_name",
                    def,
                    id,
                    aliases as u64,
                );
                self.not_reused(def, id);
            }
            Kind::Let { .. } => self.not_reused(def, id),
            Kind::Case(_) => self.case_forms(def, id),
            _ => {}
        }
        if let Kind::Let { bindings, value } = kind
            && let ([(name, _)], Kind::Name(body)) = (bindings.as_slice(), self.kind(*value))
            && name == body
        {
            self.emit("c14_let_alias", "let_gives_its_own_value", def, id, 1);
        }
        if let Kind::Binary(Binary::Equal | Binary::NotEqual, a, b) = kind {
            let built =
                |scan: &Self, x: Id| matches!(scan.kind(x), Kind::Record(_) | Kind::Tuple(_));
            if built(self, *a) || built(self, *b) {
                self.emit("c4_build_read", "compare_with_built_value", def, id, 1);
            }
        }
    }

    fn not_reused(&mut self, def: &str, id: Id) {
        let kind = self.kind(id);
        match kind {
            Kind::Let { bindings, value } if self.reach[id.0] & (PRIME | ENABLED) != 0 => {
                for (position, (name, _)) in bindings.iter().enumerate() {
                    let mut uses = self.count_name(*value, *name);
                    for (_, later) in &bindings[position + 1..] {
                        uses += self.count_name(*later, *name);
                    }
                    if uses >= 2 {
                        let place = if self.reach[id.0] & PRIME != 0 {
                            "prime"
                        } else {
                            "enabled"
                        };
                        self.emit("c8_let_not_reused", place, def, id, uses);
                    }
                }
            }
            _ => {}
        }
    }

    fn tag_test(&self, id: Id) -> Option<(SymbolId, String)> {
        let Kind::Binary(Binary::Equal, a, b) = self.kind(id) else {
            return None;
        };
        let (Kind::Field(x, field), Kind::Literal(Literal::String(text))) =
            (self.kind(*a), self.kind(*b))
        else {
            return None;
        };
        let Kind::Name(name) = self.kind(*x) else {
            return None;
        };
        (field == "tag").then(|| (*name, text.clone()))
    }

    fn tag_of_set(&self, set: Id) -> Option<String> {
        let Kind::SetFilter {
            binder,
            domain,
            predicate,
        } = self.kind(self.resolve(set))
        else {
            return None;
        };
        let direct = match self.kind(*predicate) {
            Kind::Case(arms) => arms
                .first()
                .and_then(|(guard, _)| guard.and_then(|g| self.tag_test(g))),
            _ => self.tag_test(*predicate),
        };
        match direct {
            Some((name, text)) if name == *binder => Some(text),
            _ => self.tag_of_set(*domain),
        }
    }

    fn case_forms(&mut self, def: &str, id: Id) {
        let Kind::Case(arms) = self.kind(id) else {
            return;
        };
        let boolean = |scan: &Self, v: Id| matches!(scan.kind(v), Kind::Literal(Literal::Bool(_)));
        if arms.len() == 2
            && arms[1].0.is_none()
            && boolean(self, arms[0].1)
            && boolean(self, arms[1].1)
        {
            self.emit("c15_tag_case", "case_gives_only_a_boolean", def, id, 1);
        }
        if arms.len() == 1
            && let Some((name, text)) = arms[0].0.and_then(|g| self.tag_test(g))
        {
            let known = self.domains.get(&name).and_then(|d| self.tag_of_set(*d));
            let sub = if known.as_deref() == Some(text.as_str()) {
                "one_arm_tag_known_from_domain"
            } else {
                "one_arm_tag_not_known"
            };
            self.emit("c15_tag_case", sub, def, id, 1);
        }
        for (guard, _) in arms {
            if let Some((name, text)) = guard.and_then(|g| self.tag_test(g))
                && (arms.len() > 2 || arms.len() == 1 || arms.iter().any(|(g, _)| g.is_none()))
                && self
                    .domains
                    .get(&name)
                    .and_then(|d| self.tag_of_set(*d))
                    .as_deref()
                    == Some(text.as_str())
                && arms.len() > 1
            {
                self.emit("c15_tag_case", "arm_tag_known_from_domain", def, id, 1);
            }
        }
    }

    fn has_assert(&self, id: Id) -> bool {
        let kind = self.kind(id);
        matches!(kind, Kind::Builtin(Builtin::Assert))
            || edges(kind).iter().any(|e| self.has_assert(e.id))
    }

    fn has_prime(&self, id: Id) -> bool {
        let kind = self.kind(id);
        matches!(kind, Kind::Prime(_) | Kind::After(_))
            || edges(kind).iter().any(|e| self.has_prime(e.id))
    }

    fn predicate_type_check(&mut self, def: &str, id: Id) {
        let Kind::Quant {
            universal: true,
            binder,
            value,
            ..
        } = self.kind(id)
        else {
            return;
        };
        let mut body = *value;
        while let Kind::Let { value, .. } = self.kind(body) {
            body = *value;
        }
        let Kind::Case(arms) = self.kind(body) else {
            return;
        };
        let tests = arms
            .iter()
            .filter(|(g, _)| {
                g.and_then(|g| self.tag_test(g))
                    .is_some_and(|(n, _)| n == *binder)
            })
            .count();
        if tests >= 2 && self.reach[id.0] & INVARIANT != 0 {
            self.emit("c16_predicate_check", "forall_case_on_tag", def, id, 1);
        }
    }

    fn has_quantifier(&self, id: Id) -> bool {
        let kind = self.kind(id);
        matches!(kind, Kind::Quant { .. }) || edges(kind).iter().any(|e| self.has_quantifier(e.id))
    }

    fn count_name(&self, id: Id, name: SymbolId) -> u64 {
        let kind = self.kind(id);
        if matches!(kind, Kind::Name(s) if *s == name) {
            return 1;
        }
        edges(kind)
            .iter()
            .map(|e| self.count_name(e.id, name))
            .sum()
    }

    fn definition(&mut self, index: usize) {
        let d = &self.m.definitions[index];
        let name = self.m.name(d.name).to_string();
        if self.reach[d.value.0] == 0 {
            let size = self.size(d.value);
            self.out.push(json!({"spec": self.tag, "class": "unreached_definition", "def": name, "ctx": [], "size": size, "count": 1}));
            return;
        }
        if d.parameters.is_empty() && self.closed(d.value) {
            return;
        }
        let mut occurrences: BTreeMap<u32, Vec<Occurrence>> = BTreeMap::new();
        let mut frames: Vec<BTreeSet<SymbolId>> = vec![];
        let mut budget = 2_000_000u64;
        let mut seen = BTreeSet::new();
        let mut path = vec![];
        let mut picks: BTreeMap<(u32, u32), (Id, bool, bool)> = BTreeMap::new();
        self.tree(
            &name,
            d.value,
            &mut frames,
            &mut path,
            false,
            &mut occurrences,
            &mut budget,
            &mut seen,
            &mut picks,
        );
        if budget == 0 {
            self.out.push(json!({"spec": self.tag, "class": "budget_hit", "def": name, "ctx": [], "size": 0, "count": 1}));
        }
        for (id, any, pick) in picks.into_values() {
            if any && pick {
                self.emit("c6_choose", "any_then_pick", &name, id, 1);
            }
        }
        self.repeats(&name, occurrences);
    }

    #[allow(clippy::too_many_arguments)]
    fn tree(
        &mut self,
        def: &str,
        id: Id,
        frames: &mut Vec<BTreeSet<SymbolId>>,
        path: &mut Vec<(usize, u32)>,
        reported: bool,
        occurrences: &mut BTreeMap<u32, Vec<Occurrence>>,
        budget: &mut u64,
        seen: &mut BTreeSet<usize>,
        picks: &mut BTreeMap<(u32, u32), (Id, bool, bool)>,
    ) {
        if *budget == 0 {
            return;
        }
        *budget -= 1;
        let kind = self.kind(id);
        let (state, act) = self.walk_flags(id);
        let size = self.size(id);
        let free = self.free(id);
        let trivial = matches!(
            kind,
            Kind::Name(_)
                | Kind::Literal(_)
                | Kind::Builtin(_)
                | Kind::Prime(_)
                | Kind::Lambda { .. }
                | Kind::LetOperator { .. }
                | Kind::LetFunction { .. }
                | Kind::Stutter { .. }
                | Kind::Fairness { .. }
                | Kind::TemporalStep { .. }
        ) || size < 3;
        let closed = !state && !free.iter().any(|s| self.is_local(*s));
        let mut reported = reported;
        if !trivial && !act && !reported && self.reach[id.0] != 0 {
            if closed && !self.only_literals(id) {
                let sub = if frames.is_empty() {
                    "no_binder"
                } else {
                    "under_binder"
                };
                self.emit("c2_closed", sub, def, id, 1);
                reported = true;
            } else if !closed
                && let Some(frame) = frames.last()
                && free.is_disjoint(frame)
            {
                self.emit("c9_binder_free", "no_read_of_innermost_binder", def, id, 1);
                reported = true;
            }
        }
        if !trivial && !act && !closed {
            let key = self.root_key(id);
            occurrences.entry(key).or_default().push(Occurrence {
                id: id.0,
                path: path.clone(),
            });
        }
        if seen.insert(id.0) {
            self.node_classes(def, id);
            match kind {
                Kind::Quant {
                    universal: false,
                    binder,
                    domain,
                    value,
                }
                | Kind::Choose {
                    binder,
                    domain,
                    predicate: value,
                } => {
                    let domain_key = self.root_key(*domain);
                    let predicate_key = self.key(*value, &mut vec![*binder]);
                    let is_pick = matches!(kind, Kind::Choose { .. });
                    let entry = picks
                        .entry((domain_key, predicate_key))
                        .or_insert((id, false, false));
                    if is_pick {
                        entry.0 = id;
                        entry.2 = true;
                    } else {
                        entry.1 = true;
                    }
                }
                _ => {}
            }
        }
        for edge in edges(kind) {
            let pushed = edge.arm.is_some();
            if let Some(arm) = edge.arm {
                path.push((id.0, arm));
            }
            let new_frame = edge.frame;
            if new_frame {
                frames.push(edge.binds.iter().copied().collect());
            } else if let Some(top) = frames.last_mut() {
                top.extend(edge.binds.iter().copied());
            }
            self.tree(
                def,
                edge.id,
                frames,
                path,
                reported,
                occurrences,
                budget,
                seen,
                picks,
            );
            if new_frame {
                frames.pop();
            }
            if pushed {
                path.pop();
            }
        }
    }

    fn only_literals(&self, id: Id) -> bool {
        let kind = self.kind(id);
        match kind {
            Kind::Literal(_) => true,
            Kind::Set(_)
            | Kind::Tuple(_)
            | Kind::Record(_)
            | Kind::Unary(..)
            | Kind::Binary(..) => edges(kind).iter().all(|e| self.only_literals(e.id)),
            _ => false,
        }
    }

    fn repeats(&mut self, def: &str, occurrences: BTreeMap<u32, Vec<Occurrence>>) {
        let repeated: BTreeSet<u32> = occurrences
            .iter()
            .filter(|(_, list)| {
                worst(&list.iter().map(|o| o.path.as_slice()).collect::<Vec<_>>()) >= 2
            })
            .map(|(key, _)| *key)
            .collect();
        let mut contained = BTreeSet::new();
        for key in &repeated {
            for occurrence in &occurrences[key] {
                let mut stack: Vec<Id> = edges(self.kind(Id(occurrence.id)))
                    .iter()
                    .map(|e| e.id)
                    .collect();
                while let Some(at) = stack.pop() {
                    contained.insert(at.0);
                    stack.extend(edges(self.kind(at)).iter().map(|e| e.id));
                }
            }
        }
        for key in repeated {
            let list = &occurrences[&key];
            let open: Vec<&Occurrence> =
                list.iter().filter(|o| !contained.contains(&o.id)).collect();
            let times = worst(&open.iter().map(|o| o.path.as_slice()).collect::<Vec<_>>());
            if times >= 2 {
                let sub = if self.has_assert(Id(open[0].id)) {
                    "holds_a_check"
                } else if matches!(self.kind(Id(open[0].id)), Kind::Call(f, _) if matches!(self.kind(*f), Kind::Name(_)))
                {
                    "call"
                } else {
                    "other"
                };
                self.emit("c1_repeat", sub, def, Id(open[0].id), times);
            }
        }
    }

    fn run(mut self, configs: &[String], thin_calls: bool) -> Vec<serde_json::Value> {
        for config in configs {
            let mut section = 0u8;
            for token in config.split_whitespace() {
                section = match token {
                    "SPECIFICATION" => INIT,
                    "INVARIANT" | "INVARIANTS" => INVARIANT,
                    "PROPERTY" | "PROPERTIES" => PROPERTY,
                    "CONSTRAINT" | "CONSTRAINTS" | "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => {
                        CONSTRAINT
                    }
                    "VIEW" => VIEW,
                    "CONSTANT" | "CONSTANTS" | "SYMMETRY" | "CHECK_DEADLOCK" | "INIT" | "NEXT"
                    | "ALIAS" => 0,
                    name => {
                        if section != 0 {
                            let found = self
                                .m
                                .definitions
                                .iter()
                                .find(|d| self.m.name(d.name) == name);
                            if let Some(d) = found {
                                self.spread(d.value, section);
                            }
                        }
                        section
                    }
                };
            }
        }
        for index in 0..self.m.definitions.len() {
            self.definition(index);
        }
        if thin_calls {
            for index in 0..self.m.definitions.len() {
                let d = &self.m.definitions[index];
                if self.reach[d.value.0] == 0 {
                    continue;
                }
                let name = self.m.name(d.name).to_string();
                let thin = match self.kind(d.value) {
                    Kind::Name(s) => !self.variables.contains(s),
                    Kind::Call(f, args) => {
                        matches!(self.kind(*f), Kind::Name(_))
                            && args.len() == d.parameters.len()
                            && args
                                .iter()
                                .zip(&d.parameters)
                                .all(|(a, p)| matches!(self.kind(*a), Kind::Name(s) if s == p))
                    }
                    _ => false,
                };
                if thin {
                    self.emit("c7_call", "pass_through_definition", &name, d.value, 1);
                }
            }
        }
        self.out
    }
}

fn closure(
    mut set: BTreeSet<SymbolId>,
    calls: &BTreeMap<SymbolId, BTreeSet<SymbolId>>,
) -> BTreeSet<SymbolId> {
    loop {
        let more: Vec<SymbolId> = calls
            .iter()
            .filter(|(name, called)| !set.contains(name) && called.iter().any(|c| set.contains(c)))
            .map(|(name, _)| *name)
            .collect();
        if more.is_empty() {
            return set;
        }
        set.extend(more);
    }
}

fn worst(paths: &[&[(usize, u32)]]) -> u64 {
    let mut total = 0u64;
    let mut groups: BTreeMap<usize, BTreeMap<u32, Vec<&[(usize, u32)]>>> = BTreeMap::new();
    for path in paths {
        match path.split_first() {
            None => total += 1,
            Some(((node, arm), rest)) => groups
                .entry(*node)
                .or_default()
                .entry(*arm)
                .or_default()
                .push(rest),
        }
    }
    for arms in groups.values() {
        total += arms.values().map(|rest| worst(rest)).max().unwrap_or(0);
    }
    total
}

fn message_class(message: &str) -> String {
    let text = message.rsplit(": ").next().unwrap_or(message);
    let cleaned: String = text.chars().filter(|c| !c.is_ascii_digit()).collect();
    for (ending, name) in [
        (
            "is outside its declared range",
            "is outside its declared range",
        ),
        (
            "does not have its declared fixed key set",
            "does not have its declared fixed key set",
        ),
    ] {
        if cleaned.ends_with(ending) {
            return format!("state {name}");
        }
    }
    if cleaned.starts_with("recursive call") {
        return "recursive call check".into();
    }
    if cleaned.starts_with("call to") {
        return "call requires check".into();
    }
    cleaned.chars().take(48).collect()
}

fn scan(entry: &str, tag: &str) -> Result<Vec<serde_json::Value>, String> {
    let provider = modules::DiskProvider::new(Path::new(entry))?;
    let project = modules::load(&provider, provider.entry()).map_err(|e| e.to_string())?;
    let checked =
        check::check_with_names(project.declarations, project.names).map_err(|e| e.to_string())?;
    let compilation = backend::compile(&checked, "Model").map_err(|e| e.to_string())?;
    let configs: Vec<String> = compilation
        .artifacts
        .jobs
        .iter()
        .map(|job| job.config.clone())
        .collect();
    let module = &compilation.target;
    let mut out = Scan::new(module, tag.to_string()).run(&configs, true);
    out.push(json!({
        "spec": tag, "class": "summary", "nodes": module.expressions.len(),
        "definitions": module.definitions.len(), "jobs": configs.len(),
    }));
    Ok(out)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (entry, tag) = match args.as_slice() {
        [entry, tag] => (entry.clone(), tag.clone()),
        _ => {
            eprintln!("usage: ir_scan SOURCE.tal TAG");
            std::process::exit(2);
        }
    };
    let worker = std::thread::Builder::new()
        .stack_size(1 << 29)
        .spawn(move || match scan(&entry, &tag) {
            Ok(rows) => {
                for row in rows {
                    println!("{row}");
                }
            }
            Err(error) => {
                let first = error.lines().next().unwrap_or("").to_string();
                println!("{}", json!({"spec": tag, "class": "error", "text": first}));
            }
        })
        .expect("start worker");
    worker.join().expect("worker");
}
