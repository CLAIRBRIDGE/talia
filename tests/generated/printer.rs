//! Every Talia syntax choice of the generated tests lives in this file: how a
//! model is printed, how it is laid out across files (`use`, `inst`, `maps`,
//! `refines`), the lexer used by the text rewrites of repository models, and
//! the token vocabulary of the crash fuzzer. When the language syntax changes
//! (`#` comments, `//` division, `-` on sets), only this file changes.
//!
//! The printer emits no comments and avoids `minus`, `div` and `/`.

use crate::generated::model::*;

/// The line-comment marker.
pub const LINE_COMMENT: &str = "#";

pub struct SourceFile {
    pub path: String,
    pub text: String,
}

/// How a model is split across files. The entry file is always `main.tal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layout {
    /// One file.
    Single,
    /// Types, constants and pure functions in `lib.tal`, `use lib *`.
    SplitStar,
    /// The same, `use lib { names }`.
    SplitNames,
    /// The same, `use lib { types }` and every other library name qualified.
    SplitQualified,
    /// Only the types in `types.tal`, `use types *`.
    TypeModule,
    /// Types, then definitions, then the model: three files.
    Split3,
    /// State, derived values and `init` in `machine.tal`; actions and
    /// properties in the entry, which writes the imported state.
    StateModule,
    /// The state machine in `machine.tal`, entered through `inst m = machine()`.
    InstPlain,
    /// The full model in the entry, plus `inst target = abs() maps { ... }` of
    /// an identical copy and `refines target` in every spec. Types shared
    /// through `lib.tal`.
    InstMaps,
    /// The same, with the types declared in the abstract module itself.
    InstMapsOwnTypes,
}

impl Layout {
    pub const ALL: [Layout; 10] = [
        Layout::Single,
        Layout::SplitStar,
        Layout::SplitNames,
        Layout::SplitQualified,
        Layout::TypeModule,
        Layout::Split3,
        Layout::StateModule,
        Layout::InstPlain,
        Layout::InstMaps,
        Layout::InstMapsOwnTypes,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Layout::Single => "single",
            Layout::SplitStar => "split_star",
            Layout::SplitNames => "split_names",
            Layout::SplitQualified => "split_qualified",
            Layout::TypeModule => "type_module",
            Layout::Split3 => "split3",
            Layout::StateModule => "state_module",
            Layout::InstPlain => "inst_plain",
            Layout::InstMaps => "inst_maps",
            Layout::InstMapsOwnTypes => "inst_maps_own_types",
        }
    }
}

const LIB: &str = "lib";
const INSTANCE: &str = "m";
const TARGET: &str = "target";

#[derive(Clone, Copy)]
struct Ctx<'m> {
    m: &'m Model,
    /// Qualifier for constructors, constants and pure fns of `lib.tal`.
    lib: Option<&'static str>,
    /// Qualifier for state reads (an instance).
    inst: Option<&'static str>,
    /// Print derived reads as their bodies.
    inline_derived: bool,
    /// Every declaration printed `pub`.
    force_pub: bool,
}

impl<'m> Ctx<'m> {
    fn new(m: &'m Model) -> Self {
        Self {
            m,
            lib: None,
            inst: None,
            inline_derived: false,
            force_pub: false,
        }
    }

    fn lib_name(&self, name: &str) -> String {
        match self.lib {
            Some(q) => format!("{q}.{name}"),
            None => name.to_string(),
        }
    }

    fn pubp(&self, public: bool) -> &'static str {
        if public || self.force_pub { "pub " } else { "" }
    }

    // ----- types -----

    fn ty(&self, t: &Ty) -> String {
        match t {
            Ty::Bool => "Bool".into(),
            Ty::Int => "Int".into(),
            Ty::Range(lo, hi) => format!("{lo}..{hi}"),
            Ty::Enum(e) => self.m.enums[*e].name.clone(),
            Ty::Record(r) => self.m.records[*r].name.clone(),
            Ty::Set(t) => format!("Set({})", self.ty(t)),
            Ty::List(t) => format!("List({})", self.ty(t)),
            Ty::Map(k, v) => format!("Map({}, {})", self.ty(k), self.ty(v)),
            Ty::Tuple(ts) => format!(
                "({})",
                ts.iter().map(|t| self.ty(t)).collect::<Vec<_>>().join(", ")
            ),
            Ty::Var(name) => name.clone(),
        }
    }

    // ----- expressions -----

    fn atomic(&self, e: &Expr) -> bool {
        match e {
            Expr::Int(n) => *n >= 0,
            Expr::Derived(_) => !self.inline_derived,
            Expr::Not(_)
            | Expr::Neg(_)
            | Expr::Bin(..)
            | Expr::If(..)
            | Expr::Quant(..)
            | Expr::RangeSet(..)
            | Expr::Case(..) => false,
            _ => true,
        }
    }

    fn atom(&self, e: &Expr) -> String {
        if self.atomic(e) {
            self.expr(e)
        } else {
            format!("({})", self.expr(e))
        }
    }

    /// A position followed by a brace block (`if`, `when`, quantifier and
    /// `choose` domains, `case` scrutinee): never let a literal brace start there.
    fn guarded(&self, e: &Expr) -> String {
        let text = self.atom(e);
        if text.contains('{') && !text.starts_with('(') {
            format!("({text})")
        } else {
            text
        }
    }

    /// A body after `|` or `|->`: braces there always start a block.
    fn after_bar(&self, e: &Expr) -> String {
        let text = self.atom(e);
        if text.starts_with('{') {
            format!("{{ {text} }}")
        } else {
            text
        }
    }

    /// An element or value at the start of a brace literal.
    fn lead(&self, e: &Expr) -> String {
        let text = self.atom(e);
        if text.starts_with('{') {
            format!("({text})")
        } else {
            text
        }
    }

    fn expr(&self, e: &Expr) -> String {
        let m = self.m;
        match e {
            Expr::Int(n) => n.to_string(),
            Expr::Bool(v) => if *v { "True" } else { "False" }.into(),
            Expr::Ctor(en, c) => self.lib_name(&m.enums[*en].ctors[*c]),
            Expr::State(s) => self.state_name(*s),
            Expr::Param(p) => m.params[*p].name.clone(),
            Expr::Const(c) => self.lib_name(&m.consts[*c].name),
            Expr::Derived(d) => {
                if self.inline_derived {
                    self.expr(&m.deriveds[*d].value)
                } else {
                    m.deriveds[*d].name.clone()
                }
            }
            Expr::Local(name) => name.clone(),
            // `!(a in b)` is spelled `a notin b`: the checker warns on the
            // negated form and fmt can only rewrite it in a single-file model.
            Expr::Not(a) => match &**a {
                Expr::Bin(BinOp::In, x, y) => {
                    format!("{} notin {}", self.atom(x), self.atom(y))
                }
                Expr::Bin(BinOp::NotIn, x, y) => {
                    format!("{} in {}", self.atom(x), self.atom(y))
                }
                _ => format!("!{}", self.atom(a)),
            },
            Expr::Neg(a) => format!("-{}", self.atom(a)),
            Expr::Bin(op, a, c) => {
                format!("{} {} {}", self.atom(a), binop(*op), self.atom(c))
            }
            Expr::If(c, t, f) => format!(
                "if {} {{ {} }} else {{ {} }}",
                self.guarded(c),
                self.expr(t),
                self.expr(f)
            ),
            Expr::Call(f, args) => {
                let decl = &m.fns[*f];
                let name = if decl.reads_state(m) {
                    decl.name.clone()
                } else {
                    self.lib_name(&decl.name)
                };
                format!("{name}({})", self.list(args))
            }
            Expr::Field(r, rec, f) => {
                format!("{}.{}", self.atom(r), m.records[*rec].fields[*f].0)
            }
            // Record constructors stay unqualified: `lib.Rec0(..)` is rejected
            // ("record construction needs a named constructor", a finding).
            Expr::Record(r, values) => {
                let rec = &m.records[*r];
                let fields = rec
                    .fields
                    .iter()
                    .zip(values)
                    .map(|((name, _), v)| format!("{name}: {}", self.expr(v)))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{}({fields})", rec.ctor)
            }
            Expr::RecordWith(r, base, f, v) => {
                let rec = &m.records[*r];
                format!(
                    "{}(..{}, {}: {})",
                    rec.ctor,
                    self.atom(base),
                    rec.fields[*f].0,
                    self.expr(v)
                )
            }
            Expr::SetLit(items) => {
                if items.is_empty() {
                    "{}".into()
                } else {
                    let first = self.lead(&items[0]);
                    let rest: Vec<_> = items[1..].iter().map(|i| self.atom(i)).collect();
                    let mut all = vec![first];
                    all.extend(rest);
                    format!("{{{}}}", all.join(", "))
                }
            }
            Expr::ListLit(items) => format!(
                "[{}]",
                items
                    .iter()
                    .map(|i| self.atom(i))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Expr::MapLit(entries) => {
                let parts: Vec<_> = entries
                    .iter()
                    .enumerate()
                    .map(|(i, (k, v))| {
                        let key = if i == 0 { self.lead(k) } else { self.atom(k) };
                        format!("{key}: {}", self.atom(v))
                    })
                    .collect();
                format!("{{{}}}", parts.join(", "))
            }
            Expr::MapUpdate(map, k, v) => {
                format!(
                    "{{..{}, {}: {}}}",
                    self.atom(map),
                    self.atom(k),
                    self.atom(v)
                )
            }
            Expr::FromKeys(binder, d, v) => {
                format!(
                    "{{{binder} in {} |-> {}}}",
                    self.guarded(d),
                    self.after_bar(v)
                )
            }
            Expr::Filter(binder, d, p) => {
                format!(
                    "{{{binder} in {} | {}}}",
                    self.guarded(d),
                    self.after_bar(p)
                )
            }
            Expr::Image(v, binder, d) => {
                format!("{{{} for {binder} in {}}}", self.lead(v), self.guarded(d))
            }
            Expr::ListImage(v, binder, d) => {
                format!("[{} for {binder} in {}]", self.atom(v), self.guarded(d))
            }
            Expr::ListFilter(binder, d, p) => {
                format!("[{binder} in {} | {}]", self.guarded(d), self.after_bar(p))
            }
            Expr::Quant(all, binder, d, p) => format!(
                "{} {binder} in {} {{ {} }}",
                if *all { "all" } else { "any" },
                self.guarded(d),
                self.expr(p)
            ),
            Expr::Index(map, k) => format!("{}[{}]", self.atom(map), self.expr(k)),
            Expr::Slice(l, lo, hi) => format!(
                "{}[{}:{}]",
                self.atom(l),
                lo.map(|n| n.to_string()).unwrap_or_default(),
                hi.map(|n| n.to_string()).unwrap_or_default()
            ),
            Expr::Size(x) => format!("{}.size", self.atom(x)),
            Expr::Lib(lib, prefixed, args) => {
                format!("{}({})", lib_name(*lib, *prefixed), self.list(args))
            }
            Expr::TypeSet(en) => m.enums[*en].name.clone(),
            Expr::RangeSet(lo, hi) => format!("{lo}..{hi}"),
            Expr::Tuple(items) => format!(
                "({})",
                items
                    .iter()
                    .map(|i| self.atom(i))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Expr::TupleGet(t, i) => format!("{}.{i}", self.atom(t)),
            Expr::Case(s, en, arms) => {
                let mut text = format!("case {} {{\n", self.guarded(s));
                for (c, arm) in arms.iter().enumerate() {
                    let value = self.atom(arm);
                    let value = if value.starts_with('{') {
                        format!("{{ {value} }}")
                    } else {
                        value
                    };
                    // Patterns are unqualified: a qualified constructor is not
                    // a pattern ("expected a case arm").
                    text.push_str(&format!("  {} -> {value}\n", m.enums[*en].ctors[c]));
                }
                text.push('}');
                text
            }
        }
    }

    fn state_name(&self, s: usize) -> String {
        match self.inst {
            Some(q) => format!("{q}.{}", self.m.states[s].name),
            None => self.m.states[s].name.clone(),
        }
    }

    fn list(&self, args: &[Expr]) -> String {
        args.iter()
            .map(|a| self.expr(a))
            .collect::<Vec<_>>()
            .join(", ")
    }

    // ----- statements -----

    fn stmts(&self, out: &mut String, stmts: &[Stmt], indent: usize) {
        let pad = "  ".repeat(indent);
        for stmt in stmts {
            match stmt {
                Stmt::Require(e) => out.push_str(&format!("{pad}require {}\n", self.expr(e))),
                Stmt::Let(name, _, e) => {
                    out.push_str(&format!("{pad}let {name} = {}\n", self.expr(e)))
                }
                Stmt::Choose(binder, _, d, inner) => {
                    out.push_str(&format!("{pad}choose {binder} in {} {{\n", self.guarded(d)));
                    self.stmts(out, inner, indent + 1);
                    out.push_str(&format!("{pad}}}\n"));
                }
                Stmt::When(c, then, otherwise) => {
                    out.push_str(&format!("{pad}when {} {{\n", self.guarded(c)));
                    self.stmts(out, then, indent + 1);
                    out.push_str(&format!("{pad}}} else {{\n"));
                    self.stmts(out, otherwise, indent + 1);
                    out.push_str(&format!("{pad}}}\n"));
                }
                Stmt::Next(writes) => {
                    let live: Vec<&Write> = writes.iter().filter(|w| self.write_live(w)).collect();
                    if live.is_empty() {
                        out.push_str(&format!("{pad}next {{}}\n"));
                    } else {
                        out.push_str(&format!("{pad}next {{\n"));
                        for w in live {
                            self.write(out, w, indent + 1);
                        }
                        out.push_str(&format!("{pad}}}\n"));
                    }
                }
            }
        }
    }

    fn write_live(&self, w: &Write) -> bool {
        match w {
            Write::Whole(s, _) | Write::Indexed(s, ..) => !self.m.states[*s].removed,
            Write::If(_, a, e) => a.iter().chain(e).any(|w| self.write_live(w)),
        }
    }

    fn write(&self, out: &mut String, w: &Write, indent: usize) {
        let pad = "  ".repeat(indent);
        match w {
            Write::Whole(s, e) => out.push_str(&format!(
                "{pad}{}' = {}\n",
                self.m.states[*s].name,
                self.expr(e)
            )),
            Write::Indexed(s, k, v) => out.push_str(&format!(
                "{pad}{}'[{}] = {}\n",
                self.m.states[*s].name,
                self.expr(k),
                self.expr(v)
            )),
            Write::If(c, then, otherwise) => {
                out.push_str(&format!("{pad}if {} {{\n", self.guarded(c)));
                for w in then.iter().filter(|w| self.write_live(w)) {
                    self.write(out, w, indent + 1);
                }
                let otherwise: Vec<&Write> =
                    otherwise.iter().filter(|w| self.write_live(w)).collect();
                if otherwise.is_empty() {
                    out.push_str(&format!("{pad}}}\n"));
                } else {
                    out.push_str(&format!("{pad}}} else {{\n"));
                    for w in otherwise {
                        self.write(out, w, indent + 1);
                    }
                    out.push_str(&format!("{pad}}}\n"));
                }
            }
        }
    }

    fn init_items(&self, out: &mut String, items: &[InitItem], indent: usize) {
        let pad = "  ".repeat(indent);
        for item in items {
            match item {
                InitItem::Assign(s, e) => {
                    if !self.m.states[*s].removed {
                        out.push_str(&format!(
                            "{pad}{} = {}\n",
                            self.m.states[*s].name,
                            self.expr(e)
                        ));
                    }
                }
                InitItem::Choose(binder, _, d, inner) => {
                    out.push_str(&format!("{pad}choose {binder} in {} {{\n", self.guarded(d)));
                    self.init_items(out, inner, indent + 1);
                    out.push_str(&format!("{pad}}}\n"));
                }
            }
        }
    }

    // ----- declaration groups -----

    fn types(&self, out: &mut String) {
        for e in self.m.enums.iter().filter(|e| !e.removed) {
            out.push_str(&format!("{}type {} {{\n", self.pubp(e.public), e.name));
            for c in &e.ctors {
                out.push_str(&format!("  {c}\n"));
            }
            out.push_str("}\n\n");
        }
        for r in self.m.records.iter().filter(|r| !r.removed) {
            let fields = r
                .fields
                .iter()
                .map(|(n, t)| format!("{n}: {}", self.ty(t)))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!(
                "{}type {} {{\n  {}({fields})\n}}\n\n",
                self.pubp(r.public),
                r.name,
                r.ctor
            ));
        }
    }

    fn params(&self, out: &mut String) {
        for p in self.m.params.iter().filter(|p| !p.removed) {
            out.push_str(&format!("param {}: {}\n", p.name, self.ty(&p.ty)));
        }
        if self.m.params.iter().any(|p| !p.removed) {
            out.push('\n');
        }
    }

    fn consts(&self, out: &mut String) {
        for c in self.m.consts.iter().filter(|c| !c.removed) {
            out.push_str(&format!(
                "{}const {} = {}\n\n",
                self.pubp(c.public),
                c.name,
                self.expr(&c.value)
            ));
        }
    }

    fn fns(&self, out: &mut String, stateful: bool) {
        for f in self.m.fns.iter().filter(|f| !f.removed) {
            if f.reads_state(self.m) != stateful {
                continue;
            }
            let vars: &[(String, Ty)] = match &f.poly {
                Some(p) if !p.generic => &p.vars,
                _ => &[],
            };
            let params = f
                .params
                .iter()
                .map(|(n, t)| format!("{n}: {}", self.ty(&t.subst(vars))))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!(
                "{}fn {}({params}) -> {} {{\n  {}\n}}\n\n",
                self.pubp(f.public),
                f.name,
                self.ty(&f.ret.subst(vars)),
                self.expr(&f.body)
            ));
        }
    }

    /// Derived values, state-reading fns, state and `init`.
    fn state_part(&self, out: &mut String) {
        for d in self.m.deriveds.iter().filter(|d| !d.removed) {
            out.push_str(&format!("derived {} = {}\n", d.name, self.expr(&d.value)));
        }
        if self.m.deriveds.iter().any(|d| !d.removed) {
            out.push('\n');
        }
        self.fns(out, true);
        for s in self.m.states.iter().filter(|s| !s.removed) {
            match s.key {
                Some(k) => out.push_str(&format!(
                    "{}state {}[{}]: {}\n",
                    self.pubp(s.public),
                    s.name,
                    if self.m.explicit_sets {
                        let e = &self.m.enums[k];
                        format!(
                            "{{{}}}",
                            e.ctors
                                .iter()
                                .map(|c| self.lib_name(c))
                                .collect::<Vec<_>>()
                                .join(", ")
                        )
                    } else {
                        self.m.enums[k].name.clone()
                    },
                    self.ty(&s.ty)
                )),
                None => out.push_str(&format!(
                    "{}state {}: {}\n",
                    self.pubp(s.public),
                    s.name,
                    self.ty(&s.ty)
                )),
            }
        }
        out.push_str("\ninit {\n");
        self.init_items(out, &self.m.init, 1);
        out.push_str("}\n\n");
    }

    fn actions(&self, out: &mut String) {
        for a in self.m.actions.iter().filter(|a| !a.removed) {
            let params = if a.params.is_empty() {
                String::new()
            } else {
                format!(
                    "({})",
                    a.params
                        .iter()
                        .map(|(n, t)| format!("{n}: {}", self.ty(t)))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            out.push_str(&format!(
                "{}{}action {}{params} {{\n",
                self.pubp(a.public),
                if a.env { "env " } else { "" },
                a.name
            ));
            self.stmts(out, &a.body, 1);
            out.push_str("}\n\n");
        }
    }

    fn step(&self, out: &mut String, prefix: Option<&str>) {
        let alts: Vec<String> = self
            .m
            .step
            .iter()
            .filter(|alt| match alt {
                StepAlt::Call(a) => !self.m.actions[*a].removed,
                StepAlt::Stutter => true,
            })
            .map(|alt| match alt {
                StepAlt::Stutter => "next {}".to_string(),
                StepAlt::Call(a) => {
                    let action = &self.m.actions[*a];
                    let name = match prefix {
                        Some(q) => format!("{q}.{}", action.name),
                        None => action.name.clone(),
                    };
                    if action.params.is_empty() {
                        name
                    } else {
                        let binders = action
                            .params
                            .iter()
                            .zip(&action.domains)
                            .map(|((n, _), d)| format!("{n} in {}", self.guarded(d)))
                            .collect::<Vec<_>>()
                            .join(", ");
                        let args = action
                            .params
                            .iter()
                            .map(|(n, _)| n.as_str())
                            .collect::<Vec<_>>()
                            .join(", ");
                        format!("choose {binders} {{ {name}({args}) }}")
                    }
                }
            })
            .collect();
        match alts.len() {
            0 => out.push_str("step { next {} }\n\n"),
            1 => out.push_str(&format!("step {{ {} }}\n\n", alts[0])),
            _ => {
                out.push_str("step {\n  choose {\n");
                for alt in alts {
                    out.push_str(&format!("    {alt}\n"));
                }
                out.push_str("  }\n}\n\n");
            }
        }
    }

    fn props(&self, out: &mut String) {
        for p in self.m.props.iter().filter(|p| !p.removed) {
            let body = self.expr(&p.body);
            let text = match &p.kind {
                PropKind::Invariant => format!("invariant {} {{ {body} }}", p.name),
                PropKind::Reach => format!("reach {} {{ {body} }}", p.name),
                PropKind::Always => format!("temporal {} {{ always {{ {body} }} }}", p.name),
                PropKind::Eventually => {
                    format!("temporal {} {{ eventually {{ {body} }} }}", p.name)
                }
                PropKind::LeadsTo(q) => format!(
                    "temporal {} {{ always {{ {} => eventually {{ {} }} }} }}",
                    p.name,
                    self.atom(&p.body),
                    self.expr(q)
                ),
                PropKind::EventuallyAlways => format!(
                    "temporal {} {{ eventually {{ always {{ {body} }} }} }}",
                    p.name
                ),
            };
            out.push_str(&text);
            out.push_str("\n\n");
        }
    }

    fn scenarios(&self, out: &mut String, qualifier: Option<&str>) {
        for s in self.m.scenarios.iter().filter(|s| !s.removed) {
            out.push_str(&format!("scenario {} {{\n", s.name));
            for (p, v) in self.m.params.iter().zip(&s.values) {
                if p.removed {
                    continue;
                }
                let name = match qualifier {
                    Some(q) => format!("{q}.{}", p.name),
                    None => p.name.clone(),
                };
                out.push_str(&format!("  {name} = {}\n", self.expr(v)));
            }
            out.push_str("}\n\n");
        }
    }

    fn specs(&self, out: &mut String, action_prefix: Option<&str>, refines: Option<&str>) {
        for spec in self.m.specs.iter().filter(|s| !s.removed) {
            let mut lines = Vec::new();
            for (a, strong) in &spec.fair {
                if self.m.actions[*a].removed {
                    continue;
                }
                let name = match action_prefix {
                    Some(q) => format!("{q}.{}", self.m.actions[*a].name),
                    None => self.m.actions[*a].name.clone(),
                };
                lines.push(format!(
                    "{}fair {name}",
                    if *strong { "strong " } else { "" }
                ));
            }
            if spec.allow_deadlock {
                lines.push("allow Deadlock".into());
            }
            for (outcome, props) in &spec.expects {
                let names: Vec<_> = props
                    .iter()
                    .filter(|p| !self.m.props[**p].removed)
                    .map(|p| self.m.props[*p].name.clone())
                    .collect();
                if !names.is_empty() {
                    lines.push(format!("expect {outcome} for {}", names.join(", ")));
                }
            }
            let runs: Vec<_> = spec
                .runs
                .iter()
                .filter(|s| !self.m.scenarios[**s].removed)
                .map(|s| self.m.scenarios[*s].name.clone())
                .collect();
            if !runs.is_empty() {
                lines.push(format!("run {}", runs.join(", ")));
            }
            if let Some(target) = refines {
                lines.push(format!("refines {target}"));
            }
            if lines.is_empty() {
                out.push_str(&format!("spec {} {{}}\n\n", spec.name));
            } else {
                out.push_str(&format!("spec {} {{\n", spec.name));
                for line in lines {
                    out.push_str(&format!("  {line}\n"));
                }
                out.push_str("}\n\n");
            }
        }
    }

    /// Names of `lib.tal` for a selective `use`: everything, or only the
    /// types and constructors (the qualified layout reads the rest as `lib.x`).
    fn lib_names(&self, types_only: bool) -> Vec<String> {
        let m = self.m;
        let mut names = Vec::new();
        for e in m.enums.iter().filter(|e| !e.removed) {
            names.push(e.name.clone());
            names.extend(e.ctors.iter().cloned());
        }
        for r in m.records.iter().filter(|r| !r.removed) {
            names.push(r.name.clone());
            if r.ctor != r.name {
                names.push(r.ctor.clone());
            }
        }
        if !types_only {
            names.extend(
                m.consts
                    .iter()
                    .filter(|c| !c.removed)
                    .map(|c| c.name.clone()),
            );
            names.extend(
                m.fns
                    .iter()
                    .filter(|f| !f.removed && !f.reads_state(m))
                    .map(|f| f.name.clone()),
            );
        }
        names
    }

    fn inst_args(&self) -> String {
        self.m
            .params
            .iter()
            .filter(|p| !p.removed)
            .map(|p| format!("{0} = {0}", p.name))
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn maps(&self, out: &mut String) {
        out.push_str(&format!(
            "inst {TARGET} = abs({}) maps {{\n",
            self.inst_args()
        ));
        for s in self.m.states.iter().filter(|s| !s.removed) {
            out.push_str(&format!("  {0} = {0}\n", s.name));
        }
        out.push_str("}\n\n");
    }
}

fn binop(op: BinOp) -> &'static str {
    match op {
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::Implies => "=>",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::In => "in",
        BinOp::NotIn => "notin",
        BinOp::Subseteq => "subseteq",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Mod => "%",
        BinOp::Union => "union",
        BinOp::Intersect => "intersect",
    }
}

fn lib_name(lib: Lib, prefixed: bool) -> &'static str {
    match (lib, prefixed) {
        (Lib::Min, _) => "min",
        (Lib::Max, _) => "max",
        (Lib::SetIsEmpty, true) => "set.is_empty",
        (Lib::SetIsEmpty, false) => "is_empty",
        (Lib::SetInsert, true) => "set.insert",
        (Lib::SetInsert, false) => "insert",
        (Lib::SetRemove, true) => "set.remove",
        (Lib::SetRemove, false) => "remove",
        (Lib::ListContains, true) => "list.contains",
        (Lib::ListContains, false) => "contains",
        (Lib::MapKeys, true) => "map.keys",
        (Lib::MapKeys, false) => "keys",
        (Lib::ListToSet, true) => "list.to_set",
        (Lib::ListToSet, false) => "to_set",
        (Lib::SetToList, true) => "set.to_list",
        (Lib::SetToList, false) => "to_list",
    }
}

fn use_star(module: &str) -> String {
    format!("use {module} *\n")
}

fn use_names(module: &str, names: &[String]) -> String {
    if names.is_empty() {
        format!("use {module}\n")
    } else {
        format!("use {module} {{ {} }}\n", names.join(", "))
    }
}

fn file(path: &str, text: String) -> SourceFile {
    SourceFile {
        path: path.to_string(),
        text: text.trim_end().to_string() + "\n",
    }
}

/// The model's files under `layout`; the entry `main.tal` comes first.
pub fn render(m: &Model, layout: Layout) -> Vec<SourceFile> {
    /// The shared library: types, constants and pure fns.
    fn library(ctx: &Ctx<'_>, out: &mut String) {
        ctx.types(out);
        ctx.consts(out);
        ctx.fns(out, false);
    }
    /// Everything after the library.
    fn rest(ctx: &Ctx<'_>, out: &mut String) {
        ctx.params(out);
        ctx.state_part(out);
        ctx.actions(out);
        ctx.step(out, None);
        ctx.props(out);
        ctx.scenarios(out, None);
        ctx.specs(out, None, None);
    }
    let plain = Ctx::new(m);
    let mut files = Vec::new();
    match layout {
        Layout::Single => {
            let mut out = String::new();
            library(&plain, &mut out);
            rest(&plain, &mut out);
            files.push(file("main.tal", out));
        }
        Layout::SplitStar | Layout::SplitNames | Layout::SplitQualified => {
            let mut lib = String::new();
            library(&plain, &mut lib);
            let mut out = match layout {
                Layout::SplitStar => use_star(LIB),
                Layout::SplitNames => use_names(LIB, &plain.lib_names(false)),
                _ => use_names(LIB, &plain.lib_names(true)),
            };
            out.push('\n');
            let ctx = if layout == Layout::SplitQualified {
                Ctx {
                    lib: Some(LIB),
                    ..plain
                }
            } else {
                plain
            };
            rest(&ctx, &mut out);
            files.push(file("main.tal", out));
            files.push(file("lib.tal", lib));
        }
        Layout::TypeModule => {
            let mut types = String::new();
            plain.types(&mut types);
            let mut out = use_star("types");
            out.push('\n');
            plain.consts(&mut out);
            plain.fns(&mut out, false);
            rest(&plain, &mut out);
            files.push(file("main.tal", out));
            files.push(file("types.tal", types));
        }
        Layout::Split3 => {
            let mut types = String::new();
            plain.types(&mut types);
            let mut defs = use_star("types");
            defs.push('\n');
            plain.consts(&mut defs);
            plain.fns(&mut defs, false);
            let mut out = use_star("types") + &use_star("defs");
            out.push('\n');
            rest(&plain, &mut out);
            files.push(file("main.tal", out));
            files.push(file("types.tal", types));
            files.push(file("defs.tal", defs));
        }
        Layout::StateModule => {
            let mut lib = String::new();
            library(&plain, &mut lib);
            let mut machine = use_star(LIB);
            machine.push('\n');
            plain.params(&mut machine);
            plain.state_part(&mut machine);
            let mut out = use_star(LIB) + &use_star("machine");
            out.push('\n');
            plain.actions(&mut out);
            plain.step(&mut out, None);
            plain.props(&mut out);
            plain.scenarios(&mut out, Some("machine"));
            plain.specs(&mut out, None, None);
            files.push(file("main.tal", out));
            files.push(file("lib.tal", lib));
            files.push(file("machine.tal", machine));
        }
        Layout::InstPlain => {
            let mut lib = String::new();
            library(&plain, &mut lib);
            let module = Ctx {
                force_pub: true,
                ..plain
            };
            let mut machine = use_star(LIB);
            machine.push('\n');
            module.params(&mut machine);
            module.state_part(&mut machine);
            module.actions(&mut machine);
            let outside = Ctx {
                inst: Some(INSTANCE),
                inline_derived: true,
                ..plain
            };
            let mut out = use_star(LIB) + "use machine\n\n";
            outside.params(&mut out);
            out.push_str(&format!(
                "inst {INSTANCE} = machine({})\n\n",
                plain.inst_args()
            ));
            outside.step(&mut out, Some(INSTANCE));
            outside.props(&mut out);
            outside.scenarios(&mut out, None);
            outside.specs(&mut out, Some(INSTANCE), None);
            files.push(file("main.tal", out));
            files.push(file("lib.tal", lib));
            files.push(file("machine.tal", machine));
        }
        Layout::InstMaps | Layout::InstMapsOwnTypes => {
            let own = layout == Layout::InstMapsOwnTypes;
            let module = Ctx {
                force_pub: true,
                ..plain
            };
            let mut abs = String::new();
            if own {
                library(&module, &mut abs);
            } else {
                abs.push_str(&use_star(LIB));
                abs.push('\n');
            }
            module.params(&mut abs);
            module.state_part(&mut abs);
            module.actions(&mut abs);
            module.step(&mut abs, None);
            abs.push_str("spec main {}\n");
            let mut out = if own {
                use_names("abs", &plain.lib_names(false))
            } else {
                use_star(LIB) + "use abs\n"
            };
            out.push('\n');
            plain.params(&mut out);
            plain.state_part(&mut out);
            plain.actions(&mut out);
            plain.step(&mut out, None);
            plain.props(&mut out);
            plain.maps(&mut out);
            plain.scenarios(&mut out, None);
            plain.specs(&mut out, None, Some(TARGET));
            files.push(file("main.tal", out));
            files.push(file("abs.tal", abs));
            if !own {
                let mut lib = String::new();
                library(&plain, &mut lib);
                files.push(file("lib.tal", lib));
            }
        }
    }
    files
}

// ----- lexer for text rewrites of repository models -----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Ident,
    Number,
    String,
    Comment,
    Space,
    Punct,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub text: String,
}

const PUNCTUATION: [&str; 16] = [
    "|->", "<=>", "..", "=>", "==", "!=", "<=", ">=", "&&", "||", "??", "->", "::", "++", "--",
    "**",
];

pub fn lex(text: &str) -> Vec<Token> {
    let chars: Vec<char> = text.chars().collect();
    let mut tokens = Vec::new();
    let mut i = 0;
    let comment: Vec<char> = LINE_COMMENT.chars().collect();
    while i < chars.len() {
        let start = i;
        let c = chars[i];
        let kind = if chars[i..].starts_with(&comment) {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            TokenKind::Comment
        } else if c.is_whitespace() {
            while i < chars.len() && chars[i].is_whitespace() {
                i += 1;
            }
            TokenKind::Space
        } else if c.is_ascii_alphabetic() || c == '_' {
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            TokenKind::Ident
        } else if c.is_ascii_digit() {
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            TokenKind::Number
        } else if c == '"' {
            i += 1;
            while i < chars.len() && chars[i] != '"' && chars[i] != '\n' {
                if chars[i] == '\\' {
                    i += 1;
                }
                i += 1;
            }
            i = (i + 1).min(chars.len());
            TokenKind::String
        } else {
            let rest: String = chars[i..chars.len().min(i + 3)].iter().collect();
            let width = PUNCTUATION
                .iter()
                .find(|p| rest.starts_with(**p))
                .map_or(1, |p| p.chars().count());
            i += width;
            TokenKind::Punct
        };
        tokens.push(Token {
            kind,
            text: chars[start..i].iter().collect(),
        });
    }
    tokens
}

/// Library namespaces and member names that a text rename must not touch.
pub const RESERVED: &[&str] = &[
    "set",
    "list",
    "map",
    "int",
    "option",
    "size",
    "keys",
    "subsets",
    "value",
    "talia",
    "functions",
    "bits",
    "bags",
    "dyadic",
    "graphs",
    "relation",
    "channel",
];

/// Renames an identifier, keeping its case style.
pub fn renamed(name: &str) -> String {
    if name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
        format!("{name}Rn")
    } else {
        format!("{name}_rn")
    }
}

/// Undoes `renamed` on a reported name.
pub fn unrenamed(name: &str) -> String {
    name.split('.')
        .map(|part| {
            part.strip_suffix("_rn")
                .or_else(|| part.strip_suffix("Rn"))
                .unwrap_or(part)
                .to_string()
        })
        .collect::<Vec<_>>()
        .join(".")
}

/// A `use` line for text rewrites of repository models.
pub fn use_all_line(module: &str) -> String {
    use_star(module)
}

// ----- crash-fuzz vocabulary -----

pub const VOCABULARY: &[&str] = &[
    "type",
    "param",
    "const",
    "derived",
    "state",
    "fn",
    "action",
    "update",
    "init",
    "step",
    "invariant",
    "reach",
    "temporal",
    "scenario",
    "spec",
    "use",
    "inst",
    "maps",
    "pub",
    "env",
    "require",
    "assert",
    "let",
    "next",
    "choose",
    "when",
    "else",
    "if",
    "case",
    "all",
    "any",
    "in",
    "notin",
    "subseteq",
    "union",
    "intersect",
    "for",
    "pick",
    "enabled",
    "always",
    "eventually",
    "fair",
    "strong",
    "on",
    "allow",
    "expect",
    "run",
    "refines",
    "symmetric",
    "requires",
    "decreases",
    "True",
    "False",
    "Some",
    "None",
    "Holds",
    "Counterexample",
    "Witness",
    "Deadlock",
    "Unreachable",
    "Stuttering",
    "Int",
    "Bool",
    "String",
    "Set",
    "List",
    "Map",
    "Option",
    "set",
    "list",
    "map",
    "size",
    "x",
    "y",
    "v0",
    "f0",
    "Kind0",
    "A0",
    "B0",
    "Rec0",
    "fld0",
    "lib",
    "0",
    "1",
    "2",
    "-1",
    "99999999999999999999999",
    "\"s\"",
    "{",
    "}",
    "(",
    ")",
    "[",
    "]",
    ",",
    ":",
    ".",
    "..",
    "|",
    "|->",
    "->",
    "=",
    "==",
    "!=",
    "<",
    "<=",
    ">",
    ">=",
    "+",
    "-",
    "*",
    "%",
    "!",
    "&&",
    "||",
    "=>",
    "<=>",
    "??",
    "?",
    "'",
    "_",
    "\n",
];

// ----- declaration boundaries and library names for text rewrites -----

/// Tokens that start a top-level declaration at the start of a line.
pub const DECLARATION_KEYWORDS: &[&str] = &[
    "type",
    "param",
    "const",
    "derived",
    "state",
    "fn",
    "action",
    "update",
    "init",
    "step",
    "invariant",
    "reach",
    "temporal",
    "scenario",
    "spec",
    "use",
    "inst",
    "pub",
    "env",
    "assume",
    "branch",
];

/// Keywords, including contextual ones (`strong`, `fair`, `on`, ...): a text
/// rename never touches them, even when a model uses one as a name.
pub const KEYWORDS: &[&str] = &[
    "type",
    "param",
    "const",
    "derived",
    "state",
    "fn",
    "action",
    "update",
    "init",
    "step",
    "invariant",
    "reach",
    "temporal",
    "scenario",
    "spec",
    "use",
    "inst",
    "maps",
    "pub",
    "env",
    "require",
    "assert",
    "let",
    "next",
    "choose",
    "when",
    "else",
    "if",
    "case",
    "all",
    "any",
    "in",
    "notin",
    "subseteq",
    "union",
    "intersect",
    "minus",
    "for",
    "pick",
    "enabled",
    "always",
    "eventually",
    "fair",
    "strong",
    "on",
    "allow",
    "expect",
    "run",
    "refines",
    "symmetric",
    "requires",
    "decreases",
    "as",
    "assume",
    "branch",
    "True",
    "False",
    "Holds",
    "Counterexample",
    "Witness",
    "Deadlock",
    "Unreachable",
    "Stuttering",
];

/// Library namespaces: a name after `namespace.` is a library member.
pub const LIBRARY_NAMESPACES: &[&str] = &[
    "set",
    "list",
    "map",
    "int",
    "option",
    "functions",
    "bits",
    "bags",
    "dyadic",
    "graphs",
    "relation",
    "talia",
];

/// Library functions callable without a prefix; a text rename leaves them alone.
pub const LIBRARY_FUNCTIONS: &[&str] = &[
    "min",
    "max",
    "of",
    "empty",
    "insert",
    "remove",
    "contains",
    "is_empty",
    "union",
    "intersect",
    "difference",
    "is_subset",
    "filter",
    "map",
    "size",
    "subsets",
    "pick",
    "to_list",
    "from_keys",
    "keys",
    "append",
    "concat",
    "first",
    "rest",
    "length",
    "is_prefix",
    "is_strict_prefix",
    "remove_at",
    "remove_all",
    "longest_common_prefix",
    "to_set",
    "index_of",
    "rotate",
    "rotations",
    "lex_leq",
    "permutations",
    "bounded",
    "unwrap_or",
    "has_value",
    "range",
    "mod",
    "value",
    "sum",
    "inverse",
    "fold_set",
    "fold_list",
];
