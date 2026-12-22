use serde_json::{Value, json};
use std::{fs, path::Path};
use talia::ast::{Block, Decl, DeclKind, Expr, ExprKind as K, Pattern, Stmt, StmtKind};
use talia::ast::{Param, TypeSyntax, Update};
use talia::backend::{self, CompileOptions, EmitterFacts, TlaPasses, core::ValueType};
use talia::{check, modules, parser};

fn expr(e: &Expr) -> Value {
    let (kind, mut extra, children): (&str, Value, Vec<&Expr>) = match &e.kind {
        K::Int(v) => ("int", json!({"v": v}), vec![]),
        K::Bool(v) => ("bool", json!({"v": v}), vec![]),
        K::String(v) => ("str", json!({"v": v}), vec![]),
        K::Name(v) => ("name", json!({"v": v}), vec![]),
        K::Prime(v) => ("prime", json!({"v": v}), vec![]),
        K::Parenthesized(x) => ("paren", json!({}), vec![x]),
        K::After(x) => ("after", json!({}), vec![x]),
        K::Unary(op, x) => ("unary", json!({"op": op}), vec![x]),
        K::Binary(op, a, b) => ("binary", json!({"op": op}), vec![a, b]),
        K::Call(f, args) => (
            "call",
            json!({}),
            std::iter::once(&**f).chain(args).collect(),
        ),
        K::Tuple(values) => ("tuple", json!({}), values.iter().collect()),
        K::Record {
            constructor,
            copy,
            fields,
        } => (
            "record",
            json!({"v": constructor, "copy": copy.is_some(),
                "fields": fields.iter().map(|f| &f.0).collect::<Vec<_>>()}),
            copy.iter()
                .map(|x| &**x)
                .chain(fields.iter().map(|f| &f.1))
                .collect(),
        ),
        K::Member(x, name) => ("member", json!({"v": name}), vec![x]),
        K::Position(x, at) => ("pos", json!({"v": at}), vec![x]),
        K::Index(a, b) => ("index", json!({}), vec![a, b]),
        K::Slice(x, a, b) => (
            "slice",
            json!({}),
            std::iter::once(&**x)
                .chain(a.iter().map(|v| &**v))
                .chain(b.iter().map(|v| &**v))
                .collect(),
        ),
        K::MapLiteral { spread, entries } => (
            "maplit",
            json!({"spread": spread.is_some()}),
            spread
                .iter()
                .map(|x| &**x)
                .chain(entries.iter().flat_map(|(k, v)| [k, v]))
                .collect(),
        ),
        K::Map { binders, value } => ("map", binder_parts(binders, Some(value), None), vec![]),
        K::SetFilter { binders, predicate } => (
            "setfilter",
            binder_parts(binders, Some(predicate), None),
            vec![],
        ),
        K::ListFilter { binders, predicate } => (
            "listfilter",
            binder_parts(binders, Some(predicate), None),
            vec![],
        ),
        K::SetMap {
            binders,
            value,
            predicate,
        } => (
            "setmap",
            binder_parts(binders, predicate.as_deref(), Some(value)),
            vec![],
        ),
        K::ListMap {
            binders,
            value,
            predicate,
        } => (
            "listmap",
            binder_parts(binders, predicate.as_deref(), Some(value)),
            vec![],
        ),
        K::Quant {
            universal,
            binder,
            domain,
            value,
            temporal,
            ..
        } => (
            "quant",
            json!({"universal": universal, "temporal": temporal,
                "binders": [{"name": binder, "domain": expr(domain)}], "body": block(value)}),
            vec![],
        ),
        K::Lambda(params, _, body) => (
            "lambda",
            json!({"params": params.iter().map(param).collect::<Vec<_>>(), "body": block(body)}),
            vec![],
        ),
        K::Case(value, arms) => (
            "case",
            json!({"arms": arms.iter().map(|(p, b)| json!({"pattern": pattern(p), "body": block(b)}))
                .collect::<Vec<_>>()}),
            vec![value],
        ),
        K::Temporal(op, body) => ("temporal", json!({"op": op, "body": block(body)}), vec![]),
        K::Unreachable(v) => ("unreachable", json!({"v": v}), vec![]),
    };
    extra["k"] = json!(kind);
    extra["s"] = json!(e.span.start);
    extra["e"] = json!(e.span.end);
    extra["g"] = json!(e.span.node.is_some());
    extra["c"] = Value::Array(children.into_iter().map(expr).collect());
    extra
}

fn binder_parts(
    binders: &[talia::ast::Binder],
    body: Option<&Block>,
    value: Option<&Expr>,
) -> Value {
    json!({
        "binders": binders.iter().map(|b| json!({"name": b.name, "domain": expr(&b.domain)}))
            .collect::<Vec<_>>(),
        "body": body.map(block),
        "value": value.map(expr),
    })
}

fn pattern(p: &Pattern) -> Value {
    match p {
        Pattern::Name(name) => json!({"name": name}),
        Pattern::Tuple(parts) => json!({"tuple": parts.iter().map(pattern).collect::<Vec<_>>()}),
        Pattern::Constructor { name, fields, .. } => {
            json!({"constructor": name, "fields": fields.iter().map(|f| &f.name).collect::<Vec<_>>()})
        }
    }
}

fn block(b: &Block) -> Value {
    json!({
        "s": b.span.start, "e": b.span.end,
        "bindings": b.bindings.iter().map(|(n, v)| json!({"name": n, "value": expr(v)}))
            .collect::<Vec<_>>(),
        "value": expr(&b.value),
    })
}

fn type_syntax(t: &TypeSyntax) -> Value {
    json!({
        "name": t.name, "s": t.span.start, "e": t.span.end,
        "args": t.args.iter().map(type_syntax).collect::<Vec<_>>(),
        "range": t.range.as_ref().map(|r| [expr(&r.0), expr(&r.1)]),
    })
}

fn param(p: &Param) -> Value {
    json!({"name": p.name, "type": p.annotation.as_ref().map(type_syntax)})
}

fn update(u: &Update) -> Value {
    json!({"target": expr(&u.target), "value": expr(&u.value), "guard": u.guard.as_ref().map(expr),
        "uniform": u.uniform, "primed": u.primed, "s": u.span.start, "e": u.span.end})
}

fn stmts(list: &[Stmt]) -> Value {
    Value::Array(list.iter().map(stmt).collect())
}

fn stmt(s: &Stmt) -> Value {
    let mut out = match &s.kind {
        StmtKind::Require(e) => json!({"k": "require", "value": expr(e)}),
        StmtKind::Assert {
            name, condition, ..
        } => {
            json!({"k": "assert", "name": name, "body": block(condition)})
        }
        StmtKind::Let(name, e) => json!({"k": "let", "name": name, "value": expr(e)}),
        StmtKind::Next(next) => json!({"k": "next",
            "updates": next.updates.iter().map(update).collect::<Vec<_>>()}),
        StmtKind::Init(u) => json!({"k": "init", "update": update(u)}),
        StmtKind::Write(u) => json!({"k": "write", "update": update(u)}),
        StmtKind::Choose { binder, body } => json!({"k": "choose",
            "binder": binder.as_ref().map(|(n, _, d, _)| json!({"name": n, "domain": expr(d)})),
            "body": stmts(body)}),
        StmtKind::Inline(body) => json!({"k": "inline", "body": stmts(body)}),
        StmtKind::Invoke(e) => json!({"k": "invoke", "value": expr(e)}),
    };
    out["s"] = json!(s.span.start);
    out["e"] = json!(s.span.end);
    out
}

fn decl(d: &Decl) -> Value {
    let params = |list: &[Param]| list.iter().map(param).collect::<Vec<_>>();
    let mut out = match &d.kind {
        DeclKind::Enum(variants) => json!({"k": "enum", "variants": variants}),
        DeclKind::Record { fields, .. } => json!({"k": "record", "fields": params(fields)}),
        DeclKind::Message(constructors) => json!({"k": "message", "constructors":
            constructors.iter().map(|c| json!({"name": c.name, "fields": params(&c.fields)}))
                .collect::<Vec<_>>()}),
        DeclKind::Param(t) => json!({"k": "param", "type": t.as_ref().map(type_syntax)}),
        DeclKind::Const(e, t) => {
            json!({"k": "const", "value": expr(e), "type": t.as_ref().map(type_syntax)})
        }
        DeclKind::Derived(e) => json!({"k": "derived", "value": expr(e)}),
        DeclKind::State { domain, annotation } => json!({"k": "state",
            "domain": domain.as_ref().map(expr), "type": annotation.as_ref().map(type_syntax)}),
        DeclKind::Init(body) => json!({"k": "init", "body": stmts(body)}),
        DeclKind::Fn(f) => json!({"k": "fn", "params": params(&f.parameters),
            "result": f.result.as_ref().map(type_syntax), "requires": f.requires.as_ref().map(expr),
            "body": block(&f.body)}),
        DeclKind::Action(p, body) => {
            json!({"k": "action", "params": params(p), "body": stmts(body)})
        }
        DeclKind::Update(p, body) => {
            json!({"k": "update", "params": params(p), "body": stmts(body)})
        }
        DeclKind::Branch(p, body) => {
            json!({"k": "branch", "params": params(p), "body": stmts(body)})
        }
        DeclKind::Step(body) => json!({"k": "step", "body": stmts(body)}),
        DeclKind::Property(kind, body) => {
            json!({"k": "property", "kind": kind, "body": block(body)})
        }
        DeclKind::Assume(body) => json!({"k": "assume", "body": block(body)}),
        DeclKind::Spec { .. } => json!({"k": "spec"}),
        DeclKind::Scenario { values, .. } => json!({"k": "scenario",
            "values": values.iter().map(|(n, v)| json!({"name": n, "value": expr(v)}))
                .collect::<Vec<_>>()}),
    };
    out["name"] = json!(d.name);
    out["s"] = json!(d.span.start);
    out["e"] = json!(d.span.end);
    out
}

fn type_name(model: &backend::core::Model, ty: &ValueType) -> String {
    match ty {
        ValueType::Variable(v) => format!("?{v}"),
        ValueType::Int => "Int".into(),
        ValueType::Bool => "Bool".into(),
        ValueType::String => "String".into(),
        ValueType::Enum(s) => format!("Enum({})", model.symbol(*s).source_name),
        ValueType::Record(s) => format!("Record({})", model.symbol(*s).source_name),
        ValueType::Set(t) => format!("Set({})", type_name(model, t)),
        ValueType::List(t) => format!("List({})", type_name(model, t)),
        ValueType::Map(k, v) => format!("Map({}, {})", type_name(model, k), type_name(model, v)),
        ValueType::Tuple(ts) => format!(
            "Tuple({})",
            ts.iter()
                .map(|t| type_name(model, t))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ValueType::Function(..) => "Function".into(),
    }
}

fn load(entry: &Path) -> Result<(modules::Project, check::Checked), String> {
    let provider = modules::DiskProvider::new(entry)?;
    let project = modules::load(&provider, provider.entry()).map_err(|e| e.to_string())?;
    let checked = check::check_with_names(project.declarations.clone(), project.names.clone())
        .map_err(|e| e.to_string())?;
    Ok((project, checked))
}

fn instance(i: &parser::Instance) -> Value {
    json!({
        "name": i.name, "module": i.module, "mapped": i.mapped, "s": i.span.start, "e": i.span.end,
        "index": i.index.as_ref().map(|(n, d)| json!({"name": n, "domain": expr(d)})),
        "arguments": i.arguments.iter().map(|(n, v)| json!({"name": n, "value": expr(v)}))
            .collect::<Vec<_>>(),
        "mappings": i.mappings.iter().map(|(n, v)| json!({"name": n, "value": expr(v)}))
            .collect::<Vec<_>>(),
    })
}

fn sites(entry: &Path) -> Result<Value, String> {
    let (project, checked) = load(entry)?;
    let compilation = backend::compile(&checked, "Model").map_err(|e| e.to_string())?;
    let model = &compilation.source;
    let mut files = vec![];
    for source in project.sources.iter().filter(|s| !s.builtin) {
        let module = parser::parse_module(&source.name, &source.text).map_err(|e| e.to_string())?;
        let mut types = std::collections::BTreeMap::new();
        for e in &model.expressions {
            if e.origin.file == source.name && e.origin.node.is_none() {
                types
                    .entry(format!("{}:{}", e.origin.start, e.origin.end))
                    .or_insert_with(|| type_name(model, &e.ty));
            }
        }
        files.push(json!({
            "name": source.name,
            "path": source.watch_path,
            "entry": source.name == project.entry,
            "declarations": module.declarations.iter().map(decl).collect::<Vec<_>>(),
            "instances": module.instances.iter().map(instance).collect::<Vec<_>>(),
            "types": types,
        }));
    }
    Ok(json!({
        "entry": project.entry,
        "files": files,
        "enums": checked.enums,
        "states": model.states.iter().map(|s| json!({"name": model.symbol(*s).source_name,
            "file": model.symbol(*s).origin.file,
            "type": model.symbol(*s).ty.as_ref().map(|t| type_name(model, t)),
            "fixed": model.fixed_domains.iter().any(|(f, _)| f == s)})).collect::<Vec<_>>(),
    }))
}

fn write_build(directory: &Path, build: &talia::artifact::Build) -> std::io::Result<()> {
    fs::create_dir_all(directory)?;
    fs::write(
        directory.join(format!("{}.tla", build.module)),
        &build.source,
    )?;
    for (name, source) in &build.modules {
        fs::write(directory.join(format!("{name}.tla")), source)?;
    }
    for job in &build.jobs {
        fs::write(directory.join(format!("{}.cfg", job.name)), &job.config)?;
    }
    Ok(())
}

fn compile(
    checked: &check::Checked,
    passes: TlaPasses,
    strict_tla: bool,
) -> Result<talia::backend::Compilation, String> {
    let options = CompileOptions {
        tla_passes: passes,
        strict_tla,
        ..Default::default()
    };
    backend::compile_with_options(checked, "Model", options).map_err(|e| e.to_string())
}

fn emit_one(entry: &Path, out: &Path, strict_tla: bool) -> Result<Value, String> {
    let (_, checked) = load(entry)?;
    let no_proofs = TlaPasses::for_mode(EmitterFacts::NoProofs);
    let default = compile(&checked, TlaPasses::default(), strict_tla)?;
    let reference = compile(&checked, no_proofs, strict_tla)?;
    let (d, r) = (&default.artifacts, &reference.artifacts);
    write_build(&out.join("default"), d).map_err(|e| e.to_string())?;
    write_build(&out.join("reference"), r).map_err(|e| e.to_string())?;
    let same_configs = d.jobs.len() == r.jobs.len()
        && d.jobs
            .iter()
            .zip(&r.jobs)
            .all(|(a, b)| a.name == b.name && a.config == b.config);
    let mut meta = json!({
        "ok": true,
        "strict_tla": strict_tla,
        "same_text": d.source == r.source && d.modules == r.modules,
        "same_configs": same_configs,
        "jobs": d.jobs.iter().map(|j| json!({"name": j.name, "scenario": j.scenario,
            "spec": j.spec, "property": j.property, "kind": j.kind,
            "expected": format!("{:?}", j.expected), "operator": j.checked_operator}))
            .collect::<Vec<_>>(),
    });
    if !strict_tla {
        let strict = compile(&checked, no_proofs, true)?;
        let s = &strict.artifacts;
        write_build(&out.join("strict-reference"), s).map_err(|e| e.to_string())?;
        meta["same_strict_reference"] = json!(s.source == r.source && s.modules == r.modules);
        let mut unforced = r
            .unforced
            .iter()
            .map(|(kind, at)| format!("{kind:?} {}:{}:{}", at.file, at.line, at.column))
            .collect::<Vec<_>>();
        unforced.sort();
        unforced.dedup();
        meta["unforced"] = json!(unforced);
    }
    Ok(meta)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [mode, entry] if mode == "sites" => match sites(Path::new(entry)) {
            Ok(value) => println!("{value}"),
            Err(error) => {
                println!("{}", json!({"error": error}));
                std::process::exit(1);
            }
        },
        [mode, list, rest @ ..] if mode == "emit" && rest.len() <= 1 => {
            let strict_tla = match rest.first().map(String::as_str) {
                None | Some("on") => true,
                Some("off") => false,
                Some(other) => panic!("--strict-tla state must be on or off, not {other}"),
            };
            let list = fs::read_to_string(list).expect("read list");
            for line in list.lines().filter(|l| !l.trim().is_empty()) {
                let (entry, out) = line.split_once('\t').expect("ENTRY<tab>DIRECTORY");
                let out = Path::new(out);
                fs::create_dir_all(out).expect("create output directory");
                let result =
                    std::panic::catch_unwind(|| emit_one(Path::new(entry), out, strict_tla));
                let meta = match result {
                    Ok(Ok(meta)) => meta,
                    Ok(Err(error)) => json!({"ok": false, "error": error}),
                    Err(_) => json!({"ok": false, "panic": true, "error": "panic"}),
                };
                fs::write(out.join("meta.json"), meta.to_string()).expect("write meta.json");
            }
        }
        _ => {
            eprintln!("usage: mutant_texts sites ENTRY.tal | mutant_texts emit LIST [off|on]");
            std::process::exit(2);
        }
    }
}
