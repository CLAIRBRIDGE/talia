use super::*;

impl Emitter<'_> {
    pub(super) fn block(&mut self, b: &Block, outer: &Env) -> Result<String> {
        let mut env = outer.clone();
        let mut bindings = vec![];
        for (n, value) in &b.bindings {
            let expr = self.expr(value, &env)?;
            let local = self.fresh();
            bindings.push(format!("{local} == {expr}"));
            env.insert(n.clone(), local);
        }
        let value = self.expr(&b.value, &env)?;
        if bindings.is_empty() {
            Ok(value)
        } else {
            Ok(format!("(LET {} IN {value})", bindings.join(" ")))
        }
    }

    pub(super) fn apply(&mut self, f: &Expr, args: &[String], outer: &Env) -> Result<String> {
        if let ExprKind::Lambda(params, _, body) = &f.kind {
            if params.len() != args.len() {
                return Err(f.span.error("callback arity mismatch"));
            }
            let mut env = outer.clone();
            for (p, a) in params.iter().zip(args) {
                env.insert(p.name.clone(), format!("({a})"));
            }
            self.block(body, &env)
        } else if let ExprKind::Name(name) = &f.kind {
            if outer.contains_key(name) {
                return Err(f
                    .span
                    .error("higher-order functions are unsupported in legacy backend"));
            }
            let target = self
                .names
                .get(name)
                .ok_or_else(|| f.span.error("unknown callback"))?;
            if args.is_empty() {
                Ok(target.clone())
            } else {
                Ok(format!("{target}({})", args.join(", ")))
            }
        } else if crate::check::call_name(f).is_some_and(|name| name.starts_with("list.")) {
            Err(f.span.error("lists are unsupported in legacy backend"))
        } else {
            Err(f.span.error("expected a named helper or lambda callback"))
        }
    }

    pub(super) fn expr(&mut self, e: &Expr, env: &Env) -> Result<String> {
        Ok(match &e.kind {
            ExprKind::Int(n) => n.clone(),
            ExprKind::Bool(b) => if *b { "TRUE" } else { "FALSE" }.into(),
            ExprKind::String(s) => quote(s),
            ExprKind::Name(n) => {
                if let Some(v) = env.get(n) {
                    v.clone()
                } else if let Some(en) = self.model.constructors.get(n) {
                    quote(&format!("{en}.{n}"))
                } else if self.indices.get(n).is_some_and(|index| {
                    matches!(self.model.declarations[*index].kind, DeclKind::Fn(..))
                }) {
                    return Err(e
                        .span
                        .error("higher-order functions are unsupported in legacy backend"));
                } else {
                    self.names
                        .get(n)
                        .cloned()
                        .ok_or_else(|| e.span.error(format!("unknown name {n}")))?
                }
            }
            ExprKind::Unary(op, v) => format!(
                "({}{})",
                if op == "!" { "~" } else { "-" },
                self.expr(v, env)?
            ),
            ExprKind::Binary(op, a, b) => {
                let (a, b) = (self.expr(a, env)?, self.expr(b, env)?);
                if op == "<=>" {
                    return Ok(format!("(({a} /\\ {b}) \\/ ((~({a})) /\\ (~({b}))))"));
                }
                if op == "%" {
                    let check = self.guard_error(
                        &format!("{b} > 0"),
                        &e.span,
                        "modulo requires a positive divisor",
                    );
                    format!("(IF {check} THEN ({a} % {b}) ELSE 0)")
                } else {
                    let operator = match op.as_str() {
                        "&&" => "/\\",
                        "||" => "\\/",
                        "=>" => "=>",
                        "==" => "=",
                        "!=" => "#",
                        ".." => "..",
                        "+" => "+",
                        "-" => "-",
                        "*" => "*",
                        "<" => "<",
                        ">" => ">",
                        "<=" => "<=",
                        ">=" => ">=",
                        _ => {
                            return Err(e
                                .span
                                .error("this operator is unsupported in legacy backend"));
                        }
                    };
                    format!("({a} {operator} {b})")
                }
            }
            ExprKind::Index(map, key) => {
                let (m, k) = (self.expr(map, env)?, self.expr(key, env)?);
                let check = self.guard_error(
                    &format!("{k} \\in DOMAIN ({m})"),
                    &e.span,
                    "map lookup key is absent",
                );
                format!("(IF {check} THEN ({m})[{k}] ELSE 0)")
            }
            ExprKind::Map { binders, value } => {
                let mut inner = env.clone();
                let mut clauses = vec![];
                for Binder { name, domain, .. } in binders {
                    let d = self.expr(domain, &inner)?;
                    let key = self.fresh();
                    inner.insert(name.clone(), key.clone());
                    clauses.push(format!("{key} \\in {d}"));
                }
                format!(
                    "[{} |-> {}]",
                    clauses.join(", "),
                    self.block(value, &inner)?
                )
            }
            ExprKind::SetFilter { binders, predicate } => {
                let mut inner = env.clone();
                let mut clauses = vec![];
                let mut keys = vec![];
                for Binder { name, domain, .. } in binders {
                    let d = self.expr(domain, &inner)?;
                    let key = self.fresh();
                    inner.insert(name.clone(), key.clone());
                    clauses.push(format!("{key} \\in {d}"));
                    keys.push(key);
                }
                let value = if keys.len() == 1 {
                    keys[0].clone()
                } else {
                    format!("<<{}>>", keys.join(", "))
                };
                format!(
                    "{{{value} : {} /\\ {}}}",
                    clauses.join(", "),
                    self.block(predicate, &inner)?
                )
            }
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => {
                let mut inner = env.clone();
                let mut clauses = vec![];
                for Binder { name, domain, .. } in binders {
                    let d = self.expr(domain, &inner)?;
                    let key = self.fresh();
                    inner.insert(name.clone(), key.clone());
                    clauses.push((key, d));
                }
                if let Some(predicate) = predicate {
                    let condition = self.block(predicate, &inner)?;
                    let (key, domain) = clauses.last_mut().expect("set image binder");
                    *domain = format!("{{{key} \\in {domain} : {condition}}}");
                }
                let value = self.expr(value, &inner)?;
                let (key, domain) = clauses.pop().expect("set image binder");
                let mut image = format!("{{{value} : {key} \\in {domain}}}");
                for (key, domain) in clauses.into_iter().rev() {
                    image = format!("UNION {{{image} : {key} \\in {domain}}}");
                }
                image
            }
            ExprKind::Quant {
                universal,
                binder,
                domain,
                value,
                temporal: false,
                ..
            } => {
                let d = self.expr(domain, env)?;
                let key = self.fresh();
                let mut inner = env.clone();
                inner.insert(binder.clone(), key.clone());
                format!(
                    "({} {key} \\in {d}: {})",
                    if *universal { "\\A" } else { "\\E" },
                    self.block(value, &inner)?
                )
            }
            ExprKind::Case(value, arms) => {
                let value = self.expr(value, env)?;
                let mut clauses = vec![];
                for (pattern, body) in arms {
                    let name = pattern.constructor_name();
                    if matches!(pattern, Pattern::Constructor { .. }) {
                        return Err(body
                            .span
                            .error("record patterns are unsupported in legacy backend"));
                    }
                    let condition = match name {
                        "_" => if arms.len() == 1 { "TRUE" } else { "OTHER" }.into(),
                        "True" => format!("{value} = TRUE"),
                        "False" => format!("{value} = FALSE"),
                        _ => format!(
                            "{value} = {}",
                            quote(&format!("{}.{}", self.model.constructors[name], name))
                        ),
                    };
                    clauses.push(format!("{condition} -> {}", self.block(body, env)?));
                }
                format!("(CASE {})", clauses.join(" [] "))
            }
            ExprKind::Temporal(op, b) => format!(
                "({}({}))",
                if op == "eventually" { "<>" } else { "[]" },
                self.block(b, env)?
            ),
            ExprKind::Call(f, args) => {
                let name = call_name(f);
                if name
                    .as_deref()
                    .is_some_and(|name| name.starts_with("$requires$"))
                {
                    return self.expr(&args[1], env);
                }
                if name
                    .as_ref()
                    .is_some_and(|name| env.contains_key(name.split('.').next().unwrap()))
                {
                    let values = args
                        .iter()
                        .map(|arg| self.expr(arg, env))
                        .collect::<Result<Vec<_>>>()?;
                    return self.apply(f, &values, env);
                }
                match name.as_deref() {
                    Some("all" | "any" | "map.from_keys") => {
                        let d = self.expr(&args[0], env)?;
                        let key = self.fresh();
                        let value = self.apply(&args[1], std::slice::from_ref(&key), env)?;
                        if name.as_deref() == Some("map.from_keys") {
                            format!("[{key} \\in {d} |-> {value}]")
                        } else {
                            format!(
                                "({} {key} \\in {d}: {value})",
                                if name.as_deref() == Some("all") {
                                    "\\A"
                                } else {
                                    "\\E"
                                }
                            )
                        }
                    }
                    Some("set.range" | "int.mod" | "min" | "max")
                        if !self.model.authored_call(e) =>
                    {
                        let (a, b) = (self.expr(&args[0], env)?, self.expr(&args[1], env)?);
                        match name.as_deref().unwrap() {
                            "set.range" => format!("({a}..{b})"),
                            "int.mod" => {
                                let check = self.guard_error(
                                    &format!("{b} > 0"),
                                    &e.span,
                                    "modulo requires a positive divisor",
                                );
                                format!("(IF {check} THEN ({a} % {b}) ELSE 0)")
                            }
                            "min" => format!("(IF {a} <= {b} THEN {a} ELSE {b})"),
                            _ => format!("(IF {a} >= {b} THEN {a} ELSE {b})"),
                        }
                    }
                    Some("map.insert") => {
                        let m = self.expr(&args[0], env)?;
                        let k = self.expr(&args[1], env)?;
                        let v = self.expr(&args[2], env)?;
                        self.insert(&m, &k, &v)
                    }
                    Some("map.keys") => format!("DOMAIN ({})", self.expr(&args[0], env)?),
                    Some("set.empty") => "{}".into(),
                    Some("set.of") => format!(
                        "{{{}}}",
                        args.iter()
                            .map(|a| self.expr(a, env))
                            .collect::<Result<Vec<_>>>()?
                            .join(", ")
                    ),
                    Some("set.insert") => format!(
                        "({} \\cup {{{}}})",
                        self.expr(&args[0], env)?,
                        self.expr(&args[1], env)?
                    ),
                    Some("set.contains") => format!(
                        "({} \\in {})",
                        self.expr(&args[1], env)?,
                        self.expr(&args[0], env)?
                    ),
                    Some("set.is_empty") => format!("({} = {{}})", self.expr(&args[0], env)?),
                    Some("set.union") => format!(
                        "({} \\cup {})",
                        self.expr(&args[0], env)?,
                        self.expr(&args[1], env)?
                    ),
                    Some("set.intersect") => format!(
                        "({} \\cap {})",
                        self.expr(&args[0], env)?,
                        self.expr(&args[1], env)?
                    ),
                    Some("set.difference") => format!(
                        "({} \\ {})",
                        self.expr(&args[0], env)?,
                        self.expr(&args[1], env)?
                    ),
                    Some("set.remove") => format!(
                        "({} \\ {{{}}})",
                        self.expr(&args[0], env)?,
                        self.expr(&args[1], env)?
                    ),
                    Some("set.is_subset") => format!(
                        "({} \\subseteq {})",
                        self.expr(&args[0], env)?,
                        self.expr(&args[1], env)?
                    ),
                    Some("set.size") => format!("Cardinality({})", self.expr(&args[0], env)?),
                    Some("set.subsets") => format!("SUBSET ({})", self.expr(&args[0], env)?),
                    _ => {
                        let a = args
                            .iter()
                            .map(|a| self.expr(a, env))
                            .collect::<Result<Vec<_>>>()?;
                        self.apply(f, &a, env)?
                    }
                }
            }
            ExprKind::Lambda(..) => {
                return Err(e
                    .span
                    .error("higher-order functions are unsupported in legacy backend"));
            }
            _ => {
                return Err(e
                    .span
                    .error("this expression form is unsupported in legacy backend"));
            }
        })
    }

    pub(super) fn insert(&mut self, map: &str, key: &str, value: &str) -> String {
        let k = self.fresh();
        let intermediate = self.fresh();
        format!(
            "(LET {intermediate} == {map} IN [{k} \\in (DOMAIN ({intermediate}) \\cup {{{key}}}) |-> IF {k} = {key} THEN {value} ELSE ({intermediate})[{k}]])"
        )
    }

    pub(super) fn type_predicate(&mut self, t: Ty, value: &str) -> Result<String> {
        Ok(match self.model.types.get(t).clone() {
            Type::Int => format!("{value} \\in Int"),
            Type::Bool => format!("{value} \\in BOOLEAN"),
            Type::String => format!("{value} \\in STRING"),
            Type::Enum(name) => format!("{value} \\in {}", self.names[&name]),
            Type::Set(element) => {
                let key = self.fresh();
                format!(
                    "(\\A {key} \\in {value}: {})",
                    self.type_predicate(element, &key)?
                )
            }
            Type::Map(k, v) => {
                let key = self.fresh();
                format!(
                    "(\\A {key} \\in DOMAIN {value}: ({} /\\ {}))",
                    self.type_predicate(k, &key)?,
                    self.type_predicate(v, &format!("{value}[{key}]"))?
                )
            }
            _ => {
                return Err(self.model.declarations[0]
                    .span
                    .error("function/unresolved state types are unsupported"));
            }
        })
    }
}
