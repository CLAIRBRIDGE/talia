use super::*;

impl Checker<'_> {
    pub(super) fn body(
        &mut self,
        body: &[Stmt],
        outer: &Env,
        kind: BodyKind,
        origin: &Span,
    ) -> Result<()> {
        let saved = self.let_values.clone();
        let saved_narrowing = self.narrowed_options.clone();
        let result = (|| {
            let mut env = outer.clone();
            let mut terminal = false;
            for stmt in body {
                if terminal {
                    return Err(stmt
                        .span
                        .error("multiple transitions on one path; use choose for alternatives"));
                }
                match &stmt.kind {
                    StmtKind::Require(e) => {
                        let t = self.expr(e, &env, false)?;
                        self.want(t, Type::Bool, &e.span)?;
                        self.narrowed_options
                            .extend(self.narrowing_facts(e, true, &env));
                    }
                    StmtKind::Assert { condition, .. } => {
                        let t = self.block(condition, &env, false)?;
                        self.want(t, Type::Bool, &condition.span)?;
                    }
                    StmtKind::Let(n, e) => {
                        let t = self.expr(e, &env, false)?;
                        self.bind(&mut env, n, t, &stmt.span)?;
                        if n != "_" {
                            self.let_values.insert(n.clone(), e.clone());
                        }
                    }
                    _ => {
                        self.selection(stmt, &env, kind)?;
                        terminal = true;
                    }
                }
            }
            if !terminal {
                return Err(body
                    .first()
                    .map(|statement| statement.span.clone())
                    .unwrap_or_else(|| origin.clone())
                    .error("an action path needs a transition; use next {} for an intentional unchanged transition"));
            }
            Ok(())
        })();
        self.let_values = saved;
        self.narrowed_options = saved_narrowing;
        result
    }

    pub(super) fn selection(&mut self, s: &Stmt, env: &Env, kind: BodyKind) -> Result<()> {
        match &s.kind{
            StmtKind::Next(next)=>{
                let previous = self.prime_context;
                self.prime_context = PrimeContext::Next;
                let result = (|| {
                    self.updates(&next.updates,env,false,&s.span)?;
                    for fragment in &next.fragments { self.fragment_application(fragment,env)?; }
                    Ok(())
                })();
                self.prime_context = previous;
                result
            }
            StmtKind::Inline(body)=>self.body(body,env,kind,&s.span),
            StmtKind::Choose{binder,body}=>{
                if let Some((n,pattern,d,binder_span))=binder{let t=self.expr(d,env,false)?;let k=self.model.types.fresh();self.want(t,Type::Set(k),&d.span)?;let mut inner=env.clone();if let Some(pattern)=pattern {self.bind_pattern(pattern,k,&mut inner,binder_span,"a `choose` binder")?;} else {self.bind(&mut inner,n,k,binder_span)?;}self.body(body,&inner,kind,&s.span)}
                else{if body.is_empty(){return Err(s.span.error("choose needs at least one alternative"));}for x in body{self.selection(x,env,kind)?;}Ok(())}
            }
            StmtKind::Invoke(e)=>{
                let (name,args)=match &e.kind{ExprKind::Name(n)=>(n,vec![]),ExprKind::Call(f,a)=>match &f.kind{ExprKind::Name(n)=>(n,a.clone()),_=>return Err(e.span.error("a step line must call a named action"))},_=>return Err(e.span.error("a step line must call an action or a branch"))};
                if let Some(index)=self.indices.get(name).copied() && matches!(self.declarations[index].kind,DeclKind::Update(..)) {
                    let message=match kind {
                        BodyKind::Step=>format!("update {name} cannot be used in step; apply it inside next"),
                        BodyKind::Branch=>format!("update {name} cannot be used in an action group; apply it inside next"),
                        BodyKind::Action=>format!("update {name} cannot be used as an action reference; apply it inside next"),
                        BodyKind::Update=>format!("update {name} may be called only inside next"),
                    };
                    return Err(e.span.error(message));
                }
                if matches!(kind,BodyKind::Update) { return Err(e.span.error("an update can end only in next")); }
                if !self.indices.get(name).is_some_and(|i|matches!(self.declarations[*i].kind,DeclKind::Action(..)|DeclKind::Branch(..))){return Err(e.span.error(format!("{name} is not an action")));}
                if let Type::Function(parameters,_)=self.model.types.get(self.model.globals[name]).clone(){
                    if parameters.len()!=args.len(){return Err(e.span.error(format!("wrong argument count for {name}")));}
                    for (argument,parameter) in args.iter().zip(parameters){let actual=self.expr(argument,env,false)?;self.model.types.unify_found_first(actual,parameter,&argument.span)?;}
                    return Ok(());
                }
                let ts=args.iter().map(|a|self.expr(a,env,false)).collect::<Result<Vec<_>>>()?;let b=self.scalar(Type::Bool);
                self.want(self.model.globals[name],Type::Function(ts,b),&e.span)
            }
            StmtKind::Init(_) => Err(s.span.error("initial assignments are allowed only in init")),
            StmtKind::Write(_) => Err(s.span.error(
                "writes in an action need next { ... }",
            )),
            _=>Err(s.span.error("a choice alternative needs action { ... } to group its guard/calculation and update")),
        }
    }

    pub(super) fn fragment_application(&mut self, e: &Expr, env: &Env) -> Result<()> {
        let ExprKind::Call(callee, arguments) = &e.kind else {
            return Err(e
                .span
                .error("an update application must call a named update"));
        };
        let ExprKind::Name(name) = &callee.kind else {
            return Err(callee
                .span
                .error("an update application must call a named update"));
        };
        let Some(index) = self.indices.get(name).copied() else {
            return Err(callee.span.error(format!("unknown update {name}")));
        };
        if !matches!(self.declarations[index].kind, DeclKind::Update(..)) {
            return Err(callee.span.error(format!("{name} is not an update")));
        }
        let Type::Function(parameters, _) = self.model.types.get(self.model.globals[name]).clone()
        else {
            unreachable!()
        };
        if arguments.len() != parameters.len() {
            return Err(e
                .span
                .error(format!("wrong argument count for update {name}")));
        }
        for (argument, parameter) in arguments.iter().zip(parameters) {
            let actual = self.expr(argument, env, false)?;
            self.model
                .types
                .unify_found_first(actual, parameter, &argument.span)?;
        }
        Ok(())
    }

    pub(super) fn check_update(&mut self, u: &Update, env: &Env, initial: bool) -> Result<String> {
        if initial && u.primed {
            return Err(u
                .span
                .error("init writes use an unprimed target, for example x = value"));
        }
        fn target<'a>(e: &'a Expr, keys: &mut Vec<&'a Expr>) -> Option<&'a String> {
            match &e.kind {
                ExprKind::Name(name) => Some(name),
                ExprKind::Index(source, key) => {
                    let name = target(source, keys)?;
                    keys.push(key);
                    Some(name)
                }
                _ => None,
            }
        }
        let mut keys = Vec::new();
        let name = target(&u.target, &mut keys)
            .ok_or_else(|| u.span.error("unsupported update target"))?;
        let index = *self
            .indices
            .get(name)
            .ok_or_else(|| u.span.error(format!("unknown state {name}")))?;
        let domain = match &self.declarations[index].kind {
            DeclKind::State { domain, .. } => domain.clone(),
            _ => return Err(u.span.error(format!("{name} is not state"))),
        };
        if initial && !keys.is_empty() {
            return Err(u
                .span
                .error("initialization must provide the whole state value"));
        }
        let target = self.model.globals[name];
        let value = self.expr(&u.value, env, false)?;
        if u.uniform {
            if !initial || domain.is_none() || !keys.is_empty() {
                return Err(u
                    .span
                    .error("|-> requires a fixed-domain state target in init"));
            }
            let k = self.model.types.fresh();
            self.apply_type(target, Type::Map(k, value), &u.span)?;
        } else if !keys.is_empty() {
            let label = u.value.span.node.as_deref();
            let whole = matches!(&u.target.kind, ExprKind::Index(state, key)
                if matches!(state.kind, ExprKind::Name(_))
                    && crate::modules::lifted_index(&u.target.span, &key.span)
                    && crate::modules::lifted_index(&u.target.span, &state.span))
                && !label.is_some_and(|label| label.ends_with("indexed-update"));
            let mut current = target;
            for key in keys {
                let key_type = self.expr(key, env, false)?;
                let element = self.model.types.fresh();
                self.apply_type(current, Type::Map(key_type, element), &u.span)?;
                current = element;
            }
            let place = if whole { &u.span } else { &u.value.span };
            self.model.types.unify(current, value, place)?;
        } else {
            self.model.types.unify(target, value, &u.span)?;
        }
        Ok(name.clone())
    }

    pub(super) fn updates(
        &mut self,
        updates: &[Update],
        env: &Env,
        initial: bool,
        span: &Span,
    ) -> Result<()> {
        fn target(e: &Expr, keys: &mut Vec<String>) -> Option<String> {
            match &e.kind {
                ExprKind::Name(name) => Some(name.clone()),
                ExprKind::Index(source, key) => {
                    let name = target(source, keys)?;
                    keys.push(expression_key(key));
                    Some(name)
                }
                _ => None,
            }
        }
        fn overlaps(left: &[String], right: &[String]) -> bool {
            left.iter().zip(right).all(|(a, b)| a == b)
        }
        let mut targets: BTreeMap<String, Vec<(Vec<String>, Span)>> = BTreeMap::new();
        for u in updates {
            let mut path = Vec::new();
            let name = target(&u.target, &mut path)
                .ok_or_else(|| u.span.error("unsupported update target"))?;
            let entries = targets.entry(name.clone()).or_default();
            if let Some((_, first)) = entries
                .iter()
                .find(|(previous, _)| overlaps(previous, &path))
            {
                return Err(u.span.error(format!(
                    "overlapping updates to {name}; first write at {}:{}:{}",
                    first.file, first.line, first.column
                )));
            }
            entries.push((path, u.span.clone()));
            self.check_update(u, env, initial)?;
        }
        if initial {
            for d in self.declarations {
                if matches!(d.kind, DeclKind::State { .. }) && !targets.contains_key(&d.name) {
                    return Err(span.error(format!("missing initial value for {}", d.name)));
                }
            }
        }
        Ok(())
    }

    pub(super) fn init(&mut self, body: &[Stmt], env: &Env, span: &Span) -> Result<()> {
        let paths = self.init_paths(body, env, vec![BTreeMap::new()])?;
        for path in paths {
            for declaration in self.declarations {
                if matches!(declaration.kind, DeclKind::State { .. })
                    && !path.contains_key(&declaration.name)
                {
                    return Err(span.error(format!(
                        "missing initial value for {} on an init choice path",
                        declaration.name
                    )));
                }
            }
        }
        Ok(())
    }

    pub(super) fn init_paths(
        &mut self,
        body: &[Stmt],
        env: &Env,
        mut paths: Vec<BTreeMap<String, Span>>,
    ) -> Result<Vec<BTreeMap<String, Span>>> {
        for statement in body {
            match &statement.kind {
                StmtKind::Init(update) => {
                    let name = self.check_update(update, env, true)?;
                    for path in &mut paths {
                        if let Some(first) = path.insert(name.clone(), update.span.clone()) {
                            return Err(update.span.error(format!(
                                "state {name} is assigned more than once on this init path; first assignment at {}:{}:{}",
                                first.file, first.line, first.column
                            )));
                        }
                    }
                }
                StmtKind::Choose {
                    binder: Some((name, pattern, domain, binder_span)),
                    body,
                } => {
                    let domain_type = self.expr(domain, env, false)?;
                    let element = self.model.types.fresh();
                    self.want(domain_type, Type::Set(element), &domain.span)?;
                    let mut inner = env.clone();
                    if let Some(pattern) = pattern {
                        self.bind_pattern(
                            pattern,
                            element,
                            &mut inner,
                            binder_span,
                            "a `choose` binder",
                        )?;
                    } else {
                        self.bind(&mut inner, name, element, binder_span)?;
                    }
                    let branches = self.init_paths(body, &inner, vec![BTreeMap::new()])?;
                    let mut combined = Vec::new();
                    for prefix in &paths {
                        for branch in &branches {
                            let mut path = prefix.clone();
                            for (state, origin) in branch {
                                if let Some(first) = path.insert(state.clone(), origin.clone()) {
                                    return Err(origin.error(format!(
                                        "state {state} is assigned more than once on this init path; first assignment at {}:{}:{}",
                                        first.file, first.line, first.column
                                    )));
                                }
                            }
                            combined.push(path);
                        }
                    }
                    paths = combined;
                }
                _ => {
                    return Err(statement
                        .span
                        .error("init supports only assignments and bound choose blocks"));
                }
            }
        }
        Ok(paths)
    }
}
