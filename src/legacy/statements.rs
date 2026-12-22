use super::*;

impl Emitter<'_> {
    pub(super) fn body(&mut self, body: &[Stmt], env: &Env) -> Result<String> {
        let first = &body[0];
        match &first.kind {
            StmtKind::Require(guard) => Ok(format!(
                "(IF {} THEN {} ELSE FALSE)",
                self.expr(guard, env)?,
                self.body(&body[1..], env)?
            )),
            StmtKind::Let(name, value) => {
                let v = self.expr(value, env)?;
                let n = self.fresh();
                let mut inner = env.clone();
                inner.insert(name.clone(), n.clone());
                Ok(format!(
                    "(LET {n} == {v} IN {})",
                    self.body(&body[1..], &inner)?
                ))
            }
            _ => self.selection(first, env),
        }
    }

    pub(super) fn selection(&mut self, s: &Stmt, env: &Env) -> Result<String> {
        match &s.kind {
            StmtKind::Next(next) => self.updates(&next.updates, env, false),
            StmtKind::Inline(b) => self.body(b, env),
            StmtKind::Choose {
                binder: Some((name, _, domain, _)),
                body,
            } => {
                let d = self.expr(domain, env)?;
                let n = self.fresh();
                let mut inner = env.clone();
                inner.insert(name.clone(), n.clone());
                Ok(format!("(\\E {n} \\in {d}: {})", self.body(body, &inner)?))
            }
            StmtKind::Choose { binder: None, body } => Ok(format!(
                "({})",
                body.iter()
                    .map(|s| self
                        .selection(s, env)
                        .map(|alternative| format!("({alternative})")))
                    .collect::<Result<Vec<_>>>()?
                    .join(" \\/ ")
            )),
            StmtKind::Invoke(e) => match &e.kind {
                ExprKind::Name(n) => Ok(self.names[n].clone()),
                ExprKind::Call(f, args) => {
                    let name = call_name(f).unwrap();
                    let a = args
                        .iter()
                        .map(|a| self.expr(a, env))
                        .collect::<Result<Vec<_>>>()?;
                    if a.is_empty() {
                        Ok(self.names[&name].clone())
                    } else {
                        Ok(format!("{}({})", self.names[&name], a.join(", ")))
                    }
                }
                _ => unreachable!(),
            },
            _ => unreachable!(),
        }
    }

    pub(super) fn updates(
        &mut self,
        updates: &[Update],
        env: &Env,
        initial: bool,
    ) -> Result<String> {
        let mut grouped: BTreeMap<String, Vec<&Update>> = BTreeMap::new();
        for u in updates {
            let name = match &u.target.kind {
                ExprKind::Name(n) => n,
                ExprKind::Index(m, _) => {
                    if let ExprKind::Name(n) = &m.kind {
                        n
                    } else {
                        unreachable!()
                    }
                }
                _ => unreachable!(),
            };
            grouped.entry(name.clone()).or_default().push(u);
        }
        let mut parts = vec![];
        for d in &self.model.declarations {
            let domain = if let DeclKind::State { domain, .. } = &d.kind {
                domain
            } else {
                continue;
            };
            let target = self.names[&d.name].clone();
            let Some(group) = grouped.get(&d.name) else {
                if !initial {
                    parts.push(format!("UNCHANGED {target}"));
                }
                continue;
            };
            let mut value = target.clone();
            let mut keys = vec![];
            for u in group {
                let rhs = self.expr(&u.value, env)?;
                if u.uniform {
                    let dom = self.expr(domain.as_ref().unwrap(), env)?;
                    let binder = self.fresh();
                    value = format!("[{binder} \\in {dom} |-> {rhs}]");
                } else if let ExprKind::Index(_, key) = &u.target.kind {
                    let k = self.expr(key, env)?;
                    if domain.is_some() {
                        parts.push(self.guard_error(
                            &format!("{k} \\in DOMAIN {target}"),
                            &u.span,
                            "indexed update is outside the fixed domain",
                        ));
                    }
                    for previous in &keys {
                        parts.push(self.guard_error(
                            &format!("{previous} # {k}"),
                            &u.span,
                            "indexed update targets overlap",
                        ));
                    }
                    keys.push(k.clone());
                    value = self.insert(&value, &k, &rhs);
                } else {
                    value = rhs;
                }
            }
            parts.push(format!(
                "{target}{} = {value}",
                if initial { "" } else { "'" }
            ));
        }
        Ok(conjoin(parts))
    }
}
