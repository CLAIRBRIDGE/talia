use super::*;

#[derive(Clone)]
pub struct Edge {
    pub sources: BTreeSet<String>,
    pub targets: BTreeSet<String>,
}

pub struct Lowered {
    pub edges: Vec<(usize, Edge)>,
    pub grouped: bool,
    pub helpers: Vec<Decl>,
}

enum Mode {
    Keep,
    Move(SpannedName),
    Choose(Vec<SpannedName>),
}

struct Member<'a> {
    process: &'a Process,
    header: &'a StageHeader,
    parameter: String,
    sources: BTreeSet<String>,
    mode: Mode,
    action: String,
    helper: Option<String>,
    writes: usize,
}

pub fn lower_member(
    declaration: &mut Decl,
    headers: Vec<StageHeader>,
    processes: &[Process],
    index: &BTreeMap<String, usize>,
) -> Result<Lowered> {
    let DeclKind::Action(parameters, body) = &mut declaration.kind else {
        return Err(headers[0].span.error(
            "a stage header belongs on an action parameter: action name(self: proc[S -> T])",
        ));
    };
    let grouped = !declaration.env && parameters.len() == 1;
    let mut seen = BTreeMap::<usize, &StageHeader>::new();
    let mut lowered = Lowered {
        edges: Vec::new(),
        grouped,
        helpers: Vec::new(),
    };
    for header in &headers {
        let Some(&position) = index.get(&header.process.name) else {
            return Err(header.process.span.error(format!(
                "{} is not a process declared in this file",
                header.process.name
            )));
        };
        if let Some(first) = seen.insert(position, header) {
            return Err(header.span.error(format!(
                "this action already has an edge on process {} at parameter {}; one action moves one stage of a process",
                header.process.name, parameters[first.parameter].name
            )));
        }
        let process = &processes[position];
        let member = Member::new(
            process,
            header,
            &parameters[header.parameter].name,
            &declaration.name,
        )?;
        parameters[header.parameter].annotation = process.parameter_type(&header.span);
        member.check_writes(body)?;
        let mut member = member;
        member.lower_paths(body)?;
        body.splice(0..0, member.guards());
        if let Some(helper) = member.helper_declaration() {
            lowered.helpers.push(helper);
        }
        lowered.edges.push((position, member.edge()));
    }
    Ok(lowered)
}

impl<'a> Member<'a> {
    fn new(
        process: &'a Process,
        header: &'a StageHeader,
        parameter: &str,
        action: &str,
    ) -> Result<Self> {
        let sources = match &header.source {
            StageSource::Stage(stage) => {
                process.known(stage)?;
                BTreeSet::from([stage.name.clone()])
            }
            StageSource::Set(stages) => {
                for stage in stages {
                    process.known(stage)?;
                }
                stages.iter().map(|stage| stage.name.clone()).collect()
            }
            StageSource::Any => process.stages.iter().map(|s| s.name.clone()).collect(),
            StageSource::Except(excluded) => {
                for stage in excluded {
                    process.known(stage)?;
                }
                process
                    .stages
                    .iter()
                    .filter(|stage| !excluded.iter().any(|other| other.name == stage.name))
                    .map(|stage| stage.name.clone())
                    .collect()
            }
        };
        let mode = match &header.targets {
            StageTargets::Same => Mode::Keep,
            StageTargets::One(target) => {
                process.known(target)?;
                match &header.source {
                    StageSource::Stage(source) if source.name == target.name => Mode::Keep,
                    _ => Mode::Move(target.clone()),
                }
            }
            StageTargets::Set(targets) => {
                for target in targets {
                    process.known(target)?;
                }
                Mode::Choose(targets.clone())
            }
        };
        Ok(Self {
            process,
            header,
            parameter: parameter.into(),
            sources,
            mode,
            action: action.into(),
            helper: None,
            writes: 0,
        })
    }

    fn target_names(&self) -> BTreeSet<String> {
        match &self.mode {
            Mode::Keep => self.sources.clone(),
            Mode::Move(target) => BTreeSet::from([target.name.clone()]),
            Mode::Choose(targets) => targets.iter().map(|t| t.name.clone()).collect(),
        }
    }

    fn edge(&self) -> Edge {
        Edge {
            sources: self.sources.clone(),
            targets: self.target_names(),
        }
    }

    fn target_list(&self) -> String {
        self.target_names()
            .into_iter()
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn state(&self) -> &str {
        &self.process.state.name
    }

    fn check_writes(&self, body: &[Stmt]) -> Result<()> {
        let mut found = Vec::new();
        stage_writes(body, self.state(), &mut found);
        for update in found {
            if !writes_own_stage(update, self.state(), &self.parameter) {
                return Err(update.span.error(format!(
                    "a member writes only {}'[{}], the stage of its own process",
                    self.state(),
                    self.parameter
                )));
            }
            match &self.mode {
                Mode::Keep => {
                    return Err(update.span.error(format!(
                        "this member keeps its stage; remove this write of {}",
                        self.state()
                    )));
                }
                Mode::Move(target) => {
                    return Err(update.span.error(format!(
                        "the header sets {}'[{}] = {}; remove this write",
                        self.state(),
                        self.parameter,
                        target.name
                    )));
                }
                Mode::Choose(_) => {}
            }
        }
        Ok(())
    }

    fn guards(&self) -> Vec<Stmt> {
        let span = self.header.span.generated("stage-guard");
        let compare = |operator: &str, stage: &SpannedName, position: usize| {
            let span = span.generated(position);
            binary(
                operator,
                stage_read(self.state(), &self.parameter, &span.generated("read")),
                name(&stage.name, &span.generated("stage")),
                &span,
            )
        };
        let require = |condition: Expr, position: usize| Stmt {
            kind: StmtKind::Require(condition),
            span: span.generated(format_args!("require:{position}")),
        };
        match &self.header.source {
            StageSource::Stage(stage) => vec![require(compare("==", stage, 0), 0)],
            StageSource::Set(stages) => {
                let mut alternatives = stages
                    .iter()
                    .enumerate()
                    .map(|(position, stage)| compare("==", stage, position));
                let first = alternatives.next().expect("a stage set is not empty");
                let condition = alternatives
                    .enumerate()
                    .fold(first, |left, (position, right)| {
                        binary(
                            "||",
                            left,
                            right,
                            &span.generated(format_args!("or:{position}")),
                        )
                    });
                vec![require(condition, 0)]
            }
            StageSource::Any => Vec::new(),
            StageSource::Except(excluded) => excluded
                .iter()
                .enumerate()
                .map(|(position, stage)| require(compare("!=", stage, position), position))
                .collect(),
        }
    }

    fn lower_paths(&mut self, body: &mut Vec<Stmt>) -> Result<()> {
        let terminal = body.iter().position(|statement| {
            !matches!(
                statement.kind,
                StmtKind::Require(_) | StmtKind::Assert { .. } | StmtKind::Let(..)
            )
        });
        let Some(terminal) = terminal else {
            return self.no_transition(body);
        };
        self.lower_selection(&mut body[terminal])
    }

    fn lower_selection(&mut self, statement: &mut Stmt) -> Result<()> {
        match &mut statement.kind {
            StmtKind::Next(next) => self.lower_next(next, &statement.span),
            StmtKind::Inline(body) | StmtKind::Choose { binder: Some(_), body } => {
                self.lower_paths(body)
            }
            StmtKind::Choose { binder: None, body } => {
                for alternative in body {
                    self.lower_selection(alternative)?;
                }
                Ok(())
            }
            StmtKind::Invoke(call) => match &self.mode {
                Mode::Keep => Ok(()),
                _ => Err(call.span.error(format!(
                    "a member that changes its stage ends each path in next; this path invokes an action, so {}'[{}] has no write",
                    self.state(),
                    self.parameter
                ))),
            },
            _ => Ok(()),
        }
    }

    fn no_transition(&mut self, body: &mut Vec<Stmt>) -> Result<()> {
        match &self.mode {
            Mode::Keep => Err(self
                .header
                .span
                .error("this step changes nothing; write `next {}`")),
            Mode::Move(target) => {
                let target = target.name.clone();
                let span = self
                    .header
                    .span
                    .generated(format_args!("stage-step:{}", self.writes));
                let mut next = Next {
                    updates: Vec::new(),
                    authored_updates: Vec::new(),
                    fragments: Vec::new(),
                    conditional: false,
                };
                next.updates.push(self.stage_write(&target));
                body.push(Stmt {
                    kind: StmtKind::Next(next),
                    span,
                });
                Ok(())
            }
            Mode::Choose(_) => Err(self.header.span.error(format!(
                "a path of this member has no transition; each path writes {}'[{}] to one of {}",
                self.state(),
                self.parameter,
                self.target_list()
            ))),
        }
    }

    fn lower_next(&mut self, next: &mut Next, span: &Span) -> Result<()> {
        match &self.mode {
            Mode::Keep => Ok(()),
            Mode::Move(target) => {
                let target = target.name.clone();
                let write = self.stage_write(&target);
                next.updates.push(write);
                Ok(())
            }
            Mode::Choose(_) => {
                let writes: Vec<usize> = (0..next.updates.len())
                    .filter(|&position| update_root(&next.updates[position]) == Some(self.state()))
                    .collect();
                let Some(&first) = writes.first() else {
                    return Err(span.error(format!(
                        "this path does not write {}'[{}]; the header allows {}",
                        self.state(),
                        self.parameter,
                        self.target_list()
                    )));
                };
                if writes.iter().all(|&position| {
                    let guard = next.updates[position].guard.as_ref();
                    guard.is_some_and(|guard| !complete_guard(guard))
                }) {
                    self.reject_kept_stage(&next.updates[first].span)?;
                }
                for position in writes {
                    if self.needs_run_time_check(&next.updates[position].value)? {
                        let helper = self.helper_name();
                        let update = &mut next.updates[position];
                        let value = std::mem::replace(&mut update.value, name("", span));
                        let call_span = value.span.generated("stage-check");
                        update.value = Expr {
                            kind: ExprKind::Call(
                                Box::new(name(&helper, &call_span.generated("callee"))),
                                vec![value],
                            ),
                            span: call_span,
                        };
                    }
                }
                Ok(())
            }
        }
    }

    fn reject_kept_stage(&self, span: &Span) -> Result<()> {
        let targets = self.target_names();
        let Some(stage) = self.sources.iter().find(|stage| !targets.contains(*stage)) else {
            return Ok(());
        };
        let mut names = targets.iter();
        let first = names.next().map_or("", String::as_str);
        let second = names.next().map_or(first, String::as_str);
        Err(span.error(format!(
            "this path keeps stage {stage}, which is not a target of this member, when the guard of this write is false; the header allows {}; write {}'[{}] = if c {{ {first} }} else {{ {second} }}",
            self.target_list(),
            self.state(),
            self.parameter
        )))
    }

    fn needs_run_time_check(&self, value: &Expr) -> Result<bool> {
        let targets = self.target_names();
        let mut leaves = Vec::new();
        value_leaves(value, &mut leaves);
        let mut run_time = false;
        for leaf in leaves {
            match &leaf.kind {
                ExprKind::Name(stage) if self.process.is_stage(stage) => {
                    if !targets.contains(stage) {
                        return Err(leaf.span.error(format!(
                            "{stage} is not a target of this member; the header allows {}",
                            self.target_list()
                        )));
                    }
                }
                _ if reads_own_stage(leaf, self.state(), &self.parameter) => {
                    if let Some(stage) = self.sources.iter().find(|stage| !targets.contains(*stage))
                    {
                        return Err(leaf.span.error(format!(
                            "this path keeps stage {stage}, which is not a target of this member; the header allows {}",
                            self.target_list()
                        )));
                    }
                }
                _ => run_time = true,
            }
        }
        Ok(run_time)
    }

    fn helper_name(&mut self) -> String {
        self.helper
            .get_or_insert_with(|| format!("{}_next_stage", self.action))
            .clone()
    }

    fn helper_declaration(&self) -> Option<Decl> {
        let helper = self.helper.as_ref()?;
        let Mode::Choose(targets) = &self.mode else {
            return None;
        };
        let span = self.header.span.generated("stage-check-fn");
        let ty = TypeSyntax {
            name: self.process.ty.name.clone(),
            args: Vec::new(),
            range: None,
            span: span.generated("type"),
        };
        let stage = name("stage", &span.generated("stage"));
        let function = Function {
            parameters: vec![Param {
                name: "stage".into(),
                annotation: Some(ty.clone()),
                span: span.generated("parameter"),
            }],
            result: Some(ty),
            requires: Some(binary(
                "in",
                stage,
                set_of(targets, &span),
                &span.generated("requires"),
            )),
            decreases: None,
            body: Block {
                bindings: Vec::new(),
                value: name("stage", &span.generated("body")),
                span: span.generated("block"),
            },
        };
        Some(generated_declaration(
            helper.clone(),
            self.header.span.clone(),
            DeclKind::Fn(function),
            self.header.span.clone(),
            false,
        ))
    }

    fn stage_write(&mut self, target: &str) -> Update {
        let span = self
            .header
            .span
            .generated(format_args!("stage-write:{}", self.writes));
        self.writes += 1;
        Update {
            target: stage_read(self.state(), &self.parameter, &span),
            value: name(target, &span.generated("value")),
            guard: None,
            uniform: false,
            primed: true,
            span: span.generated("state"),
        }
    }
}
