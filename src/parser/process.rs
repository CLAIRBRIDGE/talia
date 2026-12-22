use super::{Rule, expressions, source::Source};
use crate::ast::*;
use pest::iterators::Pair;
use std::collections::{BTreeMap, BTreeSet};

mod generate;
mod members;
mod scope;
use generate::*;
use members::*;
use scope::*;

pub struct Process {
    pub name: SpannedName,
    pub keyword: Span,
    pub public: bool,
    pub domain: Expr,
    pub state: SpannedName,
    pub ty: SpannedName,
    pub start: Option<SpannedName>,
    pub stages: Vec<SpannedName>,
    pub range: Option<(Expr, Expr)>,
}

pub enum StageSource {
    Stage(SpannedName),
    Set(Vec<SpannedName>),
    Any,
    Except(Vec<SpannedName>),
}

pub enum StageTargets {
    Same,
    One(SpannedName),
    Set(Vec<SpannedName>),
}

pub struct StageHeader {
    pub parameter: usize,
    pub process: SpannedName,
    pub source: StageSource,
    pub targets: StageTargets,
    pub span: Span,
}

pub enum Item {
    Declaration(Decl, Vec<StageHeader>),
    Process(Process),
}

fn spanned(pair: Pair<'_, Rule>, source: &Source<'_>) -> SpannedName {
    SpannedName {
        name: pair.as_str().into(),
        span: source.span(pair.as_span()),
    }
}

fn names(pair: Pair<'_, Rule>, source: &Source<'_>) -> Vec<SpannedName> {
    pair.into_inner()
        .map(|name| spanned(name, source))
        .collect()
}

pub fn declaration(pair: Pair<'_, Rule>, public: bool, source: &Source<'_>) -> Result<Process> {
    let mut parts = pair.into_inner();
    let keyword = source.span(parts.next().expect("process keyword").as_span());
    let name = spanned(parts.next().expect("process name"), source);
    let domain = expressions::build(parts.next().expect("process set"), source)?.expr;
    parts.next();
    let state = spanned(parts.next().expect("stage state"), source);
    let ty = spanned(parts.next().expect("stage type"), source);
    if ty.name.contains('.') {
        return Err(ty
            .span
            .error("the process declares its stage type here; write a name without a module"));
    }
    let mut start = None;
    let mut stages: Vec<SpannedName> = Vec::new();
    for part in parts {
        match part.as_rule() {
            Rule::process_start => {
                start = Some(spanned(
                    part.into_inner().nth(1).expect("start stage"),
                    source,
                ));
            }
            Rule::process_stage => {
                let stage = spanned(part.into_inner().next().expect("stage name"), source);
                if stages.iter().any(|known| known.name == stage.name) {
                    return Err(stage
                        .span
                        .error(format!("stage {} is listed twice", stage.name)));
                }
                stages.push(stage);
            }
            rule => unreachable!("process part: {rule:?}"),
        }
    }
    if stages.is_empty() {
        return Err(name
            .span
            .error(format!("process {} needs at least one stage", name.name)));
    }
    let process = Process {
        name,
        keyword,
        public,
        domain,
        state,
        ty,
        start,
        stages,
        range: None,
    };
    if let Some(start) = &process.start {
        process.known(start)?;
    }
    Ok(process)
}

pub fn stage_header(
    pair: Pair<'_, Rule>,
    parameter: usize,
    source: &Source<'_>,
) -> Result<StageHeader> {
    let whole = source.span(pair.as_span());
    let mut parts = pair.into_inner();
    let process = spanned(parts.next().expect("process name"), source);
    let span = process.span.through(&whole);
    let written = parts
        .next()
        .expect("stage source")
        .into_inner()
        .next()
        .expect("stage source form");
    let stage_source = match written.as_rule() {
        Rule::stage_except => {
            let excluded = written.into_inner().nth(1).expect("excluded stages");
            StageSource::Except(names(excluded, source))
        }
        Rule::stage_any => StageSource::Any,
        Rule::stage_set => StageSource::Set(names(written, source)),
        Rule::name => StageSource::Stage(spanned(written, source)),
        rule => unreachable!("stage source: {rule:?}"),
    };
    let targets = match parts.next() {
        None => StageTargets::Same,
        Some(targets) => {
            let targets = targets.into_inner().next().expect("stage target form");
            match targets.as_rule() {
                Rule::stage_set => StageTargets::Set(names(targets, source)),
                _ => StageTargets::One(spanned(targets, source)),
            }
        }
    };
    if matches!(targets, StageTargets::Same) && !matches!(stage_source, StageSource::Stage(_)) {
        return Err(span.error(
            "a member that keeps its stage names one stage, such as [Sent]; give a set or `_` a target",
        ));
    }
    Ok(StageHeader {
        parameter,
        process,
        source: stage_source,
        targets,
        span,
    })
}

impl Process {
    fn known(&self, stage: &SpannedName) -> Result<()> {
        if self.stages.iter().any(|known| known.name == stage.name) {
            return Ok(());
        }
        Err(stage.span.error(format!(
            "{} is not a stage of process {}; its stages are {}",
            stage.name,
            self.name.name,
            self.stage_list()
        )))
    }

    fn stage_list(&self) -> String {
        self.stages
            .iter()
            .map(|stage| stage.name.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn is_stage(&self, name: &str) -> bool {
        self.stages.iter().any(|stage| stage.name == name)
    }
}

pub fn lower(items: Vec<Item>) -> Result<Vec<Decl>> {
    let has_form = items.iter().any(|item| match item {
        Item::Process(_) => true,
        Item::Declaration(_, headers) => !headers.is_empty(),
    });
    if !has_form {
        return Ok(items
            .into_iter()
            .map(|item| match item {
                Item::Declaration(declaration, _) => declaration,
                Item::Process(_) => unreachable!("checked above"),
            })
            .collect());
    }
    let mut processes = Vec::new();
    let mut declarations = Vec::new();
    let mut positions = Vec::new();
    let mut headers = BTreeMap::new();
    for item in items {
        match item {
            Item::Process(process) => {
                positions.push(declarations.len());
                processes.push(process);
            }
            Item::Declaration(declaration, found) => {
                if !found.is_empty() {
                    headers.insert(declarations.len(), found);
                }
                declarations.push(declaration);
            }
        }
    }
    let index = validate_processes(&processes, &declarations)?;
    for process in &mut processes {
        process.range = set_range(&process.domain, &declarations);
    }
    let count = processes.len();
    let mut members = vec![Vec::new(); count];
    let mut all_members = vec![BTreeSet::new(); count];
    let mut helpers = BTreeMap::new();
    let mut edges = vec![Vec::new(); count];
    for (position, found) in headers {
        let lowered = lower_member(&mut declarations[position], found, &processes, &index)?;
        for (process, edge) in lowered.edges {
            if lowered.grouped {
                members[process].push(position);
            }
            all_members[process].insert(position);
            edges[process].push(edge);
        }
        if !lowered.helpers.is_empty() {
            helpers.insert(position, lowered.helpers);
        }
    }
    for (process, members) in processes.iter().zip(&all_members) {
        reject_other_writes(process, &declarations, members)?;
    }
    let groups = members
        .iter()
        .map(|members| group_parameter(members, &declarations))
        .collect::<Vec<_>>();
    let initial = initial_stages(&processes, &groups, &mut declarations)?;
    rewrite_steps(&processes, &index, &groups, &mut declarations)?;
    let groups = used_groups(&processes, groups, &declarations);
    Ok(assemble(Assembly {
        processes,
        positions,
        declarations,
        members,
        groups,
        helpers,
        edges,
        initial,
    }))
}

fn used_groups(
    processes: &[Process],
    groups: Vec<Option<String>>,
    declarations: &[Decl],
) -> Vec<Option<String>> {
    let mut named = BTreeSet::new();
    for declaration in declarations {
        crate::check::visit_syntax_declaration(declaration, &mut |expression| {
            if let ExprKind::Name(name) = &expression.kind {
                named.insert(name.clone());
            }
        });
    }
    processes
        .iter()
        .zip(groups)
        .map(|(process, group)| {
            group.filter(|_| process.public || named.contains(&process.name.name))
        })
        .collect()
}

fn set_range(domain: &Expr, declarations: &[Decl]) -> Option<(Expr, Expr)> {
    match &domain.unparenthesized().kind {
        ExprKind::Binary(operator, low, high) if operator == ".." => {
            Some(((**low).clone(), (**high).clone()))
        }
        ExprKind::Name(name) => {
            declarations
                .iter()
                .find_map(|declaration| match &declaration.kind {
                    DeclKind::Const(value, _) | DeclKind::Derived(value)
                        if declaration.name == *name =>
                    {
                        set_range(value, &[])
                    }
                    _ => None,
                })
        }
        _ => None,
    }
}

impl Process {
    fn parameter_type(&self, span: &Span) -> Option<TypeSyntax> {
        let (low, high) = self.range.as_ref()?;
        let relabel = |value: &Expr, label: &str| {
            let mut copy = value.clone();
            crate::modules::source_spans::expr(&mut copy, &mut |span| {
                *span = span.generated(label)
            });
            copy
        };
        Some(TypeSyntax {
            name: "Int".into(),
            args: Vec::new(),
            range: Some(Box::new((
                relabel(low, "range-low"),
                relabel(high, "range-high"),
            ))),
            span: span.generated("range"),
        })
    }
}

fn validate_processes(
    processes: &[Process],
    declarations: &[Decl],
) -> Result<BTreeMap<String, usize>> {
    let mut index = BTreeMap::new();
    for (position, process) in processes.iter().enumerate() {
        if index.insert(process.name.name.clone(), position).is_some() {
            return Err(process
                .name
                .span
                .error(format!("process {} is declared twice", process.name.name)));
        }
        for declaration in declarations {
            let kind = match &declaration.kind {
                DeclKind::Enum(_) | DeclKind::Record { .. } | DeclKind::Message(_) => "a type",
                DeclKind::Param(_) => "a parameter",
                DeclKind::Const(..) => "a constant",
                DeclKind::Derived(_) => "a derived value",
                DeclKind::State { .. } => "a state",
                DeclKind::Fn(_) => "a function",
                DeclKind::Action(..) | DeclKind::Branch(..) => "an action",
                DeclKind::Update(..) => "an update",
                _ => continue,
            };
            if declaration.name == process.name.name {
                return Err(process.name.span.error(format!(
                    "process {} has the name of {kind}; the process declares the action {}",
                    process.name.name, process.name.name
                )));
            }
            for (generated, what) in [(&process.ty, "type"), (&process.state, "state")] {
                if declaration.name == generated.name {
                    return Err(generated.span.error(format!(
                        "process {} declares the {what} {}, and {kind} has this name",
                        process.name.name, generated.name
                    )));
                }
            }
        }
    }
    Ok(index)
}

fn initial_stages(
    processes: &[Process],
    groups: &[Option<String>],
    declarations: &mut Vec<Decl>,
) -> Result<Vec<Option<BTreeSet<String>>>> {
    let mut initial = Vec::new();
    for (process, group) in processes.iter().zip(groups) {
        let writes = declarations
            .iter()
            .filter_map(|declaration| match &declaration.kind {
                DeclKind::Init(body) => Some(body),
                _ => None,
            })
            .flat_map(|body| init_writes(body, &process.state.name))
            .collect::<Vec<_>>();
        let Some(start) = &process.start else {
            let mut stages = BTreeSet::new();
            let mut literal = !writes.is_empty();
            for update in &writes {
                literal &= literal_stages(&update.value, process, &mut stages);
            }
            initial.push(literal.then_some(stages));
            continue;
        };
        if let Some(update) = writes.first() {
            return Err(update.span.error(format!(
                "process {} starts {} at {} with `start`; remove this line",
                process.name.name, process.state.name, start.name
            )));
        }
        let line = start_line(process, start, group.as_deref().unwrap_or("self"));
        match declarations
            .iter_mut()
            .find(|declaration| matches!(declaration.kind, DeclKind::Init(_)))
        {
            Some(Decl {
                kind: DeclKind::Init(body),
                ..
            }) => body.push(line),
            _ => declarations.push(generated_declaration(
                "init".into(),
                process.keyword.clone(),
                DeclKind::Init(vec![line]),
                process.keyword.clone(),
                false,
            )),
        }
        initial.push(Some(BTreeSet::from([start.name.clone()])));
    }
    Ok(initial)
}
