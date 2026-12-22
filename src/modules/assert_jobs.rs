use super::*;

pub(super) const MAPPED_ASSERT_SUFFIX: &str = "__talia_mapped_assert";

#[path = "assert_paths.rs"]
mod assert_paths;
use assert_paths::AssertJobs;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MappedAssertPath {
    pub(crate) call: String,
    pub(crate) arguments: Vec<String>,
    pub(crate) binders: Vec<String>,
    pub(crate) holder: (String, Vec<String>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MappedAssertJob {
    pub(crate) label: String,
    pub(crate) place: Span,
    pub(crate) paths: Vec<MappedAssertPath>,
}

type MappedAssertJobs = Vec<(Decl, MappedAssertJob)>;

impl NameTable {
    pub(super) fn record_mapped_assert(
        &mut self,
        generated: &str,
        job: &MappedAssertJob,
        step: bool,
        emitted: bool,
    ) {
        self.mapped_assert_jobs.insert(generated.to_string());
        if emitted {
            self.mapped_assert_owed.insert(generated.to_string());
        }
        self.mapped_assert_paths
            .insert(generated.to_string(), job.clone());
        if step {
            self.insert_action_predicate(generated.to_string());
        }
    }

    pub(super) fn carry_mapped_asserts(
        &mut self,
        inner: &NameTable,
        remap: &dyn Fn(&str) -> String,
        emitted: bool,
    ) {
        for job in &inner.mapped_assert_jobs {
            self.mapped_assert_jobs.insert(remap(job));
        }
        for job in inner.mapped_assert_owed.iter().filter(|_| emitted) {
            self.mapped_assert_owed.insert(remap(job));
        }
        for (job, paths) in &inner.mapped_assert_paths {
            self.mapped_assert_paths.insert(remap(job), paths.clone());
        }
    }

    pub fn is_mapped_assert_job(&self, name: &str) -> bool {
        self.mapped_assert_jobs.contains(name)
    }

    pub(crate) fn mapped_assert_job(&self, name: &str) -> Option<&MappedAssertJob> {
        self.mapped_assert_paths.get(name)
    }

    pub(crate) fn mapped_assert_operators(&self, declarations: &[Decl]) -> Vec<String> {
        let declared = declarations
            .iter()
            .map(|declaration| declaration.name.as_str())
            .collect::<BTreeSet<_>>();
        let mut operators = Vec::new();
        for job in &self.mapped_assert_jobs {
            let operator = self.indexed_job(job).unwrap_or(job).to_string();
            if declared.contains(operator.as_str()) && !operators.contains(&operator) {
                operators.push(operator);
            }
        }
        operators
    }
}

pub(super) fn add_mapped_assert_jobs(
    instance: &parser::Instance,
    template: Option<&mut super::deferred::TemplateProject>,
) -> Result<BTreeMap<String, MappedAssertJob>> {
    let mut jobs = BTreeMap::new();
    let Some(template) = template.filter(|_| instance.mapped) else {
        return Ok(jobs);
    };
    let project = &mut template.project;
    let inner = project.names.mapped_assert_paths.clone();
    for (name, job) in inner {
        jobs.insert(name, job);
    }
    let found = mapped_assert_jobs(
        &project.declarations,
        &project.names,
        &instance.name,
        &instance.span,
    )?;
    for (declaration, job) in found {
        let shown = job.label.replace("[]", "");
        project
            .names
            .insert(declaration.name.clone(), shown.clone(), shown);
        jobs.insert(declaration.name.clone(), job);
        project.declarations.push(declaration);
    }
    Ok(jobs)
}

pub(super) fn account_mapped_asserts(project: &Project) -> Result<()> {
    let names = &project.names;
    for job in &names.mapped_assert_owed {
        let operator = names.indexed_job(job).unwrap_or(job);
        let declared = project.declarations.iter().any(|declaration| {
            declaration.name == operator && matches!(declaration.kind, DeclKind::Property(..))
        });
        if declared && names.mapped_assert_job(job).is_some() {
            continue;
        }
        let message = format!(
            "Talia fault: the assert {} of an instance with maps has no job. Please report this fault of Talia, with the model.",
            names.display(job)
        );
        return Err(match names.mapped_assert_job(job) {
            Some(mapped) => mapped.place.error(message),
            None => super::resolution::synthetic(&project.entry, message),
        });
    }
    Ok(())
}

pub(super) fn module_parameters(declarations: &[Decl]) -> BTreeSet<String> {
    declarations
        .iter()
        .filter(|declaration| matches!(declaration.kind, DeclKind::Param(_)))
        .map(|declaration| declaration.name.clone())
        .collect()
}

fn mapped_assert_jobs(
    declarations: &[Decl],
    names: &NameTable,
    instance: &str,
    place: &Span,
) -> Result<MappedAssertJobs> {
    let asserts = assert_statements(declarations);
    if asserts.is_empty() {
        return Ok(Vec::new());
    }
    let jobs = AssertJobs::new(declarations, names);
    let mut output = Vec::new();
    for (name, span) in asserts {
        if declarations
            .iter()
            .any(|declaration| declaration.name == name)
        {
            return Err(span.error(format!("duplicate property name {instance}.{name}")));
        }
        let found = jobs.step_obligations(&name)?;
        let shown = found
            .iter()
            .map(|path| {
                let (call, arguments) = path.call.clone().unwrap_or_default();
                MappedAssertPath {
                    call,
                    arguments,
                    binders: path.binders.clone(),
                    holder: path.holder.clone().unwrap_or_default(),
                }
            })
            .collect::<Vec<_>>();
        let paths = found.into_iter().map(|path| path.value).collect::<Vec<_>>();
        let job_span = span.generated(format_args!("mapped-assert:{name}"));
        let declared = if name.contains("__") {
            format!("{name}{MAPPED_ASSERT_SUFFIX}")
        } else {
            name.clone()
        };
        let declaration = Decl {
            name: declared,
            name_span: span.clone(),
            type_parameters: vec![],
            kind: DeclKind::Property(
                "invariant".into(),
                Block {
                    bindings: vec![],
                    value: combine_relations("&&", paths, &job_span),
                    span: job_span,
                },
            ),
            span,
            public: true,
            expectations: vec![],
            allowances: vec![],
            env: false,
            synthetic_eval: false,
            process: None,
        };
        let label = names
            .assertions
            .get(&name)
            .cloned()
            .unwrap_or_else(|| name.clone());
        let job = MappedAssertJob {
            label,
            place: place.clone(),
            paths: shown,
        };
        output.push((declaration, job));
    }
    Ok(output)
}

fn assert_statements(declarations: &[Decl]) -> Vec<(String, Span)> {
    fn visit(statements: &[Stmt], output: &mut Vec<(String, Span)>) {
        for statement in statements {
            match &statement.kind {
                StmtKind::Assert { name, .. } => {
                    if !output.iter().any(|(seen, _)| seen == name) {
                        output.push((name.clone(), statement.span.clone()));
                    }
                }
                StmtKind::Choose { body, .. } | StmtKind::Inline(body) => visit(body, output),
                _ => {}
            }
        }
    }
    let mut output = Vec::new();
    for declaration in declarations {
        if let DeclKind::Action(_, statements) | DeclKind::Branch(_, statements) = &declaration.kind
        {
            visit(statements, &mut output);
        }
    }
    output
}
