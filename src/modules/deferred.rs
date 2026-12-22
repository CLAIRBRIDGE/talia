use super::deferred_maps::RewriteMap;
use super::*;
use std::sync::Arc;

#[cfg(test)]
pub(super) mod work {
    use std::cell::Cell;
    pub(in crate::modules) const BODIES_RELOCATED: usize = 0;
    pub(in crate::modules) const HEADERS_RELOCATED: usize = 1;
    pub(in crate::modules) const SYMBOLS_COPIED: usize = 2;
    pub(in crate::modules) const DECLARATIONS_PLANNED: usize = 3;
    thread_local! {
        static COUNTS: Cell<[usize; 4]> = const { Cell::new([0; 4]) };
    }
    pub(in crate::modules) fn add(index: usize, amount: usize) {
        COUNTS.with(|counts| {
            let mut value = counts.get();
            value[index] += amount;
            counts.set(value);
        });
    }
    pub(in crate::modules) fn take() -> [usize; 4] {
        COUNTS.with(|counts| counts.replace([0; 4]))
    }
}

#[derive(Clone)]
pub(super) struct DeferredDecl {
    body: Arc<Decl>,
    header: Decl,
    rewrite: Arc<RewriteMap>,
    files: Arc<BTreeMap<String, String>>,
    pub(super) instance_init: bool,
}

pub(super) struct TemplateProject {
    pub(super) project: Project,
    pub(super) bodies: Vec<DeferredDecl>,
}

#[derive(Clone, Default)]
pub(crate) struct SharedDeclarations(Arc<Vec<DeferredDecl>>);

impl From<Vec<Decl>> for SharedDeclarations {
    fn from(declarations: Vec<Decl>) -> Self {
        Self(Arc::new(
            declarations.into_iter().map(DeferredDecl::new).collect(),
        ))
    }
}

impl SharedDeclarations {
    pub(crate) fn materialize(&self) -> Result<Vec<Decl>> {
        self.0.iter().map(DeferredDecl::materialize).collect()
    }

    pub(super) fn relocate(&mut self, visit: &mut dyn FnMut(&mut Span)) {
        self.0 = Arc::new(DeferredDecl::relocate_with(&self.0, visit));
    }
}

impl std::fmt::Debug for SharedDeclarations {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.materialize() {
            Ok(declarations) => declarations.fmt(f),
            Err(error) => error.fmt(f),
        }
    }
}

impl std::ops::Deref for TemplateProject {
    type Target = Project;
    fn deref(&self) -> &Project {
        &self.project
    }
}

impl DeferredDecl {
    #[cfg(test)]
    pub(super) fn identity(&self) -> usize {
        Arc::as_ptr(&self.body) as usize
    }

    pub(super) fn new(mut body: Decl) -> Self {
        let mut files = BTreeMap::new();
        source_spans::declarations(std::slice::from_mut(&mut body), &mut |span| {
            files
                .entry(span.file.clone())
                .or_insert_with(|| span.file.clone());
        });
        let empty = || Expr {
            kind: ExprKind::Bool(false),
            span: body.span.clone(),
        };
        let block = || Block {
            bindings: Vec::new(),
            value: empty(),
            span: body.span.clone(),
        };
        let kind = match &body.kind {
            DeclKind::Enum(constructors) => DeclKind::Enum(constructors.clone()),
            DeclKind::Record { constructor, .. } => DeclKind::Record {
                constructor: constructor.clone(),
                fields: Vec::new(),
            },
            DeclKind::Message(constructors) => DeclKind::Message(
                constructors
                    .iter()
                    .map(|constructor| Constructor {
                        name: constructor.name.clone(),
                        fields: Vec::new(),
                        span: constructor.span.clone(),
                    })
                    .collect(),
            ),
            DeclKind::Param(annotation) => DeclKind::Param(annotation.clone()),
            DeclKind::Const(_, _) => DeclKind::Const(empty(), None),
            DeclKind::Derived(_) => DeclKind::Derived(empty()),
            DeclKind::State { .. } => DeclKind::State {
                domain: None,
                annotation: None,
            },
            DeclKind::Init(_) => DeclKind::Init(Vec::new()),
            DeclKind::Step(_) => DeclKind::Step(Vec::new()),
            DeclKind::Action(_, _) => DeclKind::Action(Vec::new(), Vec::new()),
            DeclKind::Update(_, _) => DeclKind::Update(Vec::new(), Vec::new()),
            DeclKind::Branch(_, _) => DeclKind::Branch(Vec::new(), Vec::new()),
            DeclKind::Fn(_) => DeclKind::Fn(Function {
                parameters: Vec::new(),
                result: None,
                requires: None,
                decreases: None,
                body: block(),
            }),
            DeclKind::Property(kind, _) => DeclKind::Property(kind.clone(), block()),
            DeclKind::Assume(_) => DeclKind::Assume(block()),
            DeclKind::Spec { .. } => DeclKind::Spec {
                alias: None,
                body: None,
                fairness: Vec::new(),
                refinements: Vec::new(),
                symmetry: None,
                runs: Vec::new(),
                constraints: Vec::new(),
                action_constraints: Vec::new(),
                view: None,
                checks: Vec::new(),
            },
            DeclKind::Scenario { .. } => DeclKind::Scenario {
                spec: None,
                values: Vec::new(),
            },
        };
        let header = Decl {
            name: body.name.clone(),
            name_span: body.name_span.clone(),
            type_parameters: Vec::new(),
            kind,
            span: body.span.clone(),
            public: body.public,
            expectations: Vec::new(),
            allowances: Vec::new(),
            env: body.env,
            synthetic_eval: body.synthetic_eval,
            process: None,
        };
        Self {
            body: Arc::new(body),
            header,
            rewrite: Arc::new(RewriteMap::default()),
            files: Arc::new(files),
            instance_init: false,
        }
    }

    pub(super) fn header(&self) -> &Decl {
        &self.header
    }

    pub(super) fn rewrite_all(
        bodies: &[Self],
        outer: &BTreeMap<String, Symbol>,
        values: &BTreeMap<String, Expr>,
        types: &BTreeMap<String, TypeSyntax>,
    ) -> Result<Vec<Self>> {
        let outer = Arc::new(RewriteMap::new(
            outer.clone(),
            values.clone(),
            types.clone(),
        ));
        let mut memo: BTreeMap<usize, Arc<RewriteMap>> = BTreeMap::new();
        bodies
            .iter()
            .map(|body| {
                let mut next = body.clone();
                next.rewrite = if body.rewrite.is_empty() {
                    outer.clone()
                } else if let Some(map) = memo.get(&(Arc::as_ptr(&body.rewrite) as usize)) {
                    map.clone()
                } else {
                    let map = Arc::new(body.rewrite.compose(&outer)?);
                    memo.insert(Arc::as_ptr(&body.rewrite) as usize, map.clone());
                    map
                };
                if let Some(symbol) = outer.symbol(&next.header.name) {
                    next.header.name = symbol.generated.clone();
                }
                next.instance_init = matches!(next.header.kind, DeclKind::Init(_));
                Ok(next)
            })
            .collect()
    }

    pub(super) fn relocate_all(bodies: &[Self], marker: &str, suffix: &str) -> Vec<Self> {
        Self::relocate_with(bodies, &mut |span| {
            span.file = span.file.replace(marker, suffix);
        })
    }

    fn relocate_with(bodies: &[Self], visit: &mut dyn FnMut(&mut Span)) -> Vec<Self> {
        let mut memo: BTreeMap<usize, Arc<BTreeMap<String, String>>> = BTreeMap::new();
        let mut rewrite_memo: BTreeMap<usize, Arc<RewriteMap>> = BTreeMap::new();
        bodies
            .iter()
            .map(|body| {
                #[cfg(test)]
                work::add(work::BODIES_RELOCATED, 1);
                let mut next = body.clone();
                next.files = memo
                    .entry(Arc::as_ptr(&body.files) as usize)
                    .or_insert_with(|| {
                        Arc::new(
                            body.files
                                .iter()
                                .map(|(from, to)| {
                                    let mut span = body.header.span.clone();
                                    span.file = to.clone();
                                    visit(&mut span);
                                    (from.clone(), span.file)
                                })
                                .collect(),
                        )
                    })
                    .clone();
                if body.rewrite.has_syntax() {
                    next.rewrite = rewrite_memo
                        .entry(Arc::as_ptr(&body.rewrite) as usize)
                        .or_insert_with(|| {
                            let mut map = body.rewrite.as_ref().clone();
                            map.relocate(visit);
                            Arc::new(map)
                        })
                        .clone();
                }
                source_spans::declarations(std::slice::from_mut(&mut next.header), visit);
                next
            })
            .collect()
    }

    pub(super) fn materialize(&self) -> Result<Decl> {
        let mut declaration = self.body.as_ref().clone();
        source_spans::declarations(std::slice::from_mut(&mut declaration), &mut |span| {
            if let Some(file) = self.files.get(&span.file) {
                span.file = file.clone();
            }
        });
        if self.rewrite.is_empty() {
            return Ok(declaration);
        }
        let environment = self.rewrite.environment();
        rewrite_declaration_configured(
            declaration,
            &environment,
            &self.rewrite.values,
            &self.rewrite.types,
            None,
            &IndexLift::default(),
        )
    }
}

impl TemplateProject {
    pub(super) fn materialize(&self) -> Result<Project> {
        let mut project = self.project.clone();
        project.declarations.clear();
        let mut initializers = Vec::new();
        for body in &self.bodies {
            let declaration = body.materialize()?;
            if body.instance_init {
                let DeclKind::Init(statements) = declaration.kind else {
                    unreachable!()
                };
                initializers.extend(statements);
            } else {
                project.declarations.push(declaration);
            }
        }
        merge_initializers(&mut project.declarations, initializers);
        Ok(project)
    }

    pub(super) fn relocated(
        &self,
        marker: &str,
        suffix: &str,
        full: bool,
        bodies: bool,
    ) -> Result<Self> {
        let planning_only = !bodies && !full;
        let (bodies, declarations) = if !planning_only {
            let bodies = DeferredDecl::relocate_all(&self.bodies, marker, suffix);
            let declarations = bodies.iter().map(|body| body.header().clone()).collect();
            (bodies, declarations)
        } else {
            let mut declarations = self
                .bodies
                .iter()
                .map(|body| body.header().clone())
                .collect::<Vec<_>>();
            #[cfg(test)]
            work::add(work::HEADERS_RELOCATED, declarations.len());
            source_spans::declarations(&mut declarations, &mut |span| {
                span.file = span.file.replace(marker, suffix);
            });
            (Vec::new(), declarations)
        };
        let mut project = Project {
            declarations,
            sources: self.project.sources.clone(),
            entry: self.project.entry.clone(),
            names: self.project.names.clone(),
        };
        if !planning_only || !project.names.mapped_instances.is_empty() {
            source_spans::names(&mut project.names, &mut |span| {
                span.file = span.file.replace(marker, suffix);
            });
        }
        for source in &mut project.sources {
            if let Some(name) = source.name.strip_suffix(&format!("[{marker}]")) {
                source.name = name.to_string();
            }
        }
        if let Some(name) = project.entry.strip_suffix(&format!("[{marker}]")) {
            project.entry = name.to_string();
        }
        let mut result = Self { project, bodies };
        if full {
            result.project = result.materialize()?;
        }
        Ok(result)
    }
}

pub(super) fn merge_initializers(declarations: &mut Vec<Decl>, initializers: Vec<Stmt>) {
    if initializers.is_empty() {
        return;
    }
    if let Some(init) = declarations
        .iter_mut()
        .find(|decl| matches!(decl.kind, DeclKind::Init(_)))
    {
        let DeclKind::Init(body) = &mut init.kind else {
            unreachable!()
        };
        body.extend(initializers);
    } else {
        let span = initializers[0].span.clone();
        declarations.push(Decl {
            name: "init".into(),
            name_span: span.clone(),
            type_parameters: Vec::new(),
            kind: DeclKind::Init(initializers),
            span,
            public: false,
            expectations: Vec::new(),
            allowances: Vec::new(),
            env: false,
            synthetic_eval: false,
            process: None,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn instance_templates_share_refinement_metadata_and_memoize_source_maps() {
        let declarations =
            parser::parse_module("cell.tal", "pub state value: Int\ninit { value = 0 }\n")
                .unwrap()
                .declarations;
        let shared = SharedDeclarations::from(declarations.clone());
        let mut relocated = shared.clone();
        assert!(Arc::ptr_eq(&shared.0, &relocated.0));
        relocated.relocate(&mut |span| span.file.push_str("[outer]"));
        assert!(Arc::ptr_eq(&shared.0[0].body, &relocated.0[0].body));
        let mut expected = declarations;
        source_spans::declarations(&mut expected, &mut |span| span.file.push_str("[outer]"));
        assert_eq!(
            format!("{:?}", relocated.materialize().unwrap()),
            format!("{expected:?}")
        );
        assert_eq!(shared.materialize().unwrap()[0].span.file, "cell.tal");

        let mut nested = NameTable::default();
        nested.insert_instance("inner".into(), shared.0[0].body.span.clone());
        let mut names = NameTable::default();
        for side in ["left", "right"] {
            names.mapped_instances.insert(
                side.into(),
                MappedTraceInstance {
                    tla_declarations: shared.clone(),
                    tla_names: nested.clone(),
                    ..Default::default()
                },
            );
        }
        source_spans::names(&mut names, &mut |span| span.file.push_str("[outer]"));
        let left = &names.mapped_instances["left"];
        let right = &names.mapped_instances["right"];
        assert_eq!(
            left.tla_names.source_map_identity(),
            right.tla_names.source_map_identity()
        );
        assert_eq!(left.tla_names.instances["inner"].file, "cell.tal[outer]");
        assert!(Arc::ptr_eq(
            &left.tla_declarations.0[0].body,
            &right.tla_declarations.0[0].body
        ));
    }
}
