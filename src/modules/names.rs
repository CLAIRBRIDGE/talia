use super::*;

#[derive(Clone, Default)]
pub struct NameTable {
    data: std::sync::Arc<NameData>,
}

#[doc(hidden)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NameData {
    pub(crate) permutation_arguments: BTreeMap<Span, std::sync::Arc<String>>,
    pub(crate) cost_warnings: Vec<crate::check::CheckWarning>,
    pub(crate) instance_arguments: Vec<(Span, BTreeSet<String>)>,
    pub(super) display: BTreeMap<String, String>,
    display_index: BTreeMap<String, BTreeSet<String>>,
    qualified_index: BTreeMap<String, BTreeSet<String>>,
    pub(super) qualified: BTreeMap<String, String>,
    pub(super) instances: BTreeMap<String, Span>,
    pub(super) instance_levels: BTreeMap<String, bool>,
    pub(super) generated_aliases: BTreeSet<String>,
    pub(super) action_predicates: BTreeSet<String>,
    pub(super) indexed_temporal_functions: BTreeSet<String>,
    pub(super) reach_functions: BTreeSet<String>,
    pub(super) indexed_properties: BTreeSet<String>,
    pub(super) mapped_instances: BTreeMap<String, MappedTraceInstance>,
    pub(super) mapped_properties: BTreeSet<String>,
    pub(super) mapped_step_frames: BTreeMap<String, String>,
    pub(super) mapped_assert_jobs: BTreeSet<String>,
    pub(super) mapped_assert_owed: BTreeSet<String>,
    pub(super) written_names_checked: bool,
    pub(super) written_name_errors: Vec<(Span, String)>,
    pub(super) mapped_assert_paths: BTreeMap<String, super::assert_jobs::MappedAssertJob>,
    pub(super) indexed_jobs: BTreeMap<String, String>,
    pub(super) indexed_job_labels: BTreeMap<String, String>,
    pub(super) indexed_reaches: super::indexed_reach::IndexedReaches,
    pub(super) assertions: BTreeMap<String, String>,
    pub(super) indexed_action_names: BTreeMap<String, String>,
    pub(super) action_paths: BTreeMap<String, super::action_paths::ActionPath>,
    pub(super) action_parameters: BTreeMap<String, usize>,
    pub(crate) instance_assumptions: BTreeMap<String, InstanceAssumption>,
    pub(super) alone_steps: BTreeMap<String, std::sync::Arc<super::alone_step::AloneStep>>,
    pub(crate) warning_places: BTreeMap<(Span, String), Vec<Span>>,
    pub(super) authored_precedence_rewrites: Option<Vec<crate::check::PrecedenceRewrite>>,
    pub(super) constraint_watches: BTreeMap<String, super::ConstraintWatch>,
}

impl std::ops::Deref for NameTable {
    type Target = NameData;
    fn deref(&self) -> &NameData {
        &self.data
    }
}
impl std::ops::DerefMut for NameTable {
    fn deref_mut(&mut self) -> &mut NameData {
        std::sync::Arc::make_mut(&mut self.data)
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct MappedTraceInstance {
    pub indexed: Vec<bool>,
    pub states: Vec<(String, String, String)>,
    pub parameters: Vec<(String, String, String)>,
    pub tla_declarations: super::deferred::SharedDeclarations,
    pub tla_names: NameTable,
    pub symmetry_mappings: Vec<Expr>,
    pub symmetry_fairness: BTreeMap<String, Vec<Expr>>,
}

impl PartialEq for MappedTraceInstance {
    fn eq(&self, other: &Self) -> bool {
        self.indexed == other.indexed
            && self.states == other.states
            && self.parameters == other.parameters
    }
}

impl Eq for MappedTraceInstance {}

impl NameTable {
    pub(super) fn source_map_identity(&self) -> usize {
        std::sync::Arc::as_ptr(&self.data) as usize
    }

    pub(crate) fn without_mapped_instances(&self) -> Self {
        Self::from_data(NameData {
            permutation_arguments: self.permutation_arguments.clone(),
            cost_warnings: self.cost_warnings.clone(),
            instance_arguments: Vec::new(),
            display: self.display.clone(),
            display_index: self.display_index.clone(),
            qualified_index: self.qualified_index.clone(),
            qualified: self.qualified.clone(),
            instances: self.instances.clone(),
            instance_levels: self.instance_levels.clone(),
            generated_aliases: self.generated_aliases.clone(),
            action_predicates: self.action_predicates.clone(),
            indexed_temporal_functions: self.indexed_temporal_functions.clone(),
            reach_functions: self.reach_functions.clone(),
            indexed_properties: self.indexed_properties.clone(),
            mapped_instances: BTreeMap::new(),
            mapped_properties: self.mapped_properties.clone(),
            mapped_step_frames: self.mapped_step_frames.clone(),
            mapped_assert_jobs: self.mapped_assert_jobs.clone(),
            mapped_assert_owed: self.mapped_assert_owed.clone(),
            written_names_checked: self.written_names_checked,
            written_name_errors: self.written_name_errors.clone(),
            mapped_assert_paths: self.mapped_assert_paths.clone(),
            indexed_jobs: self.indexed_jobs.clone(),
            indexed_job_labels: self.indexed_job_labels.clone(),
            indexed_reaches: self.indexed_reaches.clone(),
            assertions: self.assertions.clone(),
            indexed_action_names: self.indexed_action_names.clone(),
            action_paths: self.action_paths.clone(),
            action_parameters: self.action_parameters.clone(),
            instance_assumptions: self.instance_assumptions.clone(),
            alone_steps: self.alone_steps.clone(),
            warning_places: self.warning_places.clone(),
            authored_precedence_rewrites: self.authored_precedence_rewrites.clone(),
            constraint_watches: self.constraint_watches.clone(),
        })
    }

    fn from_data(data: NameData) -> Self {
        Self {
            data: std::sync::Arc::new(data),
        }
    }

    pub(super) fn include_generated_names(&mut self, other: &Self) {
        self.permutation_arguments.extend(
            other
                .permutation_arguments
                .iter()
                .map(|(span, text)| (span.clone(), text.clone())),
        );
        for (generated, display) in &other.display {
            if !self.display.contains_key(generated) {
                self.set_display(generated.clone(), display.clone());
            }
        }
        for (generated, qualified) in &other.qualified {
            if !self.qualified.contains_key(generated) {
                self.set_qualified(generated.clone(), qualified.clone());
            }
        }
        self.generated_aliases
            .extend(other.generated_aliases.iter().cloned());
        self.action_predicates
            .extend(other.action_predicates.iter().cloned());
        self.indexed_temporal_functions
            .extend(other.indexed_temporal_functions.iter().cloned());
        self.reach_functions
            .extend(other.reach_functions.iter().cloned());
        self.indexed_properties
            .extend(other.indexed_properties.iter().cloned());
        self.mapped_properties
            .extend(other.mapped_properties.iter().cloned());
        self.mapped_assert_jobs
            .extend(other.mapped_assert_jobs.iter().cloned());
        for (job, paths) in &other.mapped_assert_paths {
            self.mapped_assert_paths
                .entry(job.clone())
                .or_insert_with(|| paths.clone());
        }
        let data: &mut NameData = self;
        for (target, source) in [
            (&mut data.mapped_step_frames, &other.mapped_step_frames),
            (&mut data.indexed_jobs, &other.indexed_jobs),
            (&mut data.indexed_job_labels, &other.indexed_job_labels),
        ] {
            target.extend(source.iter().map(|(a, b)| (a.clone(), b.clone())));
        }
        for (generated, display) in &other.indexed_action_names {
            self.indexed_action_names
                .entry(generated.clone())
                .or_insert_with(|| display.clone());
        }
        for (generated, path) in &other.action_paths {
            self.action_paths
                .entry(generated.clone())
                .or_insert_with(|| path.clone());
        }
    }

    pub fn identity(declarations: &[Decl]) -> Self {
        let mut table = Self::default();
        for declaration in declarations {
            table.insert(
                declaration.name.clone(),
                declaration.name.clone(),
                declaration.name.clone(),
            );
            match &declaration.kind {
                DeclKind::Enum(constructors) => {
                    for constructor in constructors {
                        table.insert(
                            constructor.clone(),
                            constructor.clone(),
                            constructor.clone(),
                        );
                    }
                }
                DeclKind::Record { constructor, .. } => {
                    table.insert(
                        constructor.clone(),
                        constructor.clone(),
                        constructor.clone(),
                    );
                }
                DeclKind::Message(constructors) => {
                    for constructor in constructors {
                        table.insert(
                            constructor.name.clone(),
                            constructor.name.clone(),
                            constructor.name.clone(),
                        );
                    }
                }
                _ => {}
            }
        }
        table
    }

    pub(super) fn insert(&mut self, generated: String, display: String, qualified: String) {
        self.set_display(generated.clone(), display);
        self.set_qualified(generated, qualified);
    }

    fn set_display(&mut self, generated: String, display: String) {
        if let Some(old) = self.display.insert(generated.clone(), display.clone()) {
            let names = self.display_index.get_mut(&old).expect("indexed display");
            names.remove(&generated);
            if names.is_empty() {
                self.display_index.remove(&old);
            }
        }
        self.display_index
            .entry(display)
            .or_default()
            .insert(generated);
    }

    fn set_qualified(&mut self, generated: String, qualified: String) {
        if let Some(old) = self.qualified.insert(generated.clone(), qualified.clone()) {
            let names = self
                .qualified_index
                .get_mut(&old)
                .expect("indexed qualified name");
            names.remove(&generated);
            if names.is_empty() {
                self.qualified_index.remove(&old);
            }
        }
        self.qualified_index
            .entry(qualified)
            .or_default()
            .insert(generated);
    }

    pub(super) fn remove_name(&mut self, generated: &str) {
        if let Some(old) = self.display.remove(generated) {
            let names = self.display_index.get_mut(&old).expect("indexed display");
            names.remove(generated);
            if names.is_empty() {
                self.display_index.remove(&old);
            }
        }
        if let Some(old) = self.qualified.remove(generated) {
            let names = self
                .qualified_index
                .get_mut(&old)
                .expect("indexed qualified name");
            names.remove(generated);
            if names.is_empty() {
                self.qualified_index.remove(&old);
            }
        }
    }

    pub(super) fn generated_for_qualified(&self, qualified: &str) -> Option<&String> {
        self.qualified_index.get(qualified)?.first()
    }

    pub(crate) fn authored_precedence_rewrites(
        &self,
    ) -> Option<&[crate::check::PrecedenceRewrite]> {
        self.authored_precedence_rewrites.as_deref()
    }

    pub(crate) fn take_authored_precedence_rewrites(
        &mut self,
    ) -> Option<Vec<crate::check::PrecedenceRewrite>> {
        self.authored_precedence_rewrites.take()
    }

    pub(crate) fn insert_generated(&mut self, generated: String, display: String) {
        self.insert(generated, display.clone(), display);
    }

    pub(crate) fn insert_generated_alias(&mut self, generated: String, display: String) {
        let data: &mut NameData = self;
        if let Some(names) = data.display_index.get(&display) {
            data.generated_aliases.extend(names.iter().cloned());
        }
        data.generated_aliases.insert(generated.clone());
        self.insert(generated, display.clone(), display);
    }

    pub(crate) fn insert_core(
        &mut self,
        generated: impl Into<String>,
        display: impl Into<String>,
        qualified: impl Into<String>,
    ) {
        self.insert(generated.into(), display.into(), qualified.into());
    }

    pub(super) fn insert_instance(&mut self, name: String, span: Span) {
        self.instances.insert(name, span);
    }

    pub(crate) fn written_names_checked(&self) -> bool {
        self.written_names_checked
    }

    pub(crate) fn first_written_name_error(&self) -> Option<crate::ast::Diagnostic> {
        self.written_name_errors
            .first()
            .map(|(span, message)| span.error(message.clone()))
    }

    pub(crate) fn instances(&self) -> impl Iterator<Item = (&str, &Span)> {
        self.instances
            .iter()
            .map(|(name, span)| (name.as_str(), span))
    }

    pub(super) fn insert_action_predicate(&mut self, name: String) {
        self.action_predicates.insert(name);
    }

    pub(crate) fn is_action_predicate(&self, name: &str) -> bool {
        self.action_predicates.contains(name)
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn fairness_action_name<'a>(&'a self, generated: &'a str) -> &'a str {
        self.indexed_action_names
            .get(generated)
            .map(String::as_str)
            .unwrap_or_else(|| self.display(generated))
    }

    pub(crate) fn is_indexed_temporal_function(&self, name: &str) -> bool {
        self.indexed_temporal_functions.contains(name)
    }

    pub(crate) fn is_indexed_property(&self, name: &str) -> bool {
        self.indexed_properties.contains(name)
    }

    pub(crate) fn mapped_instances(&self) -> impl Iterator<Item = (&str, &MappedTraceInstance)> {
        self.mapped_instances
            .iter()
            .map(|(name, instance)| (name.as_str(), instance))
    }

    pub(crate) fn mapped_symmetry_expressions<'a>(
        &'a self,
        instance: &str,
        abstract_spec: &str,
    ) -> impl Iterator<Item = &'a Expr> {
        let mapped = self.mapped_instances.get(instance);
        mapped
            .into_iter()
            .flat_map(|mapped| mapped.symmetry_mappings.iter())
            .chain(
                mapped
                    .into_iter()
                    .flat_map(move |mapped| mapped.symmetry_fairness.get(abstract_spec))
                    .flatten(),
            )
    }

    pub(crate) fn is_mapped_property(&self, name: &str) -> bool {
        self.mapped_properties.contains(name)
    }

    pub(crate) fn mapped_step_frame(&self, name: &str) -> Option<&str> {
        self.mapped_step_frames.get(name).map(String::as_str)
    }

    pub(crate) fn is_mapped_step_frame(&self, name: &str) -> bool {
        self.mapped_step_frames.values().any(|frame| frame == name)
    }

    pub fn short<'a>(&'a self, generated: &'a str) -> &'a str {
        self.display
            .get(generated)
            .map(String::as_str)
            .unwrap_or_else(|| generated_names::authored_name(generated))
    }

    pub fn display<'a>(&'a self, generated: &'a str) -> &'a str {
        let short = self.short(generated);
        if self.generated_aliases.contains(generated) {
            return short;
        }
        if self
            .display_index
            .get(short)
            .is_some_and(|names| names.len() > 1)
        {
            self.qualified(generated)
        } else {
            short
        }
    }

    pub fn qualified<'a>(&'a self, generated: &'a str) -> &'a str {
        self.qualified
            .get(generated)
            .map(String::as_str)
            .unwrap_or(generated)
    }

    pub fn written<'a>(&'a self, generated: &'a str) -> &'a str {
        self.qualified(generated)
            .strip_prefix("talia.")
            .unwrap_or(generated)
    }

    pub fn resolve<'a>(
        &self,
        requested: &str,
        candidates: impl IntoIterator<Item = &'a str>,
    ) -> std::result::Result<Option<String>, Vec<String>> {
        let matches = candidates
            .into_iter()
            .filter(|candidate| {
                self.short(candidate) == requested || self.qualified(candidate) == requested
            })
            .map(str::to_string)
            .collect::<Vec<_>>();
        match matches.as_slice() {
            [] => Ok(None),
            [only] => Ok(Some(only.clone())),
            _ => Err(matches
                .iter()
                .map(|name| self.qualified(name).to_string())
                .collect()),
        }
    }
}

impl PartialEq for NameTable {
    fn eq(&self, other: &Self) -> bool {
        self.data == other.data
    }
}
impl Eq for NameTable {}
impl std::fmt::Debug for NameTable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NameTable")
            .field("display", &self.display)
            .field("qualified", &self.qualified)
            .field("instances", &self.instances)
            .field("generated_aliases", &self.generated_aliases)
            .field("action_predicates", &self.action_predicates)
            .field(
                "indexed_temporal_functions",
                &self.indexed_temporal_functions,
            )
            .field("reach_functions", &self.reach_functions)
            .field("indexed_properties", &self.indexed_properties)
            .field("mapped_instances", &self.mapped_instances)
            .field("mapped_properties", &self.mapped_properties)
            .field("mapped_step_frames", &self.mapped_step_frames)
            .field("mapped_assert_jobs", &self.mapped_assert_jobs)
            .field("mapped_assert_owed", &self.mapped_assert_owed)
            .field("mapped_assert_paths", &self.mapped_assert_paths)
            .field("indexed_jobs", &self.indexed_jobs)
            .field("indexed_action_names", &self.indexed_action_names)
            .field("action_paths", &self.action_paths)
            .field("action_parameters", &self.action_parameters)
            .field(
                "authored_precedence_rewrites",
                &self.authored_precedence_rewrites,
            )
            .finish()
    }
}
