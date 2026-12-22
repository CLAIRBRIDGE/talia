use super::*;

mod asserts;
mod declarations;
mod entry_parts;
mod instance_levels;
mod instances;
mod owner_reads;
mod parameter_checks;
mod planning;
mod refinements;
mod symbols;
mod targets;

use entry_parts::{Placed, ReadLater};
#[cfg(feature = "native")]
pub(crate) use parameter_checks::type_only_parameter_check;

pub(super) fn flatten(loader: Loader<'_>, entry: &str) -> Result<Project> {
    let project = flatten_template(loader, entry)?.materialize()?;
    super::assert_jobs::account_mapped_asserts(&project)?;
    Ok(project)
}

pub(super) fn flatten_template(mut loader: Loader<'_>, entry: &str) -> Result<TemplateProject> {
    let template = loader.corpus.is_some();
    if template && let Some(module) = loader.modules.get_mut(entry) {
        binder_names::rename_template_binders(&mut module.parsed.declarations)?;
    }
    let mut context = FlattenContext::register_symbols(loader, entry)?;
    if template {
        context.add_parameter_checks()?;
    }
    context.plan_instances()?;
    context.record_instance_levels();
    context.plan_asserts();
    context.decide_enabled();
    let mut declarations = context.rewrite_declarations()?;
    context.names.record_asserts(&declarations);
    let instances = context.instantiate()?;
    context.read_instance_step_invariants(&mut declarations, &instances)?;
    context.link_refinements(&mut declarations)?;
    if template {
        context.add_constraint_watches(&mut declarations, &instances);
    }
    let mut bodies = declarations
        .into_iter()
        .map(DeferredDecl::new)
        .collect::<Vec<_>>();
    bodies.extend(instances);
    let project = context.finish(bodies.iter().map(|body| body.header().clone()).collect())?;
    Ok(TemplateProject { project, bodies })
}

fn template_of<'a>(plan: &'a InstancePlan, target: &'a ModuleData) -> &'a [Decl] {
    plan.template_declarations
        .as_deref()
        .unwrap_or(&target.parsed.declarations)
}

struct FlattenContext<'provider, 'entry> {
    loader: Loader<'provider>,
    entry: &'entry str,
    names: NameTable,
    symbols: BTreeMap<String, BTreeMap<String, Symbol>>,
    instance_plans: Vec<InstancePlan>,
    instances_by_owner: BTreeMap<String, BTreeMap<String, InstanceRef>>,
    template_targets: BTreeSet<String>,
    entry_parts: BTreeSet<String>,
}

impl FlattenContext<'_, '_> {
    fn add_constraint_watches(&mut self, declarations: &mut Vec<Decl>, instances: &[DeferredDecl]) {
        let source = &self.loader.modules[self.entry].source;
        let text = &source.text;
        let offsets = crate::source_edits::Offsets::new(text);
        let written = |span: &Span| {
            text.get(offsets.byte(span.start)..offsets.byte(span.end))
                .filter(|written| !written.is_empty())
                .map(str::to_string)
        };
        let name = source.name.split('[').next().unwrap_or_default();
        let module = Path::new(name)
            .file_name()
            .map_or(name.to_string(), |file| file.to_string_lossy().into_owned());
        let states = declarations
            .iter()
            .chain(instances.iter().map(DeferredDecl::header))
            .filter(|declaration| matches!(declaration.kind, DeclKind::State { .. }))
            .map(|declaration| declaration.name.clone())
            .collect();
        let watches = watch_declarations(declarations, &states, &self.names, &module, &written);
        for (declaration, shown, watch) in watches {
            let qualified = qualified_name(self.entry, &shown);
            self.names
                .insert(declaration.name.clone(), shown, qualified);
            self.names
                .constraint_watches
                .insert(declaration.name.clone(), watch);
            declarations.push(declaration);
        }
    }

    fn decide_enabled(&mut self) {
        let mut decided = Vec::new();
        for (position, plan) in self.instance_plans.iter().enumerate() {
            if !plan.parsed.mapped {
                continue;
            }
            let modules = &self.loader.modules;
            let owner = enabled_form::Owner {
                declarations: &modules[&plan.owner].parsed.declarations,
                instances: self
                    .instance_plans
                    .iter()
                    .filter(|other| other.owner == plan.owner && !other.parsed.mapped)
                    .map(|other| (other, template_of(other, &modules[&other.target])))
                    .collect(),
            };
            let guards = enabled_form::enabled_guards(
                plan,
                &owner,
                template_of(plan, &modules[&plan.target]),
            );
            decided.push((position, EnabledGuards::new(guards)));
        }
        for (position, guards) in decided {
            let plan = &mut self.instance_plans[position];
            plan.reference.enabled = guards.clone();
            if let Some(reference) = self
                .instances_by_owner
                .get_mut(&plan.owner)
                .and_then(|instances| instances.get_mut(&plan.parsed.name))
            {
                reference.enabled = guards;
            }
        }
    }

    fn finish(mut self, declarations: Vec<Decl>) -> Result<Project> {
        for module in self.loader.modules.values() {
            let text = &module.source.text;
            let offsets = crate::source_edits::Offsets::new(text);
            for declaration in crate::check::authored_syntax_declarations(&module.parsed) {
                crate::check::visit_syntax_declaration(&declaration, &mut |expression| {
                    if let ExprKind::Call(callee, arguments) = &expression.kind
                        && matches!(&callee.kind, ExprKind::Member(namespace, member) if member == "permutations" && matches!(&namespace.kind, ExprKind::Name(name) if name == "list"))
                        && let [argument] = arguments.as_slice()
                        && let Some(written) = text
                            .get(offsets.byte(argument.span.start)..offsets.byte(argument.span.end))
                    {
                        self.names.permutation_arguments.insert(
                            argument.span.clone(),
                            std::sync::Arc::new(written.to_owned()),
                        );
                    }
                });
            }
        }
        let sources = self
            .loader
            .order
            .iter()
            .map(|key| &self.loader.modules[key].source)
            .map(|source| LoadedSource {
                name: source.name.clone(),
                text: source.text.clone(),
                watch_path: source.watch_path.clone(),
                builtin: source.builtin,
            })
            .collect();
        Ok(Project {
            declarations,
            sources,
            entry: self.loader.modules[self.entry].source.name.clone(),
            names: self.names,
        })
    }
}
