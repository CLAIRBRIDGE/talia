use super::*;
use alone::check_alone;

mod alone;
mod declarations;
mod fair_path;
mod fair_values;
mod fairness;
mod mappings;
mod prepare;
mod properties;
mod step_frames;

pub(super) fn instantiate_mapped(
    plan: &InstancePlan,
    target: &ModuleData,
    modules: &BTreeMap<String, ModuleData>,
    aliases: &BTreeMap<String, String>,
    symbols: &BTreeMap<String, BTreeMap<String, Symbol>>,
    owner_environment: &Environment,
    names: &mut NameTable,
) -> Result<Vec<Decl>> {
    let (mut context, parameter_values) = MappedContext::prepare(
        plan,
        target,
        modules,
        aliases,
        symbols,
        owner_environment,
        names,
    )?;
    context.emit_parameters(parameter_values);
    context.emit_mappings();
    context.rewrite_declarations()?;
    context.emit_fairness()?;
    context.emit_properties(target)?;
    context.emit_step_frames()?;
    if let (Some(index), Some(domain)) = (&context.index_name, &context.index_domain) {
        let jobs = indexed_jobs(
            plan,
            context.template_declarations,
            index,
            domain,
            context.names,
        );
        context.declarations.extend(jobs);
    }
    if let (Some(index), Some(syntax)) = (&context.index_name, &context.index_type) {
        for declaration in &mut context.declarations {
            type_index_parameter(declaration, index, syntax);
        }
    }
    context
        .names
        .cost_warnings
        .extend(context.update_templates.warnings.into_inner());
    Ok(context.declarations)
}

struct MappedContext<'a> {
    plan: &'a InstancePlan,
    names: &'a mut NameTable,
    template_declarations: &'a [Decl],
    index_name: Option<String>,
    owner_index: Option<String>,
    index_domain: Option<Expr>,
    index_type: Option<TypeSyntax>,
    types: BTreeMap<String, TypeSyntax>,
    state_names: BTreeSet<String>,
    state_domains: BTreeMap<String, Expr>,
    update_templates: UpdateTemplates,
    mappings: BTreeMap<String, Expr>,
    environment: Environment<'a>,
    lift: IndexLift,
    substitutions: BTreeMap<String, Expr>,
    declarations: Vec<Decl>,
}
