use super::ast::{Def, DefBody, Expr, Instance, Kind, Module, Unit};
use super::cfg::{self, Cfg};
use super::instance_enabled::Site;
use super::sources::{self, Read, Source};
use super::{Place, Refusal, lexer, parser::Parser};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs,
    path::Path,
};
pub struct Model {
    pub(super) checked: super::semantic::checked::CheckedGraph,
    pub(super) local_instances: super::instance_local::Sites,
    pub(super) enabled_variables: super::instance_enabled::Variables,
    pub root_place: Place,
    pub module: String,
    pub cfg_stem: String,
    pub defs: BTreeMap<String, Def>,
    pub def_order: Vec<String>,
    pub constants: Vec<(String, usize, Place)>,
    pub variables: Vec<(String, Place)>,
    pub assumes: Vec<(Option<String>, Expr)>,
    pub computed: Vec<(String, Expr)>,
    pub standard: BTreeSet<String>,
    pub cfg: Cfg,
    pub init_call: Option<Expr>,
    pub next_call: Option<Expr>,
    pub instances: Vec<(String, HashMap<String, String>, Vec<String>)>,
    pub declared: Vec<super::annot::Declared>,
    pub measures: BTreeMap<String, Expr>,
    pub sources: BTreeMap<String, Read>,
    pub notes: Vec<String>,
    pub warnings: Vec<super::Warning>,
    pub tr1: Vec<super::rule_tr1::Tr1>,
    pub tr2: Vec<super::rule_tr2::Tr2>,
    pub transfer: bool,
    pub(super) inst_params: super::inst_param::Admitted,
}
pub fn load(tla: &Path, cfg_path: &Path) -> Result<Model, Refusal> {
    let display = |path: &Path| path.display().to_string();
    let cfg_text = fs::read_to_string(cfg_path).map_err(|error| {
        Refusal::syntax(
            Place::new(&display(cfg_path), 1, 1),
            &format!("cannot read the cfg: {error}"),
        )
    })?;
    let cfg = cfg::parse(&display(cfg_path), &cfg_text)?;
    let folder = tla.parent().unwrap_or(Path::new("."));
    let (root, root_declared, root_read) = read_module(&sources::root(tla)?, folder)?;
    let mut model = Model {
        checked: super::semantic::checked::CheckedGraph::seal(tla),
        local_instances: super::instance_local::Sites::default(),
        enabled_variables: BTreeMap::new(),
        root_place: root.at.clone(),
        module: root.name.clone(),
        cfg_stem: cfg_path
            .file_stem()
            .map(|stem| stem.to_string_lossy().into_owned())
            .unwrap_or_default(),
        defs: BTreeMap::new(),
        def_order: Vec::new(),
        constants: Vec::new(),
        variables: Vec::new(),
        assumes: Vec::new(),
        computed: Vec::new(),
        standard: BTreeSet::new(),
        init_call: None,
        next_call: None,
        instances: Vec::new(),
        declared: root_declared,
        measures: BTreeMap::new(),
        notes: Vec::new(),
        warnings: Vec::new(),
        tr1: Vec::new(),
        tr2: Vec::new(),
        transfer: false,
        inst_params: Default::default(),
        sources: BTreeMap::from([(root.name.clone(), root_read)]),
        cfg,
    };
    super::semantic::boundary::refuse_errors(&model.checked)?;
    let call = |entry: &Option<(String, Place)>| {
        entry
            .as_ref()
            .map(|(name, at)| Expr::new(Kind::Name(name.clone(), Vec::new()), at.clone()))
    };
    model.init_call = call(&model.cfg.init);
    model.next_call = call(&model.cfg.next);
    let mut seen = BTreeSet::new();
    add_module(&mut model, root, folder, &mut seen)?;
    super::table_keys::after_load(&mut model, tla, folder)?;
    #[cfg(test)]
    super::semantic::observe::complete();
    model.checked.boundary = Some(super::semantic::bindings::bound(&model));
    super::annot::measures(&mut model)?;
    super::scoped::substitutions(&mut model)?;
    super::inst_param::rewrite(&mut model)?;
    super::tuple_dom::rewrite(&mut model);
    let overridden: Vec<String> = model
        .cfg
        .constants
        .iter()
        .filter_map(|entry| match entry {
            cfg::Constant::Value(name, _, _) => Some(name.clone()),
            cfg::Constant::Replace(..) => None,
        })
        .filter(|name| model.defs.contains_key(name))
        .filter(|name| {
            !model
                .constants
                .iter()
                .any(|(constant, _, _)| constant == name)
        })
        .collect();
    for name in overridden {
        let def = model.defs.remove(&name).expect("a definition");
        if !def.params.is_empty() {
            return Err(Refusal::unsupported(
                def.at,
                "a cfg value for an operator with parameters",
            ));
        }
        model.def_order.retain(|known| known != &name);
        model.constants.push((name, 0, def.at));
    }
    super::community::recognize(&mut model)?;
    super::annot::check_model(&model)?;
    super::expand::expand_model(&mut model)?;
    super::annot::check_model(&model)?;
    super::shadow::rename(&mut model);
    super::java_out::leave_out(&mut model)?;
    super::cfg_check::check(&mut model)?;
    Ok(model)
}
fn read_module(
    source: &Source,
    folder: &Path,
) -> Result<(Module, Vec<super::annot::Declared>, Read), Refusal> {
    let text = super::files::module_text(&source.text, source.select.as_deref())
        .unwrap_or_else(|| source.text.clone());
    let tokens = lexer::lex(&source.file, &text)?;
    let mut module = Parser::new(&source.file, tokens.clone()).module()?;
    #[cfg(test)]
    super::semantic::observe::module(&module);
    super::table_keys::key_module(&mut module, folder);
    let declared = match source.origin {
        sources::Origin::Shipped => Vec::new(),
        _ => {
            let folder = Path::new(&source.file).parent().unwrap_or(Path::new("."));
            super::annot::module_annotations(&source.file, &tokens, &module, folder)?
        }
    };
    let read = sources::record(source, &module, &text);
    Ok((module, declared, read))
}
pub(super) fn is_standard(name: &str) -> bool {
    sources::TABLE_MODULES.contains(&name)
}
fn selected_standard(name: &str) -> bool {
    #[cfg(test)]
    super::semantic::observe::standard(name, is_standard(name));
    is_standard(name)
}
pub(super) fn skipped_assumes(model: &mut Model, module: &str, places: &[Place]) {
    for at in places {
        if model.warnings.iter().any(|warning| warning.at == *at) {
            continue;
        }
        model.warnings.push(super::Warning {
            at: at.clone(),
            lines: vec![
                format!("this ASSUME of the module {module} enters the spec through an INSTANCE."),
                "TLC does not check the ASSUME of an instanced module.".into(),
                "Talia did not check it either.".into(),
            ],
        });
    }
}
fn same_names(instance: &Instance) -> bool {
    instance.with.iter().all(|(parameter, value)| {
        matches!(&value.kind, Kind::Name(name, args) if name == parameter && args.is_empty())
    })
}
pub(super) fn instanced_module(
    instance: &Instance,
    folder: &Path,
    model: &mut Model,
    depth: usize,
) -> Result<Module, Refusal> {
    let source = sources::find(folder, &instance.module, "INSTANCE", &instance.at)?;
    let module = read_instanced(&source, model, folder, depth)?;
    let module = flatten(module, folder, model, &mut BTreeSet::new(), depth)?;
    let mut module = inner_instances(module, folder, model, depth)?;
    super::instance_local::guard(&mut module, instance, &model.local_instances)?;
    Ok(module)
}
fn read_instanced(
    source: &Source,
    model: &mut Model,
    folder: &Path,
    depth: usize,
) -> Result<Module, Refusal> {
    let (module, declared, read) = read_module(source, folder)?;
    super::instance_local::capture(&module, &mut model.local_instances)?;
    let first = declared.first().map(|item| item.at.clone()).or_else(|| {
        module.units.iter().find_map(|unit| match unit {
            Unit::Def(def) => super::cast::first_cast_def(def),
            Unit::Assume(_, e) => super::cast::first_cast(e),
            Unit::Instance(instance) => instance
                .with
                .iter()
                .find_map(|(_, value)| super::cast::first_cast(value)),
            _ => None,
        })
    });
    if let Some(first) = first
        && !model.transfer
    {
        return Err(Refusal::unsupported(
            first,
            "a @talia annotation in a module instanced with a name, with a substitution other than the same name, or by LOCAL INSTANCE (not supported for this INSTANCE)",
        ));
    }
    for item in declared {
        if !model.declared.iter().any(|known| known.at == item.at) {
            model.declared.push(item);
        }
    }
    model.sources.entry(module.name.clone()).or_insert(read);
    super::local::localize(module, folder, model, depth)
}
fn add_module(
    model: &mut Model,
    module: Module,
    folder: &Path,
    seen: &mut BTreeSet<String>,
) -> Result<(), Refusal> {
    if !seen.insert(module.name.clone()) {
        return Ok(());
    }
    super::instance_local::capture(&module, &mut model.local_instances)?;
    let mut module = if module.name == model.module {
        module
    } else {
        super::local::localize(module, folder, model, 0)?
    };
    for (name, place) in &module.extends {
        if selected_standard(name) {
            model.standard.insert(name.clone());
            continue;
        }
        if name == "Reals" {
            return Err(Refusal::unsupported(
                place.clone(),
                "the module Reals (census MOD6)",
            ));
        }
        let source = sources::find(folder, name, "EXTENDS", place)?;
        let (extended, declared, read) = read_module(&source, folder)?;
        model.sources.entry(extended.name.clone()).or_insert(read);
        model.declared.extend(declared);
        add_module(model, extended, folder, seen)?;
    }
    super::instance_enabled::mark_extended(&mut module, &mut model.enabled_variables)?;
    for unit in module.units {
        match unit {
            Unit::Constants(names) => model.constants.extend(names),
            Unit::Variables(names) => model.variables.extend(names),
            Unit::Def(def) => match &def.body {
                DefBody::Instance(instance)
                    if def.params.is_empty() && !selected_standard(&instance.module) =>
                {
                    let (instance, site) = (instance.clone(), Site::Named);
                    add_instance(model, &instance, Some(&def.name), folder, site)?;
                }
                _ => {
                    let mut def = def;
                    super::inst_param::add(model, &def, folder)?;
                    super::let_inst::lift(model, &mut def, folder)?;
                    for lifted in super::let_rec::lift(&mut def)? {
                        insert_def(model, lifted)?;
                    }
                    insert_def(model, def)?
                }
            },
            Unit::Assume(name, expr) => {
                if let Some(name) = &name {
                    insert_def(
                        model,
                        Def {
                            name: name.clone(),
                            params: Vec::new(),
                            body: DefBody::Expr(expr.clone()),
                            at: expr.at.clone(),
                            symbol: false,
                            recursive: false,
                            local: false,
                        },
                    )?;
                }
                model.assumes.push((name, expr));
            }
            Unit::Instance(instance) if selected_standard(&instance.module) => {
                model.standard.insert(instance.module);
            }
            Unit::Instance(inst) => add_instance(model, &inst, None, folder, Site::Unnamed)?,
            Unit::Unsupported(construct, place) => {
                return Err(Refusal::unsupported(place, &construct));
            }
            Unit::Skipped => {}
        }
    }
    Ok(())
}
fn insert_def(model: &mut Model, def: Def) -> Result<(), Refusal> {
    if let Some(previous) = model.defs.get(&def.name) {
        let same = previous.at == def.at
            && previous.params == def.params
            && format!("{:?}", previous.body) == format!("{:?}", def.body);
        if same {
            return Ok(());
        }
        return Err(Refusal::unsupported(
            def.at.clone(),
            &format!(
                "a second definition of {} (first at {})",
                def.name, previous.at
            ),
        ));
    }
    model.def_order.push(def.name.clone());
    model.defs.insert(def.name.clone(), def);
    Ok(())
}
pub(super) fn add_instance(
    model: &mut Model,
    instance: &Instance,
    prefix: Option<&str>,
    folder: &Path,
    site: Site,
) -> Result<(), Refusal> {
    let outer = model.transfer;
    model.transfer = prefix.is_none() && same_names(instance);
    let module = instanced_module(instance, folder, model, 0);
    model.transfer = outer;
    let module = module?;
    let name = module.name.clone();
    let added = super::instance::instantiate(module, instance, prefix, site)?;
    skipped_assumes(model, &name, &added.skipped);
    let names = added.defs.iter().map(|def| def.name.clone()).collect();
    model.instances.push((name, added.renames, names));
    for mut def in added.defs {
        for lifted in super::let_rec::lift(&mut def)? {
            insert_def(model, lifted)?;
        }
        insert_def(model, def)?;
    }
    model.assumes.extend(added.assumes);
    Ok(())
}
fn inner_instances(
    module: Module,
    folder: &Path,
    model: &mut Model,
    depth: usize,
) -> Result<Module, Refusal> {
    let mut units = Vec::new();
    for unit in module.units {
        let (instance, prefix) = match &unit {
            Unit::Instance(instance) => (instance.clone(), None),
            Unit::Def(def) => match &def.body {
                DefBody::Instance(instance) if def.params.is_empty() => {
                    (instance.clone(), Some(def.name.clone()))
                }
                _ => {
                    units.push(unit);
                    continue;
                }
            },
            _ => {
                units.push(unit);
                continue;
            }
        };
        if selected_standard(&instance.module) {
            if prefix.is_some() {
                units.push(unit);
            } else {
                model.standard.insert(instance.module);
            }
            continue;
        }
        if depth > 8 {
            return Err(Refusal::unsupported(
                instance.at.clone(),
                "INSTANCE nested more than 8 deep",
            ));
        }
        let outer = model.transfer;
        model.transfer = outer && prefix.is_none() && same_names(&instance);
        let inner = instanced_module(&instance, folder, model, depth + 1);
        model.transfer = outer;
        let inner = inner?;
        let inner_name = inner.name.clone();
        let added =
            super::instance::instantiate(inner, &instance, prefix.as_deref(), Site::Nested)?;
        skipped_assumes(model, &inner_name, &added.skipped);
        units.extend(added.defs.into_iter().map(Unit::Def));
        units.extend(
            added
                .assumes
                .into_iter()
                .map(|(name, expr)| Unit::Assume(name, expr)),
        );
    }
    Ok(Module { units, ..module })
}
fn flatten(
    module: Module,
    folder: &Path,
    model: &mut Model,
    seen: &mut BTreeSet<String>,
    depth: usize,
) -> Result<Module, Refusal> {
    let mut units = Vec::new();
    for (name, place) in &module.extends {
        if selected_standard(name) {
            model.standard.insert(name.clone());
            continue;
        }
        if !seen.insert(name.clone()) {
            continue;
        }
        let source = sources::find(folder, name, "EXTENDS", place)?;
        let inner = read_instanced(&source, model, folder, depth)?;
        let inner = flatten(inner, folder, model, seen, depth)?;
        units.extend(inner.units);
    }
    units.extend(module.units);
    let mut module = Module { units, ..module };
    super::instance_enabled::mark_extended(&mut module, &mut model.enabled_variables)?;
    Ok(module)
}
