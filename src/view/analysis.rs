use super::*;

#[path = "machine_edges.rs"]
mod machine_edges;

#[path = "analysis_names.rs"]
mod names;
use names::{property_names, type_text};

pub fn analyze(checked: &Checked, source: &[Decl]) -> ModelView {
    analyze_scenario(checked, source, None, &[])
}

pub fn analyze_scenario(
    checked: &Checked,
    source: &[Decl],
    selected_scenario: Option<&str>,
    files: &[(&str, &str)],
) -> ModelView {
    let resolved = resolve::resolve(checked).ok();
    analyze_resolved(checked, source, selected_scenario, resolved.as_ref(), files)
}

pub(crate) fn analyze_resolved(
    checked: &Checked,
    source: &[Decl],
    selected_scenario: Option<&str>,
    resolved: Option<&core::Model>,
    files: &[(&str, &str)],
) -> ModelView {
    let expander = resolved.map(Expander::new);
    let access = resolved
        .zip(expander.as_ref())
        .map(|(model, expander)| AccessIndex::new(model, expander));
    let mut authored_actions = BTreeMap::new();
    let mut authored_states = BTreeMap::new();
    let mut authored_enums = BTreeMap::new();
    let mut authored_messages = BTreeMap::new();
    for declaration in source {
        match &declaration.kind {
            DeclKind::Action(parameters, _) => {
                authored_actions
                    .entry(declaration.name.as_str())
                    .or_insert(parameters);
            }
            DeclKind::State { .. } => {
                authored_states
                    .entry(declaration.name.as_str())
                    .or_insert(declaration);
            }
            DeclKind::Enum(..) => {
                authored_enums
                    .entry(declaration.name.as_str())
                    .or_insert(declaration);
            }
            DeclKind::Message(..) => {
                authored_messages
                    .entry(declaration.name.as_str())
                    .or_insert(declaration);
            }
            _ => {}
        }
    }
    let state_variables: Vec<_> = checked
        .declarations
        .iter()
        .filter(|declaration| matches!(declaration.kind, DeclKind::State { .. }))
        .map(|declaration| declaration.name.clone())
        .collect();
    let state_names: BTreeSet<_> = state_variables.iter().cloned().collect();
    let structural = structure::Index::new(source);
    let actions: Vec<ActionSummary> = checked
        .declarations
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::Action(parameters, _) => {
                let (reads, writes) = access
                    .as_ref()
                    .and_then(|index| {
                        index
                            .action(&declaration.name)
                            .map(|id| index.accesses(id).clone())
                    })
                    .unwrap_or_default();
                let authored = authored_actions
                    .get(declaration.name.as_str())
                    .copied()
                    .unwrap_or(parameters);
                Some(ActionSummary {
                    name: declaration.name.clone(),
                    parameters: authored
                        .iter()
                        .map(|parameter| parameter.name.clone())
                        .collect(),
                    parameter_types: authored
                        .iter()
                        .map(|parameter| parameter.annotation.as_ref().map(type_text))
                        .collect(),
                    env: declaration.env,
                    reads: reads.into_iter().collect(),
                    writes: writes.into_iter().collect(),
                    edges: structural.action_edges(&declaration.name).to_vec(),
                    card: card::action_card(source, &declaration.name),
                    source: declaration.span.clone(),
                })
            }
            _ => None,
        })
        .collect();

    let init = checked
        .declarations
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Init(body) => Some(body.as_slice()),
            _ => None,
        });
    let mut path_memo = BTreeMap::new();
    let action_paths = actions
        .iter()
        .map(|action| {
            let paths = resolved
                .as_ref()
                .and_then(|model| {
                    let index = access.as_ref().unwrap();
                    index
                        .action(&action.name)
                        .map(|body| resolved_paths(model, body, index, &mut path_memo))
                })
                .unwrap_or_default();
            let paths = if paths.is_empty() {
                vec![ResolvedPath::default()]
            } else {
                paths
            };
            paths
                .into_iter()
                .map(|path| {
                    let grouping = path
                        .origin
                        .as_ref()
                        .and_then(|origin| structural.edge_at(origin).cloned());
                    (path, grouping)
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let mut owners: Vec<(String, Span, Vec<(ResolvedPath, Option<structure::Edge>)>)> = actions
        .iter()
        .zip(action_paths)
        .map(|(action, paths)| (action.name.clone(), action.source.clone(), paths))
        .collect();
    if let (Some(model), Some(index)) = (resolved.as_ref(), access.as_ref()) {
        let names: BTreeSet<&str> = actions.iter().map(|action| action.name.as_str()).collect();
        let step_source = checked.declarations.iter().find_map(|declaration| {
            matches!(declaration.kind, DeclKind::Step(_)).then(|| declaration.span.clone())
        });
        for paths in step_paths(model, index, &names) {
            let paths = paths
                .into_iter()
                .map(|path| {
                    let grouping = path
                        .origin
                        .as_ref()
                        .and_then(|origin| structural.edge_at(origin).cloned());
                    (path, grouping)
                })
                .collect::<Vec<_>>();
            let source = step_source
                .clone()
                .or_else(|| paths.first().and_then(|(path, _)| path.origin.clone()));
            if let Some(source) = source {
                owners.push(("step".into(), source, paths));
            }
        }
    }
    let build = |state: &String, machine: tags::Machine| {
        let tags::Machine {
            kind,
            name: enum_name,
            nodes,
            map,
        } = machine;
        let declaration = *authored_states.get(state.as_str())?;
        let authored_types = if kind == MachineKind::Enum {
            &authored_enums
        } else {
            &authored_messages
        };
        let node_source = authored_types
            .get(enum_name.as_str())
            .map(|declaration| declaration.span.clone())
            .unwrap_or_else(|| declaration.span.clone());
        let instances = if map {
            instance_display(source, declaration, selected_scenario)
        } else {
            scalar_display()
        };
        let scenario_instances = if map {
            source
                .iter()
                .filter_map(|scenario| match &scenario.kind {
                    DeclKind::Scenario { .. } => Some(ScenarioInstances {
                        scenario: scenario.name.clone(),
                        display: instance_display(source, declaration, Some(&scenario.name)),
                    }),
                    _ => None,
                })
                .collect()
        } else {
            Vec::new()
        };
        let variants = nodes;
        let variant_names: BTreeSet<_> = variants.iter().cloned().collect();
        let fallback = tags::Machine {
            kind,
            name: enum_name.clone(),
            nodes: variants.clone(),
            map,
        };
        let initial = init
            .into_iter()
            .flat_map(|body| init_updates(body))
            .filter(|update| target_name(&update.target) == Some(state.as_str()))
            .filter_map(|update| match kind {
                MachineKind::Enum => direct_variant(&update.value, &variant_names),
                _ => tags::direct_tag(&update.value, &variant_names),
            })
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let mut edges = BTreeSet::new();
        if let (Some(resolved), Some(expander)) = (resolved.as_ref(), expander.as_ref()) {
            let rule = machine_edges::Rule {
                model: resolved,
                expander,
                state,
                kind,
                variants: &variant_names,
                machine: &fallback,
            };
            for (name, action_source, paths) in &owners {
                for (path, grouping) in paths {
                    rule.path_edges(name, action_source, path, grouping.as_ref(), &mut edges);
                }
            }
        }
        let mut diagram = StateDiagram {
            state: state.clone(),
            kind,
            enum_name,
            variants,
            initial,
            edges: edges.into_iter().collect(),
            source: declaration.span.clone(),
            node_source,
            map,
            domain: match &declaration.kind {
                DeclKind::State {
                    domain: Some(domain),
                    ..
                } => Some(structure::expression_text(domain)),
                _ => None,
            },
            instances,
            scenario_instances,
            trivial: false,
        };
        let changes = diagram
            .edges
            .iter()
            .filter(|edge| !diagram.keeps(edge))
            .collect::<Vec<_>>();
        diagram.trivial = !changes.is_empty()
            && changes
                .iter()
                .all(|edge| edge.from == "any" && edge.to == "computed");
        Some(diagram)
    };
    let mut diagrams: Vec<StateDiagram> = state_variables
        .iter()
        .filter_map(|state| {
            let (enum_name, map) = enum_type(checked, state)?;
            let nodes = checked.enums.get(&enum_name)?.clone();
            build(
                state,
                tags::Machine {
                    kind: MachineKind::Enum,
                    name: enum_name,
                    nodes,
                    map,
                },
            )
        })
        .collect();
    if diagrams.is_empty() {
        for group in [MachineKind::Tags, MachineKind::Bool] {
            diagrams.extend(state_variables.iter().filter_map(|state| {
                let machine = tags::fallback_type(checked, state)?;
                (machine.kind == group)
                    .then_some(machine)
                    .and_then(|machine| build(state, machine))
            }));
        }
    }

    let functions = checked
        .declarations
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::Fn(function) => Some((declaration.name.as_str(), &function.body)),
            _ => None,
        })
        .collect::<BTreeMap<_, _>>();
    let properties = checked
        .declarations
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::Property(kind, body)
                if (kind == "invariant" || kind == "reach" || kind == "temporal")
                    && !checked.names.is_mapped_assert_job(&declaration.name) =>
            {
                let mut variables = BTreeSet::new();
                property_names(
                    body,
                    &state_names,
                    &functions,
                    &mut BTreeSet::new(),
                    &mut variables,
                );
                let authored = source
                    .iter()
                    .find_map(|authored| match &authored.kind {
                        DeclKind::Property(_, body) if authored.name == declaration.name => {
                            Some(body)
                        }
                        _ => None,
                    })
                    .unwrap_or(body);
                let (text, parts) =
                    property_text::property_text(files, authored, kind == "temporal");
                Some(PropertySummary {
                    kind: kind.clone(),
                    name: declaration.name.clone(),
                    variables: variables.into_iter().collect(),
                    source: declaration.span.clone(),
                    body: text,
                    parts,
                })
            }
            _ => None,
        })
        .collect();

    let states = source
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::State { domain, annotation } => Some(StateSummary {
                name: declaration.name.clone(),
                type_text: annotation.as_ref().map(type_text),
                domain: domain.as_ref().map(structure::expression_text),
                source: declaration.span.clone(),
            }),
            _ => None,
        })
        .collect();

    let mut model = ModelView {
        scenario: selected_scenario.map(str::to_string),
        states,
        state_variables,
        diagrams,
        actions,
        properties,
        messages: flow::message_flows(source, &state_names),
        graph: None,
        names: checked.names.clone(),
    };
    translate_model(&mut model);
    model
}

pub(super) fn enum_type(checked: &Checked, state: &str) -> Option<(String, bool)> {
    fn descend(checked: &Checked, ty: usize, map: bool) -> Option<(String, bool)> {
        match checked.types.get(ty) {
            Type::Enum(name) => Some((name.clone(), map)),
            Type::Map(_, value) => descend(checked, *value, true),
            _ => None,
        }
    }
    descend(checked, *checked.globals.get(state)?, false)
}

pub(super) fn direct_variant(expression: &Expr, variants: &BTreeSet<String>) -> Option<String> {
    match &expression.kind {
        ExprKind::Name(name) if variants.contains(name) => Some(name.clone()),
        _ => None,
    }
}

pub(super) fn target_name(target: &Expr) -> Option<&str> {
    match &target.kind {
        ExprKind::Name(name) => Some(name),
        ExprKind::Index(root, _) => match &root.kind {
            ExprKind::Name(name) => Some(name),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn init_updates(statements: &[Stmt]) -> Vec<&Update> {
    let mut updates = Vec::new();
    for statement in statements {
        match &statement.kind {
            StmtKind::Init(update) => updates.push(update),
            StmtKind::Choose { body, .. } => updates.extend(init_updates(body)),
            _ => {}
        }
    }
    updates
}
