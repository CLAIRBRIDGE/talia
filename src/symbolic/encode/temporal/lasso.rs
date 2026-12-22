use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn define_temporal_atoms(
        &mut self,
        solver: &mut SmtSolver,
        formula: &Formula,
        depth: usize,
    ) -> Result<Option<String>, String> {
        let error_start = self.errors.len();
        self.write_temporal_atoms(solver, formula, depth)?;
        let errors = self.errors.split_off(error_start);
        self.reachable_error(solver, &errors)
    }

    pub(super) fn write_temporal_atoms(
        &mut self,
        solver: &mut dyn Solver,
        formula: &Formula,
        depth: usize,
    ) -> Result<(), String> {
        let changed = self.frame_changed(
            &self.model.states.clone(),
            &self.state_terms(depth),
            &self.state_terms(depth + 1),
        )?;
        let mut definitions = Vec::new();
        for (index, atom) in formula.atoms.iter().enumerate() {
            let mut environment = self.temporal_environment(atom, depth)?;
            let name = atom_name(index, depth);
            let definition = match formula.steps[index] {
                None => self.expr(atom.id, depth, &mut environment, "true")?.text,
                Some(inner) => {
                    let pending_start = self.pending.len();
                    let errors_before = self.errors.len();
                    let term = self.with_symbolic_binder(
                        &mut environment,
                        &[],
                        |encoder, environment| encoder.expr(atom.id, depth, environment, &changed),
                    )?;
                    if self.pending.len() > pending_start {
                        self.errors.truncate(errors_before);
                    }
                    let step = self.bind_fresh(pending_start, term.text);
                    let step = if inner { step } else { format!("(not {step})") };
                    and(&[changed.clone(), step])
                }
            };
            definitions.push((name, definition));
        }
        self.declare_pending(solver)?;
        for (name, definition) in definitions {
            solver.declare_const(&name, "Bool")?;
            solver.assert(&format!("(= {name} {definition})"))?;
        }
        Ok(())
    }

    pub(super) fn assert_lasso(
        &mut self,
        solver: &mut SmtSolver,
        formula: &Formula,
        instances: &[FairInstance],
        k: usize,
        live: bool,
    ) -> Result<(), String> {
        solver.declare_const(LOOP, "Int")?;
        solver.assert(&format!("(and (<= 0 {LOOP}) (< {LOOP} {k}))"))?;
        for start in 0..k {
            let mut same = Vec::new();
            for state in &self.model.states {
                same.push(self.state_equal(
                    *state,
                    &state_name(*state, k),
                    &state_name(*state, start),
                )?);
            }
            solver.assert(&format!("(=> (= {LOOP} {start}) {})", and(&same)))?;
        }
        if live {
            solver.assert(&and(&(0..k).map(live_name).collect::<Vec<_>>()))?;
            if self.has_action_constraints() {
                solver.assert(&format!("(not {})", stopped_name(k)))?;
            }
        }
        for (index, instance) in instances.iter().enumerate() {
            let taken = or(&(0..k)
                .map(|position| {
                    format!(
                        "(and {} {})",
                        in_loop(position),
                        taken_name(index, position)
                    )
                })
                .collect::<Vec<_>>());
            let disabled = (0..k).map(|position| {
                (
                    in_loop(position),
                    format!("(not {})", enabled_name(index, position)),
                )
            });
            let quiet = if instance.strong {
                and(&disabled
                    .map(|(inside, off)| format!("(=> {inside} {off})"))
                    .collect::<Vec<_>>())
            } else {
                or(&disabled
                    .map(|(inside, off)| format!("(and {inside} {off})"))
                    .collect::<Vec<_>>())
            };
            let fair = or(&[taken, quiet]);
            solver.assert(&if instance.condition == "true" {
                fair
            } else {
                format!("(=> {} {fair})", instance.condition)
            })?;
        }

        let text = |node, position| formula_text(formula, node, position);
        let compound = formula.compound_nodes();
        for node in &compound {
            if matches!(formula.nodes[*node], Node::Always(_) | Node::Eventually(_)) {
                solver.declare_const(&format!("temporal_{node}@loop"), "Bool")?;
            }
        }
        for node in compound {
            let loop_name = format!("temporal_{node}@loop");
            match formula.nodes[node] {
                Node::And(..) | Node::Or(..) => {}
                Node::Eventually(value) => {
                    for position in (k - 1)..k {
                        let later = loop_name.clone();
                        solver.assert(&format!(
                            "(=> {} (or {} {later}))",
                            text(node, position),
                            text(value, position)
                        ))?;
                    }
                    let somewhere = (0..k)
                        .map(|position| {
                            format!("(and {} {})", in_loop(position), text(value, position))
                        })
                        .collect::<Vec<_>>();
                    solver.assert(&format!("(=> {loop_name} {})", or(&somewhere)))?;
                }
                Node::Always(value) => {
                    for position in (k - 1)..k {
                        let later = loop_name.clone();
                        solver.assert(&format!(
                            "(=> {} (and {} {later}))",
                            text(node, position),
                            text(value, position)
                        ))?;
                    }
                    let everywhere = (0..k)
                        .map(|position| {
                            format!("(=> {} {})", in_loop(position), text(value, position))
                        })
                        .collect::<Vec<_>>();
                    solver.assert(&format!("(=> {loop_name} {})", and(&everywhere)))?;
                }
                _ => unreachable!("compound temporal node"),
            }
        }
        solver.assert(&text(formula.root, 0))
    }

    pub(super) fn decode_lasso(
        &self,
        solver: &mut SmtSolver,
        k: usize,
    ) -> Result<(trace::Trace, Vec<BTreeMap<String, trace::Value>>), String> {
        let start = solver
            .get_values(&[LOOP.to_string()])?
            .into_iter()
            .next()
            .ok_or("Z3 model omitted the loop start")?
            .1;
        let start = usize::try_from(parse_integer(&start)?)
            .map_err(|_| "Z3 model returned a negative loop start".to_string())?;
        let (mut trace, mut states) = self.decode_trace_states(solver, k, false)?;
        let stuttering = states[start..].iter().all(|state| *state == states[start]);
        if stuttering {
            trace.steps.truncate(start + 1);
            states.truncate(start + 1);
            trace.end = Some(trace::TraceEnd::Stuttering { step: start });
        } else {
            trace.end = Some(trace::TraceEnd::Loop { step: start });
        }
        Ok((trace, states))
    }
}

fn formula_text(formula: &Formula, node: usize, position: usize) -> String {
    match &formula.nodes[node] {
        Node::True => "true".into(),
        Node::False => "false".into(),
        Node::Atom(atom, true) => atom_name(*atom, position),
        Node::Atom(atom, false) => format!("(not {})", atom_name(*atom, position)),
        Node::Fixed(condition) => condition.clone(),
        _ => format!("temporal_{node}@{position}"),
    }
}

impl Encoder<'_> {
    pub(super) fn extend_temporal_formula(
        &self,
        solver: &mut SmtSolver,
        formula: &Formula,
        depth: usize,
    ) -> Result<(), String> {
        let text = |node, position| formula_text(formula, node, position);
        let compound = formula.compound_nodes();
        for node in &compound {
            solver.declare_const(&text(*node, depth), "Bool")?;
        }
        for node in compound {
            match formula.nodes[node] {
                Node::And(a, b) | Node::Or(a, b) => {
                    let op = if matches!(formula.nodes[node], Node::And(..)) {
                        "and"
                    } else {
                        "or"
                    };
                    solver.assert(&format!(
                        "(=> {} ({op} {} {}))",
                        text(node, depth),
                        text(a, depth),
                        text(b, depth)
                    ))?;
                }
                Node::Always(value) | Node::Eventually(value) if depth > 0 => {
                    let op = if matches!(formula.nodes[node], Node::Always(_)) {
                        "and"
                    } else {
                        "or"
                    };
                    solver.assert(&format!(
                        "(=> {} ({op} {} {}))",
                        text(node, depth - 1),
                        text(value, depth - 1),
                        text(node, depth)
                    ))?;
                }
                _ => {}
            }
        }
        Ok(())
    }
}
