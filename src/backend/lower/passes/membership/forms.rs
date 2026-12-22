use super::*;

impl Lowering<'_> {
    pub(super) fn group_nodes(&mut self, tests: Tests) -> Option<(Vec<TlaId>, bool)> {
        let mut roots = Vec::<(SymbolId, CoreExprId)>::new();
        let mut groups = BTreeMap::<SymbolId, Vec<(Vec<Step>, TestSet)>>::new();
        for (path, set) in tests {
            if !roots.iter().any(|(root, _)| *root == path.root) {
                roots.push((path.root, path.expression));
            }
            groups.entry(path.root).or_default().push((path.steps, set));
        }
        let mut sets = vec![];
        for (root, expression) in &roots {
            let set = assemble(groups.remove(root)?)?;
            let ty = self.source.expression(*expression).ty.clone();
            if !self.emittable(&set, &ty) {
                return None;
            }
            sets.push((*expression, set, ty));
        }
        let worth = sets.iter().any(|(_, set, ty)| self.worth_a_set(set, ty));
        if !worth {
            return Some((vec![], false));
        }
        self.module.text_moved = true;
        let mut nodes = vec![];
        for (expression, set, ty) in sets {
            let subject = self.expression(expression);
            nodes.push(self.test_node(subject, &ty, set)?);
        }
        Some((nodes, true))
    }

    pub(super) fn subset_form(&mut self, id: CoreExprId) -> Option<TlaId> {
        let E::Quant {
            universal: true,
            binder,
            domain,
            value,
        } = self.source.expression(id).kind
        else {
            return None;
        };
        let tests = self.conjunct_tests(value, FUEL)?;
        let items = tests
            .into_iter()
            .map(|(path, set)| (path.root == binder).then_some((path.steps, set)))
            .collect::<Option<Vec<_>>>()?;
        let set = assemble(items)?;
        let ValueType::Set(element) = self.source.expression(domain).ty.clone() else {
            return None;
        };
        let set = self.complete(set, &element)?;
        self.module.text_moved = true;
        let domain = self.expression(domain);
        let range = self.set_node(&set);
        Some(self.node(tla::Kind::Binary(tla::Binary::SubsetEq, domain, range)))
    }

    pub(super) fn conjoined(&mut self, mut nodes: Vec<TlaId>) -> TlaId {
        if nodes.len() == 1 {
            nodes.remove(0)
        } else {
            self.node(tla::Kind::And(nodes))
        }
    }

    pub(super) fn conjunction(&mut self, id: CoreExprId) -> Option<TlaId> {
        enum Part {
            Tests(Tests, Vec<CoreExprId>),
            Other(CoreExprId),
        }
        let mut list = vec![];
        self.conjuncts(id, &mut list);
        let mut parts = Vec::<Part>::new();
        let mut index = 0;
        while index < list.len() {
            let pair = list
                .get(index + 1)
                .and_then(|next| self.keys_then_all(list[index], *next, FUEL));
            let (tests, step) = match pair {
                Some(pair) => (Some(vec![pair]), 2),
                None => (self.conjunct_tests(list[index], FUEL), 1),
            };
            let tests = tests.filter(|tests| {
                tests
                    .iter()
                    .all(|(path, _)| path.steps.iter().all(|step| matches!(step, Step::Field(_))))
            });
            match (tests, parts.last_mut()) {
                (Some(tests), Some(Part::Tests(run, sources))) => {
                    run.extend(tests);
                    sources.extend(&list[index..index + step]);
                }
                (Some(tests), _) => {
                    parts.push(Part::Tests(tests, list[index..index + step].to_vec()))
                }
                (None, _) => parts.push(Part::Other(list[index])),
            }
            index += if matches!(parts.last(), Some(Part::Other(_))) {
                1
            } else {
                step
            };
        }
        let mut lowered = vec![];
        let mut worth = false;
        for part in parts {
            match part {
                Part::Other(other) => lowered.push(Err(other)),
                Part::Tests(tests, sources) => match self.group_nodes(tests) {
                    Some((nodes, true)) => {
                        worth = true;
                        lowered.extend(nodes.into_iter().map(Ok));
                    }
                    _ => lowered.extend(sources.into_iter().map(Err)),
                },
            }
        }
        if !worth {
            return None;
        }
        let nodes = lowered
            .into_iter()
            .map(|part| part.unwrap_or_else(|other| self.expression(other)))
            .collect::<Vec<_>>();
        Some(self.conjoined(nodes))
    }
}
