use super::*;

struct PermutationInputs {
    set: Term,
    set_name: String,
    domain: Vec<DomainItem>,
    first: distinct::FirstItems,
    fallback: String,
    full: bool,
}

impl PermutationInputs {
    fn visit_items(
        &self,
        element: &ValueType,
        mut visit: impl FnMut(String, String) -> bool,
    ) -> Result<bool, String> {
        let size = self.first.count();
        let complete = visit_permutations(
            &mut (0..self.domain.len()).collect(),
            &mut Vec::new(),
            self.full,
            &mut |sequence| {
                if super::super::stop::check().is_err() {
                    return false;
                }
                let values = sequence
                    .iter()
                    .map(|index| self.domain[*index].value.text.clone())
                    .collect::<Vec<_>>();
                let list = list_term_from_text(element, &values, &self.fallback);
                let mut conditions = sequence
                    .iter()
                    .map(|index| self.first.conditions[*index].clone())
                    .collect::<Vec<_>>();
                conditions.push(format!("(= {size} {})", sequence.len()));
                visit(list, and(&conditions))
            },
        );
        super::super::stop::check()?;
        Ok(complete)
    }

    fn wrap(&self, text: &str) -> String {
        let body = self.first.wrap(text);
        format!("(let (({} {})) {body})", self.set_name, self.set.text)
    }
}

impl Encoder<'_> {
    fn permutation_inputs(
        &mut self,
        id: ExprId,
        source: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<PermutationInputs, String> {
        let set = self.expr(source, depth, environment, active)?;
        let ValueType::Set(element) = &set.ty else {
            unreachable!("typed permutations")
        };
        let mut domain = self.old_domain(source, depth, environment, active)?;
        let mut seen = BTreeSet::new();
        domain.retain(|item| seen.insert(item.value.text.clone()));
        if domain.len() > self.list_bound {
            return self.unsupported(
                id,
                &format!(
                    "list.permutations exceeds the computed symbolic capacity of {}",
                    self.list_bound
                ),
            );
        }
        let set_name = format!("permutations_set_{}_{}", self.binder_key(id), depth);
        let items = domain
            .iter()
            .map(|item| {
                let membership = format!("(select {set_name} {})", item.value.text);
                (item.value.text.clone(), membership)
            })
            .collect::<Vec<_>>();
        let first = self.first_items(
            &format!("permutations_{}_{depth}", self.binder_key(id)),
            element,
            &items,
        )?;
        let fallback = self.cached_default(element)?;
        let full = domain.iter().all(|item| item.condition == "true")
            && matches!(
                self.constant(source, &mut HashMap::new()),
                Ok(Constant::Set(..))
            );
        Ok(PermutationInputs {
            set,
            set_name,
            domain,
            first,
            fallback,
            full,
        })
    }

    pub(super) fn permutation_domain(
        &mut self,
        id: ExprId,
        source: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Vec<DomainItem>, String> {
        let inputs = self.permutation_inputs(id, source, depth, environment, active)?;
        let ValueType::Set(element) = &inputs.set.ty else {
            unreachable!("typed permutations")
        };
        let ty = ValueType::List(element.clone());
        let mut items = Vec::new();
        let complete = inputs.visit_items(element, |text, condition| {
            if items.len() == MAX_EXPANDED_BODY_COPIES {
                return false;
            }
            items.push(DomainItem {
                value: Term {
                    text,
                    ty: ty.clone(),
                },
                condition: inputs.wrap(&condition),
            });
            true
        })?;
        if !complete {
            return self.unsupported(id, "a set whose element type is not finite");
        }
        Ok(items)
    }

    pub(super) fn permutations(
        &mut self,
        id: ExprId,
        source: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        item: Option<&Term>,
    ) -> Result<Term, String> {
        let inputs = self.permutation_inputs(id, source, depth, environment, active)?;
        let ValueType::Set(element) = &inputs.set.ty else {
            unreachable!("typed permutations")
        };
        let text = if let Some(item) = item {
            let name = format!("permutation_value_{}_{}", self.binder_key(id), depth);
            let predicate = permutation_membership(
                element,
                &inputs.domain,
                &inputs.first.conditions,
                &inputs.first.count(),
                &name,
                &inputs.fallback,
                self.list_bound,
            )?;
            format!("(let (({name} {})) {predicate})", item.text)
        } else {
            let initial = format!("((as const (Array {} Bool)) false)", list_sort(element));
            let mut output = format!("(let ((permutation_output_0 {initial})) ");
            let mut count = 0;
            inputs.visit_items(element, |list, condition| {
                let previous = format!("permutation_output_{count}");
                count += 1;
                output.push_str(&format!("(let ((permutation_output_{count} (ite {condition} (store {previous} {list} true) {previous}))) "));
                true
            })?;
            output.push_str(&format!("permutation_output_{count}"));
            output.extend(std::iter::repeat_n(')', count + 1));
            output
        };
        Ok(Term {
            text: inputs.wrap(&text),
            ty: if item.is_some() {
                ValueType::Bool
            } else {
                self.model.expression(id).ty.clone()
            },
        })
    }
}

fn sum(terms: Vec<String>) -> String {
    if terms.is_empty() {
        "0".into()
    } else {
        format!("(+ {})", terms.join(" "))
    }
}

fn permutation_membership(
    element: &ValueType,
    domain: &[DomainItem],
    first: &[String],
    size: &str,
    list: &str,
    fallback: &str,
    capacity: usize,
) -> Result<String, String> {
    let length = format!("({} {list})", list_length_selector(element));
    let values = format!("({} {list})", list_values_selector(element));
    let canonical = bounded_array(element, fallback, capacity, |index| {
        format!("(ite (< {index} {length}) (select {values} {index}) {fallback})")
    })?;
    let mut conditions = vec![
        format!("(= {length} {size})"),
        format!("(= {values} {canonical})"),
    ];
    for item in domain {
        let expected = domain
            .iter()
            .zip(first)
            .map(|(other, first)| {
                format!(
                    "(ite (and {first} (= {} {})) 1 0)",
                    other.value.text, item.value.text
                )
            })
            .collect();
        let actual = (0..capacity)
            .map(|index| {
                format!(
                    "(ite (and (< {index} {length}) (= (select {values} {index}) {})) 1 0)",
                    item.value.text
                )
            })
            .collect();
        conditions.push(format!("(= {} {})", sum(actual), sum(expected)));
    }
    Ok(and(&conditions))
}

fn visit_permutations(
    remaining: &mut Vec<usize>,
    prefix: &mut Vec<usize>,
    full: bool,
    visit: &mut impl FnMut(&[usize]) -> bool,
) -> bool {
    if (!full || remaining.is_empty()) && !visit(prefix) {
        return false;
    }
    for position in 0..remaining.len() {
        let index = remaining.remove(position);
        prefix.push(index);
        let more = visit_permutations(remaining, prefix, full, visit);
        prefix.pop();
        remaining.insert(position, index);
        if !more {
            return false;
        }
    }
    true
}
