use super::*;
use std::sync::Arc;

impl Lowering<'_> {
    pub(super) fn special_list_domains(&mut self, kind: source::ExprKind) -> Option<TlaId> {
        use source::{Builtin as B, ExprKind as E};
        let result = match kind {
            E::Builtin(B::ListPermutations, arguments) => {
                let set = self.expression(arguments[0]);
                let ValueType::Set(element_type) = self.source.expression(arguments[0]).ty.clone()
                else {
                    unreachable!("typed list permutations")
                };
                if !self.apalache {
                    return Some(self.tlc_permutations(set, element_type.as_ref().clone()));
                }
                let permutation_type = ValueType::List(element_type.clone());
                let permutations_type = ValueType::List(Arc::new(permutation_type.clone()));
                let accumulator = self.fresh(permutations_type.clone());
                let element = self.fresh((element_type.as_ref().clone()).clone());
                let accumulator_value = self.name(accumulator);
                let element_value = self.name(element);
                let insertions = self.fresh(permutations_type.clone());
                let permutation = self.fresh(permutation_type.clone());
                let insertions_value = self.name(insertions);
                let permutation_value = self.name(permutation);
                let insertion_state_type =
                    ValueType::tuple(vec![permutation_type.clone(), permutations_type.clone()]);
                let insertion_state = self.fresh(insertion_state_type.clone());
                let item = self.fresh((element_type.as_ref().clone()).clone());
                let insertion_state_value = self.name(insertion_state);
                let item_value = self.name(item);
                let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let two = self.node(tla::Kind::Literal(tla::Literal::Int("2".into())));
                let prefix = self.index(insertion_state_value, one);
                let candidates = self.index(insertion_state_value, two);
                let mapped = self.fresh(permutations_type.clone());
                let candidate_symbol = self.fresh(permutation_type.clone());
                let mapped_value = self.name(mapped);
                let candidate_value = self.name(candidate_symbol);
                let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                let appended_candidate = self.call_node(append, vec![candidate_value, item_value]);
                let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                let mapped_next = self.call_node(append, vec![mapped_value, appended_candidate]);
                let map = self.node(tla::Kind::Lambda {
                    parameters: vec![mapped, candidate_symbol],
                    body: mapped_next,
                });
                let empty_permutations = self.empty_collection(&permutations_type);
                let mapped = self.generated_list_fold(
                    candidates,
                    map,
                    empty_permutations,
                    permutations_type.clone(),
                );
                let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                let prefix = self.call_node(append, vec![prefix, item_value]);
                let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                let at_end = self.call_node(append, vec![prefix, element_value]);
                let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                let candidates = self.call_node(append, vec![mapped, at_end]);
                let insertion_next = self.node(tla::Kind::Tuple(vec![prefix, candidates]));
                let insert_item = self.node(tla::Kind::Lambda {
                    parameters: vec![insertion_state, item],
                    body: insertion_next,
                });
                let empty_permutation = self.empty_collection(&permutation_type);
                let before = self.call_node(append, vec![empty_permutation, element_value]);
                let empty_permutations = self.empty_collection(&permutations_type);
                let candidates = self.call_node(append, vec![empty_permutations, before]);
                let insertion_base =
                    self.node(tla::Kind::Tuple(vec![empty_permutation, candidates]));
                let inserted = self.generated_list_fold(
                    permutation_value,
                    insert_item,
                    insertion_base,
                    insertion_state_type,
                );
                let inserted = self.index(inserted, two);
                let next = self.node(tla::Kind::Binary(
                    tla::Binary::Concat,
                    insertions_value,
                    inserted,
                ));
                let insert = self.node(tla::Kind::Lambda {
                    parameters: vec![insertions, permutation],
                    body: next,
                });
                let empty = self.empty_collection(&permutations_type);
                let next = self.generated_list_fold(
                    accumulator_value,
                    insert,
                    empty,
                    permutations_type.clone(),
                );
                let op = self.node(tla::Kind::Lambda {
                    parameters: vec![accumulator, element],
                    body: next,
                });
                let empty_permutation = self.empty_collection(&permutation_type);
                let empty_permutations = self.empty_collection(&permutations_type);
                let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                let base = self.call_node(append, vec![empty_permutations, empty_permutation]);
                let permutations = self.generated_set_fold(
                    set,
                    op,
                    base,
                    element_type.as_ref().clone(),
                    permutations_type,
                );
                let index = self.fresh(ValueType::Int);
                let domain = self.domain(permutations);
                let index_value = self.name(index);
                let permutation = self.index(permutations, index_value);
                self.node(tla::Kind::SetMap {
                    binders: vec![(index, domain)],
                    value: permutation,
                    predicate: None,
                })
            }
            E::Builtin(B::ListBounded, arguments) => {
                let elements = self.expression(arguments[0]);
                let bound = self.expression(arguments[1]);
                let ValueType::Set(element_type) = self.source.expression(arguments[0]).ty.clone()
                else {
                    unreachable!("typed list.bounded elements")
                };
                let list_type = ValueType::List(element_type.clone());
                let result_type = ValueType::Set(Arc::new(list_type.clone()));
                let zero = self.zero();
                let nonnegative = self.less_equal(zero, bound);
                let message = self.message("list.bounded length must be nonnegative");
                let assertion = self.assertion(nonnegative, message);
                let result = if self.apalache {
                    let element_list_type = ValueType::List(element_type.clone());
                    let element_accumulator = self.fresh(element_list_type.clone());
                    let element_item = self.fresh((element_type.as_ref().clone()).clone());
                    let element_accumulator_value = self.name(element_accumulator);
                    let element_item_value = self.name(element_item);
                    let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                    let element_next =
                        self.call_node(append, vec![element_accumulator_value, element_item_value]);
                    let collect_element = self.node(tla::Kind::Lambda {
                        parameters: vec![element_accumulator, element_item],
                        body: element_next,
                    });
                    let empty_elements = self.empty_collection(&element_list_type);
                    let element_values = self.generated_set_fold(
                        elements,
                        collect_element,
                        empty_elements,
                        (element_type.as_ref().clone()).clone(),
                        element_list_type,
                    );

                    let frontier_type = ValueType::List(Arc::new(list_type.clone()));
                    let accumulator_type =
                        ValueType::tuple(vec![frontier_type.clone(), frontier_type.clone()]);
                    let accumulator = self.fresh(accumulator_type.clone());
                    let step = self.fresh(ValueType::Int);
                    let accumulator_value = self.name(accumulator);
                    let first = self.positive_integer(1);
                    let second = self.positive_integer(2);
                    let all = self.index(accumulator_value, first);
                    let frontier = self.index(accumulator_value, second);

                    let next_accumulator = self.fresh(frontier_type.clone());
                    let prefix = self.fresh(list_type.clone());
                    let next_accumulator_value = self.name(next_accumulator);
                    let prefix_value = self.name(prefix);
                    let inner_accumulator = self.fresh(frontier_type.clone());
                    let element = self.fresh((element_type.as_ref().clone()).clone());
                    let inner_accumulator_value = self.name(inner_accumulator);
                    let element_value = self.name(element);
                    let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                    let list = self.call_node(append, vec![prefix_value, element_value]);
                    let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                    let inner_next = self.call_node(append, vec![inner_accumulator_value, list]);
                    let extend_prefix = self.node(tla::Kind::Lambda {
                        parameters: vec![inner_accumulator, element],
                        body: inner_next,
                    });
                    let extended = self.generated_list_fold(
                        element_values,
                        extend_prefix,
                        next_accumulator_value,
                        frontier_type.clone(),
                    );
                    let extend_frontier = self.node(tla::Kind::Lambda {
                        parameters: vec![next_accumulator, prefix],
                        body: extended,
                    });
                    let empty_frontier = self.empty_collection(&frontier_type);
                    let next_frontier = self.generated_list_fold(
                        frontier,
                        extend_frontier,
                        empty_frontier,
                        frontier_type.clone(),
                    );
                    let next_all =
                        self.node(tla::Kind::Binary(tla::Binary::Concat, all, next_frontier));
                    let next = self.node(tla::Kind::Tuple(vec![next_all, next_frontier]));
                    let operation = self.node(tla::Kind::Lambda {
                        parameters: vec![accumulator, step],
                        body: next,
                    });
                    let empty_list = self.empty_collection(&list_type);
                    let empty_frontier = self.empty_collection(&frontier_type);
                    let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                    let initial_frontier = self.call_node(append, vec![empty_frontier, empty_list]);
                    let base =
                        self.node(tla::Kind::Tuple(vec![initial_frontier, initial_frontier]));
                    let index = self.fresh(ValueType::Int);
                    let index_value = self.zero();
                    let indices = self.node(tla::Kind::Lambda {
                        parameters: vec![index],
                        body: index_value,
                    });
                    let steps =
                        self.lambda_free_operator(indices, ValueType::Int, |lowering, indices| {
                            let mk_seq = lowering.node(tla::Kind::Builtin(tla::Builtin::MkSeq));
                            lowering.call_node(mk_seq, vec![bound, indices])
                        });
                    let folded = self.generated_list_fold(steps, operation, base, accumulator_type);
                    let lists = self.index(folded, first);
                    let set_accumulator = self.fresh(result_type.clone());
                    let list = self.fresh(list_type.clone());
                    let set_accumulator_value = self.name(set_accumulator);
                    let list_value = self.name(list);
                    let singleton = self.node(tla::Kind::Set(vec![list_value]));
                    let next = self.union(set_accumulator_value, singleton);
                    let collect = self.node(tla::Kind::Lambda {
                        parameters: vec![set_accumulator, list],
                        body: next,
                    });
                    let empty = self.empty_collection(&result_type);
                    self.generated_list_fold(lists, collect, empty, result_type.clone())
                } else {
                    let length = self.fresh(ValueType::Int);
                    let length_value = self.name(length);
                    let lengths = self.range(zero, bound);
                    let one = self.positive_integer(1);
                    let domain = self.range(one, length_value);
                    let lists = self.node(tla::Kind::FunctionSet {
                        domain,
                        range: elements,
                    });
                    let sets = self.node(tla::Kind::SetMap {
                        binders: vec![(length, lengths)],
                        value: lists,
                        predicate: None,
                    });
                    self.node(tla::Kind::Unary(tla::Unary::BigUnion, sets))
                };
                let fallback = self.empty_collection(&result_type);
                self.if_then_else(assertion, result, fallback)
            }
            _ => return None,
        };
        Some(result)
    }
}
