pub(super) fn flag_order(count: usize, sequences: &[Vec<usize>]) -> Vec<usize> {
    let mut before = vec![std::collections::BTreeSet::new(); count];
    for sequence in sequences {
        let mut seen = Vec::new();
        for &index in sequence {
            if !seen.contains(&index) {
                seen.push(index);
            }
        }
        for pair in seen.windows(2) {
            before[pair[1]].insert(pair[0]);
        }
    }
    let mut placed = vec![false; count];
    let mut order = Vec::with_capacity(count);
    while order.len() < count {
        let ready = |index: &usize| {
            !placed[*index] && before[*index].iter().all(|earlier| placed[*earlier])
        };
        let next = (0..count)
            .find(ready)
            .or_else(|| (0..count).find(|index| !placed[*index]))
            .expect("an unplaced flag");
        placed[next] = true;
        order.push(next);
    }
    order
}

#[cfg(test)]
mod tests {
    use super::flag_order;

    #[test]
    fn a_flag_found_in_init_comes_after_a_check_that_the_step_reads_first() {
        assert_eq!(flag_order(2, &[vec![0], vec![1, 0]]), vec![1, 0]);
    }

    #[test]
    fn roots_that_agree_keep_the_order_of_discovery() {
        assert_eq!(flag_order(3, &[vec![0, 2], vec![1, 2]]), vec![0, 1, 2]);
    }

    #[test]
    fn roots_that_disagree_take_the_first_found() {
        assert_eq!(flag_order(2, &[vec![0, 1], vec![1, 0]]), vec![0, 1]);
    }
}
