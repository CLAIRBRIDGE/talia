use serde_json::Value;
use std::collections::BTreeSet;
use talia::view::diagram_layout;

const INPUTS: &str = include_str!("../../fixtures/layout/inputs.txt");
const KNOWN: &str = include_str!("../../fixtures/layout/known-order.tsv");
pub(crate) const EXACT_MAX: usize = 7;

pub(crate) fn inputs() -> Vec<(&'static str, &'static str)> {
    INPUTS
        .split("=== ")
        .filter(|block| !block.is_empty())
        .map(|block| {
            let (name, input) = block.split_once('\n').expect("a name line");
            (name, input)
        })
        .collect()
}

pub(crate) struct Order {
    pub(crate) slots: Vec<Vec<usize>>,
    pub(crate) segments: Vec<Vec<(usize, usize)>>,
    pub(crate) crossings: usize,
}

pub(crate) fn order_of(record: &str) -> Order {
    let value: Value = serde_json::from_str(record).expect("a record");
    assert_eq!(value["format"], "talia-layout-record");
    assert_eq!(value["version"], 2);
    let slots: Vec<Vec<usize>> = serde_json::from_value(value["slots"].clone()).expect("slots");
    let mut slot_of = vec![usize::MAX; value["items"].as_array().expect("items").len()];
    for (s, list) in slots.iter().enumerate() {
        for &item in list {
            slot_of[item] = s;
        }
    }
    let mut segments = vec![Vec::new(); slots.len()];
    for arrow in value["arrows"].as_array().expect("arrows") {
        let chain: Vec<usize> = serde_json::from_value(arrow["items"].clone()).expect("items");
        for pair in chain.windows(2) {
            assert_eq!(
                slot_of[pair[0]] + 1,
                slot_of[pair[1]],
                "an arrow between neighbour slots"
            );
            segments[slot_of[pair[0]]].push((pair[0], pair[1]));
        }
    }
    Order {
        slots,
        segments,
        crossings: value["crossings"].as_u64().expect("crossings") as usize,
    }
}

fn positions(slots: &[Vec<usize>]) -> Vec<usize> {
    let mut pos = vec![0; slots.iter().map(Vec::len).sum()];
    for list in slots {
        for (j, &item) in list.iter().enumerate() {
            pos[item] = j;
        }
    }
    pos
}

fn crossings(segments: &[(usize, usize)], pos: &[usize]) -> usize {
    let mut count = 0;
    for (i, &(a, b)) in segments.iter().enumerate() {
        for &(x, y) in &segments[i + 1..] {
            if (pos[a] < pos[x] && pos[b] > pos[y]) || (pos[a] > pos[x] && pos[b] < pos[y]) {
                count += 1;
            }
        }
    }
    count
}

fn beside(order: &Order, s: usize, pos: &[usize]) -> usize {
    let before = if s > 0 {
        crossings(&order.segments[s - 1], pos)
    } else {
        0
    };
    before + crossings(&order.segments[s], pos)
}

fn orders(k: usize) -> Vec<Vec<usize>> {
    if k == 0 {
        return vec![Vec::new()];
    }
    let mut out = Vec::new();
    for rest in orders(k - 1) {
        for at in 0..=rest.len() {
            let mut one = rest.clone();
            one.insert(at, k - 1);
            out.push(one);
        }
    }
    out
}

pub(crate) fn findings(order: &Order) -> Vec<String> {
    let mut found = Vec::new();
    let mut pos = positions(&order.slots);
    let total: usize = order.segments.iter().map(|s| crossings(s, &pos)).sum();
    if total != order.crossings {
        found.push(format!("count {} {total}", order.crossings));
    }
    for (s, list) in order.slots.iter().enumerate() {
        let now = beside(order, s, &pos);
        for j in 0..list.len().saturating_sub(1) {
            pos.swap(list[j], list[j + 1]);
            let after = beside(order, s, &pos);
            pos.swap(list[j], list[j + 1]);
            if after < now {
                found.push(format!("swap {s} {j}"));
            }
        }
        if list.len() <= EXACT_MAX && now > 0 {
            let mut least = now;
            for perm in orders(list.len()) {
                for (j, &p) in perm.iter().enumerate() {
                    pos[list[p]] = j;
                }
                least = least.min(beside(order, s, &pos));
            }
            for (j, &item) in list.iter().enumerate() {
                pos[item] = j;
            }
            if least < now {
                found.push(format!("minimum {s} {now} {least}"));
            }
        }
    }
    found
}

pub(crate) fn dropped(record: &str) -> Option<String> {
    let value: Value = serde_json::from_str(record).expect("a record");
    let dropped = value["dropped"].as_u64().expect("dropped");
    (dropped > 0).then(|| format!("dropped {dropped}"))
}

fn known() -> BTreeSet<String> {
    KNOWN
        .lines()
        .filter(|line| !line.trim().is_empty())
        .map(str::to_string)
        .collect()
}

#[test]
fn the_order_of_every_layout_has_no_new_removable_crossing_and_the_least_count_of_each_small_slot()
{
    let mut found = BTreeSet::new();
    for (name, input) in inputs() {
        let record = diagram_layout::record(input);
        assert_eq!(
            record,
            diagram_layout::record(input),
            "the same record twice: {name}"
        );
        let states = input
            .lines()
            .filter(|line| line.starts_with("node "))
            .count();
        assert!(
            states == 0 || !order_of(&record).slots.is_empty(),
            "the engine gave no layout for an input with {states} states: {name}"
        );
        assert_eq!(
            diagram_layout::layout(input),
            diagram_layout::layout(input),
            "the same layout twice: {name}"
        );
        for finding in findings(&order_of(&record))
            .into_iter()
            .chain(dropped(&record))
        {
            found.insert(format!("{name}\t{finding}"));
        }
    }
    let known = known();
    let new: Vec<_> = found.difference(&known).collect();
    let gone: Vec<_> = known.difference(&found).collect();
    assert!(
        new.is_empty() && gone.is_empty(),
        "the order findings differ from tests/fixtures/layout/known-order.tsv: new {new:#?}; gone (remove them from the list) {gone:#?}"
    );
}

#[test]
fn the_checks_of_the_order_find_a_removable_crossing_and_a_slot_above_its_least_count() {
    let order = Order {
        slots: vec![vec![0, 1], vec![2, 3]],
        segments: vec![vec![(0, 3), (1, 2)], Vec::new()],
        crossings: 1,
    };
    assert_eq!(
        findings(&order),
        ["swap 0 0", "minimum 0 1 0", "swap 1 0", "minimum 1 1 0"]
    );
    let clean = Order {
        slots: vec![vec![0, 1], vec![2, 3]],
        segments: vec![vec![(0, 2), (1, 3)], Vec::new()],
        crossings: 0,
    };
    assert!(findings(&clean).is_empty());
    let wrong = Order {
        crossings: 2,
        ..clean
    };
    assert_eq!(findings(&wrong), ["count 2 0"]);
}
