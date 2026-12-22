use std::collections::BTreeSet;
use talia::view::diagram_layout;

use super::layout_route::{guaranteed, read};

const SPLIT_LEAST: usize = 10;

fn seeds() -> std::ops::Range<u64> {
    let count = std::env::var("TALIA_LAYOUT_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(300);
    1..count + 1
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n.max(1)
    }

    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
}

fn range(rng: &mut Rng, lo: u64, hi: u64) -> u64 {
    lo + rng.below(hi - lo + 1)
}

fn name_lines(rng: &mut Rng) -> Vec<usize> {
    let mut parts: Vec<usize> = (0..range(rng, 1, 4))
        .map(|_| range(rng, 2, 9) as usize)
        .collect();
    if rng.chance(8) {
        parts.push(range(rng, 13, 40) as usize);
    }
    let count = parts.len();
    let mut lines: Vec<usize> = Vec::new();
    for (i, p) in parts.into_iter().enumerate() {
        let p = p + usize::from(i + 1 < count);
        match lines.last_mut() {
            Some(last) if *last + p <= 12 => *last += p,
            _ => lines.push(p),
        }
    }
    lines
}

fn label(rng: &mut Rng) -> String {
    let actions: Vec<Vec<usize>> = (0..[1, 1, 1, 2, 3][rng.below(5) as usize])
        .map(|_| name_lines(rng))
        .collect();
    let widest = actions.iter().flatten().max().copied().unwrap_or(1);
    let lines: usize = actions.iter().map(Vec::len).sum();
    format!("{} {}", widest * 84 + 100, lines * 170)
}

pub(crate) fn graph(seed: u64) -> String {
    let mut rng = Rng(seed);
    let down = rng.chance(50);
    let n = range(&mut rng, 1, 40) as usize;
    let mut lines = vec!["v 2".to_string()];
    match rng.below(10) {
        0..=4 => lines.push("route 460 160 140 170 120 90 140 70 15".into()),
        5 | 6 => {
            let ranges = [
                (80, 3200),
                (80, 360),
                (100, 220),
                (120, 260),
                (60, 260),
                (40, 240),
                (40, 300),
                (0, 160),
                (8, 35),
            ];
            let pick = rng.below(20);
            let numbers: Vec<String> = ranges
                .iter()
                .map(|&(lo, hi): &(u64, u64)| match pick {
                    0..=5 => lo,
                    6..=8 => hi,
                    _ => [
                        lo,
                        hi,
                        range(&mut rng, lo, hi),
                        range(&mut rng, lo, hi.min(4 * lo + 200)),
                    ][rng.below(4) as usize],
                })
                .map(|n| n.to_string())
                .collect();
            lines.push(format!("route {}", numbers.join(" ")));
        }
        _ => {}
    }
    if rng.chance(10) {
        lines.push(format!("sep {} {}", rng.below(601), rng.below(301)));
    }
    lines.push(if down { "dir D" } else { "dir R" }.into());
    if down && rng.chance(50) {
        lines.push("max 2700".into());
    }
    let share = [5, 10, 20, 33][rng.below(4) as usize];
    let mut initials: Vec<usize> = (0..n).filter(|_| rng.chance(share)).collect();
    if initials.is_empty() {
        initials.push(0);
    }
    for i in 0..n {
        lines.push(format!(
            "node {} 360 {} 0",
            range(&mut rng, 1, 30) * 102 + 280,
            u8::from(initials.contains(&i))
        ));
    }
    let mut states = n;
    if rng.chance(15) {
        lines.push("node 586 360 0 1".into());
        states += 1;
    }
    let frames = match rng.below(5) {
        3 => range(&mut rng, 1, 4),
        4 => range(&mut rng, 5, 25),
        _ => 0,
    } as usize;
    for _ in 0..frames {
        lines.push("node 0 0 0 0 1".into());
    }
    let dot = initials.len() > 1 || rng.chance(20);
    if dot {
        lines.push("node 100 100 0 0 0 1".into());
    }
    let back = [0, 30, 60][rng.below(3) as usize];
    let mut pairs = BTreeSet::new();
    let mut edges: Vec<String> = Vec::new();
    for _ in 0..range(&mut rng, 0, 3 * n as u64 + 2) {
        let (mut a, mut b) = (
            rng.below(states as u64) as usize,
            rng.below(states as u64) as usize,
        );
        if rng.chance(10) {
            b = a;
        } else if rng.chance(back) && a < b {
            (a, b) = (b, a);
        }
        if rng.chance(10) && states > 3 {
            let to = rng.below(states as u64) as usize;
            for _ in 0..3 {
                let from = rng.below(states as u64) as usize;
                if from != to && pairs.insert((from, to)) {
                    edges.push(format!("edge {from} {to} {}", label(&mut rng)));
                }
            }
            continue;
        }
        if pairs.insert((a, b)) {
            edges.push(format!("edge {a} {b} {}", label(&mut rng)));
        }
    }
    for f in 0..frames {
        let at = rng.below(edges.len() as u64 + 1) as usize;
        let to = rng.below(states as u64);
        edges.insert(at, format!("edge {} {to} {}", states + f, label(&mut rng)));
    }
    lines.extend(edges);
    if dot {
        for i in &initials {
            lines.push(format!("edge {} {i} 0 0", states + frames));
        }
    }
    lines.join("\n")
}

#[test]
fn random_inputs_of_the_pages_form_keep_every_guaranteed_property() {
    let mut failed = Vec::new();
    let (mut checked, mut returns, mut loops, mut unrepaired, mut split) = (0, 0, 0, 0, 0);
    let seeds = seeds();
    for seed in seeds.clone() {
        let input = graph(seed);
        let text = diagram_layout::layout(&input);
        if let Some(e) = text.lines().find(|r| r.starts_with("error ")) {
            failed.push(format!("seed {seed}: refused: {e}"));
            continue;
        }
        if text != diagram_layout::layout(&input) {
            failed.push(format!("seed {seed}: other bytes at a second run"));
        }
        let edges = input.lines().filter(|r| r.starts_with("edge ")).count();
        let routes = text.lines().filter(|r| r.starts_with("route ")).count();
        if routes != edges {
            failed.push(format!("seed {seed}: {routes} routes for {edges} arrows"));
        }
        let l = read(&input, &diagram_layout::record(&input));
        failed.extend(
            guaranteed(&l)
                .into_iter()
                .map(|f| format!("seed {seed}: {f}")),
        );
        checked += 1;
        returns += text
            .lines()
            .filter(|r| r.split(' ').nth(8) == Some("1") && r.starts_with("route "))
            .count();
        loops += input
            .lines()
            .filter(|r| {
                let p: Vec<&str> = r.split(' ').collect();
                p[0] == "edge" && p[1] == p[2]
            })
            .count();
        unrepaired += usize::from(l.unrepaired > 0);
        let record: serde_json::Value =
            serde_json::from_str(&diagram_layout::record(&input)).expect("a record");
        split += usize::from(record["arrows"].as_array().into_iter().flatten().any(|a| {
            let channels: Vec<i64> = a["tracks"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|t| t[0].as_i64().unwrap_or(0))
                .collect();
            channels.windows(2).any(|w| w[0] == w[1])
        }));
    }
    println!("{split} of {checked} layouts hold a split jog");
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert_eq!(checked, seeds.count(), "every seed gives a layout");
    assert!(
        returns > 100 && loops > 50,
        "{returns} returns and {loops} self loops"
    );
    assert_eq!(unrepaired, 0, "layouts with runs left too close");
    assert!(
        split >= SPLIT_LEAST,
        "{split} layouts hold a split jog, fewer than {SPLIT_LEAST}"
    );
}
