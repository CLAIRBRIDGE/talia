use serde_json::Value;
use std::collections::BTreeMap;
use std::time::{Duration, Instant};
use talia::view::diagram_layout;

use super::layout_order::inputs;

const NEAR: i64 = 45;
const REFERENCE: &str = include_str!("../../fixtures/layout/route-reference.jsonl");
const PREFERENCES: &str = include_str!("../../fixtures/layout/route-preferences.tsv");

struct End {
    side: String,
    state: usize,
}

struct Arrow {
    points: Vec<(i64, i64)>,
    out: End,
    into: End,
    tracks: Vec<(i64, usize)>,
    label: Option<[i64; 4]>,
    back: bool,
    lane: i64,
    self_loop: bool,
}

pub(super) struct Layout {
    down: bool,
    nodes: Vec<[i64; 4]>,
    state: Vec<bool>,
    slot_of_state: BTreeMap<usize, i64>,
    arrows: Vec<Arrow>,
    start: Option<Vec<(i64, i64)>>,
    pub(super) unrepaired: u64,
    port: i64,
}

fn pairs(v: &Value) -> Vec<(i64, i64)> {
    v.as_array()
        .map(|a| {
            a.iter()
                .map(|p| (p[0].as_i64().expect("x"), p[1].as_i64().expect("y")))
                .collect()
        })
        .unwrap_or_default()
}

fn end(v: &Value) -> End {
    End {
        side: v["side"].as_str().unwrap_or("").to_string(),
        state: v["state"].as_u64().unwrap_or(0) as usize,
    }
}

pub(super) fn read(input: &str, record: &str) -> Layout {
    let v: Value = serde_json::from_str(record).expect("a record");
    assert_eq!(v["version"], 2, "a record of version 2");
    let state: Vec<bool> = input
        .lines()
        .filter(|l| l.starts_with("node "))
        .map(|l| {
            let p: Vec<&str> = l.split_whitespace().collect();
            p.get(5) != Some(&"1") && p.get(6) != Some(&"1")
        })
        .collect();
    let items = v["items"].as_array().cloned().unwrap_or_default();
    let mut slot_of_state = BTreeMap::new();
    for (s, list) in v["slots"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .iter()
        .enumerate()
    {
        for item in list.as_array().cloned().unwrap_or_default() {
            let it = &items[item.as_u64().expect("an item") as usize];
            if it["kind"] == "state" {
                slot_of_state.insert(it["state"].as_u64().expect("a state") as usize, s as i64);
            }
        }
    }
    let arrows = v["arrows"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .iter()
        .map(|a| Arrow {
            points: pairs(&a["points"]),
            out: end(&a["out"]),
            into: end(&a["in"]),
            tracks: pairs(&a["tracks"])
                .into_iter()
                .map(|(s, t)| (s, t as usize))
                .collect(),
            label: a["label"].as_array().map(|b| {
                let n: Vec<i64> = b.iter().map(|x| x.as_i64().expect("a number")).collect();
                [n[0], n[1], n[2], n[3]]
            }),
            back: a["return"].as_bool().unwrap_or(false),
            lane: a["lane"].as_i64().unwrap_or(0),
            self_loop: a["loop"].as_bool().unwrap_or(false),
        })
        .collect();
    Layout {
        down: input.lines().any(|l| l.trim() == "dir D"),
        nodes: v["nodes"]
            .as_array()
            .cloned()
            .unwrap_or_default()
            .iter()
            .map(|b| {
                let n: Vec<i64> = b
                    .as_array()
                    .expect("a box")
                    .iter()
                    .map(|x| x.as_i64().expect("n"))
                    .collect();
                [n[0], n[1], n[2], n[3]]
            })
            .collect(),
        state,
        slot_of_state,
        arrows,
        start: v["start"].as_array().map(|_| pairs(&v["start"])),
        unrepaired: v["unrepaired"].as_u64().unwrap_or(0),
        port: v["knobs"]["port"].as_i64().unwrap_or(160),
    }
}

fn layouts() -> Vec<(&'static str, &'static str, Layout)> {
    let all: Vec<_> = inputs()
        .into_iter()
        .map(|(name, input)| (name, input, read(input, &diagram_layout::record(input))))
        .collect();
    assert!(
        all.len() >= 300,
        "the fixture inputs hold {} layouts",
        all.len()
    );
    all
}

pub(super) fn request(input: &str) -> String {
    format!("v 2\n{input}")
}

type Seg = ((i64, i64), (i64, i64));

fn segments(points: &[(i64, i64)]) -> Vec<Seg> {
    points.windows(2).map(|w| (w[0], w[1])).collect()
}

fn lines(l: &Layout) -> Vec<(String, Vec<(i64, i64)>)> {
    let mut out: Vec<(String, Vec<(i64, i64)>)> = l
        .arrows
        .iter()
        .enumerate()
        .map(|(k, a)| (format!("arrow {k}"), a.points.clone()))
        .collect();
    if let Some(s) = &l.start {
        out.push(("start".into(), s.clone()));
    }
    out
}

fn through(s: Seg, b: [i64; 4]) -> bool {
    let (x0, y0, x1, y1) = (b[0] + 1, b[1] + 1, b[2] - 1, b[3] - 1);
    if x0 >= x1 || y0 >= y1 {
        return false;
    }
    let ((ax, ay), (bx, by)) = s;
    if ax == bx {
        let (lo, hi) = (ay.min(by), ay.max(by));
        x0 < ax && ax < x1 && lo < y1 && hi > y0
    } else {
        let (lo, hi) = (ax.min(bx), ax.max(bx));
        y0 < ay && ay < y1 && lo < x1 && hi > x0
    }
}

pub(super) fn straight(l: &Layout) -> Vec<String> {
    let mut out = Vec::new();
    for (what, points) in lines(l) {
        for ((ax, ay), (bx, by)) in segments(&points) {
            if ax != bx && ay != by {
                out.push(format!(
                    "{what} has a slanted part ({ax},{ay}) to ({bx},{by})"
                ));
            }
        }
    }
    out
}

pub(super) fn through_a_state(l: &Layout) -> Vec<String> {
    let mut out = Vec::new();
    for (what, points) in lines(l) {
        for s in segments(&points) {
            for (i, &b) in l.nodes.iter().enumerate() {
                if l.state.get(i).copied().unwrap_or(false) && through(s, b) {
                    out.push(format!("{what} goes through state {i}"));
                }
            }
        }
    }
    out
}

pub(super) fn through_a_label(l: &Layout) -> Vec<String> {
    let mut out = Vec::new();
    for (k, a) in l.arrows.iter().enumerate() {
        for s in segments(&a.points) {
            for (j, b) in l.arrows.iter().enumerate() {
                if let Some(label) = b.label
                    && j != k
                    && through(s, label)
                {
                    out.push(format!("arrow {k} goes through the label of arrow {j}"));
                }
            }
        }
    }
    out
}

pub(super) fn too_close(l: &Layout) -> Vec<String> {
    let mut out = Vec::new();
    let all = lines(l);
    for (i, (wa, pa)) in all.iter().enumerate() {
        for (wb, pb) in &all[i + 1..] {
            for ((ax, ay), (bx, by)) in segments(pa) {
                for ((cx, cy), (dx, dy)) in segments(pb) {
                    let (along, dist) = if ax == bx && cx == dx {
                        (
                            ay.max(by).min(cy.max(dy)) - ay.min(by).max(cy.min(dy)),
                            (ax - cx).abs(),
                        )
                    } else if ay == by && cy == dy {
                        (
                            ax.max(bx).min(cx.max(dx)) - ax.min(bx).max(cx.min(dx)),
                            (ay - cy).abs(),
                        )
                    } else {
                        continue;
                    };
                    if along > 0 && dist < NEAR {
                        out.push(format!(
                            "{wa} and {wb} run {dist} tenths apart along {along} tenths"
                        ));
                    }
                }
            }
        }
    }
    out
}

pub(super) fn ends_out_of_order(l: &Layout) -> Vec<String> {
    let mut out = Vec::new();
    let (maj, mnr): (fn((i64, i64)) -> i64, fn((i64, i64)) -> i64) = if l.down {
        (|p| p.1, |p| p.0)
    } else {
        (|p| p.0, |p| p.1)
    };
    let (far, near) = if l.down { ("b", "t") } else { ("r", "l") };
    let mut sides: BTreeMap<(usize, String), Vec<(i64, i64, usize)>> = BTreeMap::new();
    for (k, a) in l.arrows.iter().enumerate() {
        if a.self_loop || a.points.len() < 2 {
            continue;
        }
        for (e, is_out) in [(&a.out, true), (&a.into, false)] {
            if e.side != far && e.side != near {
                continue;
            }
            let Some(&s) = l.slot_of_state.get(&e.state) else {
                continue;
            };
            let channel = if e.side == far { s } else { s - 1 };
            let pts: Vec<(i64, i64)> = if is_out {
                a.points.clone()
            } else {
                a.points.iter().rev().copied().collect()
            };
            let track = if is_out {
                a.tracks.first()
            } else {
                a.tracks.last()
            };
            let port = mnr(pts[0]);
            let next = if a.back && !is_out {
                i64::MAX / 2 + a.lane
            } else if pts.len() >= 3
                && track.is_some_and(|t| t.0 == channel)
                && maj(pts[1]) == maj(pts[2])
            {
                mnr(pts[2])
            } else {
                port
            };
            sides
                .entry((e.state, e.side.clone()))
                .or_default()
                .push((port, next, k));
        }
    }
    for ((st, side), mut ends) in sides {
        ends.sort();
        for w in ends.windows(2) {
            let (one, two) = (w[0], w[1]);
            if !(one.1 <= two.1 || (one.1 >= i64::MAX / 4 && two.1 >= i64::MAX / 4)) {
                out.push(format!(
                    "on side {side} of state {st}, arrows {} and {} cross in the channel beside it",
                    one.2, two.2
                ));
            }
        }
    }
    out
}

pub(super) fn wrong_sides(l: &Layout) -> Vec<String> {
    let mut out = Vec::new();
    let (far, near, back) = if l.down {
        ("b", "t", "r")
    } else {
        ("r", "l", "b")
    };
    for (k, a) in l.arrows.iter().enumerate() {
        let (o, i) = (a.out.side.as_str(), a.into.side.as_str());
        let ok = if a.self_loop {
            (o, i) == ("r", "t")
        } else if a.back {
            o == back && i == near
        } else {
            (o == far || o == "f") && i == near
        };
        if !ok {
            out.push(format!(
                "arrow {k} leaves on side {o} and comes in on side {i}"
            ));
        }
    }
    out
}

pub(super) fn nested_lanes(l: &Layout) -> Vec<String> {
    let mnr = |p: &(i64, i64)| if l.down { p.0 } else { p.1 };
    let spans: Vec<(usize, i64, i64, i64)> = l
        .arrows
        .iter()
        .enumerate()
        .filter(|(_, a)| a.back && a.points.len() >= 2)
        .filter_map(|(k, a)| {
            let ss = *l.slot_of_state.get(&a.out.state)?;
            let st = *l.slot_of_state.get(&a.into.state)?;
            let deepest = a.points.iter().map(mnr).max()?;
            let straight = i64::from(mnr(&a.points[1]) == deepest);
            Some((k, 2 * (st - 1), 2 * (ss - 1) + straight, a.lane))
        })
        .collect();
    let mut out = Vec::new();
    for &(ka, ta, sa, la) in &spans {
        for &(kb, tb, sb, lb) in &spans {
            let inside = tb <= ta && sa <= sb && (ta, sa) != (tb, sb);
            if inside && la >= lb {
                out.push(format!(
                    "return {ka} (span {ta} to {sa}, lane {la}) lies inside return {kb} (span {tb} to {sb}, lane {lb}) and is not on a lower lane"
                ));
            }
        }
    }
    out
}

pub(super) fn unrouted(l: &Layout) -> Vec<String> {
    l.arrows
        .iter()
        .enumerate()
        .filter(|(_, a)| a.points.len() < 2)
        .map(|(k, _)| format!("arrow {k} has no route"))
        .collect()
}

pub(super) fn guaranteed(l: &Layout) -> Vec<String> {
    let mut out = Vec::new();
    for check in [
        straight,
        through_a_state,
        through_a_label,
        ends_out_of_order,
        wrong_sides,
        nested_lanes,
        unrouted,
    ] {
        out.extend(check(l));
    }
    out.extend(too_close(l));
    if l.unrepaired > 0 {
        out.push(format!(
            "unrepaired is {}: the engine left runs too close",
            l.unrepaired
        ));
    }
    out
}

fn each_layout(check: fn(&Layout) -> Vec<String>) {
    let mut failed = Vec::new();
    for (name, _, l) in layouts() {
        failed.extend(check(&l).into_iter().map(|f| format!("{name}: {f}")));
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn every_route_is_straight_runs_on_integer_points() {
    each_layout(straight);
}

#[test]
fn no_route_goes_through_a_state() {
    each_layout(through_a_state);
}

#[test]
fn no_route_goes_through_the_label_of_another_arrow() {
    each_layout(through_a_label);
}

#[test]
fn every_arrow_leaves_and_comes_in_on_the_sides_of_its_direction() {
    each_layout(wrong_sides);
}

#[test]
fn a_return_inside_another_is_on_a_lower_lane() {
    each_layout(nested_lanes);
}

#[test]
fn every_arrow_has_a_route() {
    each_layout(unrouted);
}

#[test]
fn no_two_routes_lie_on_one_line_or_closer_than_4_5_px_and_nothing_is_left_unrepaired() {
    each_layout(|l| {
        let mut out = too_close(l);
        if l.unrepaired > 0 {
            out.push(format!("unrepaired is {}", l.unrepaired));
        }
        out
    });
}

#[test]
fn the_ends_of_one_side_keep_their_order_in_the_channel_beside_the_state() {
    each_layout(ends_out_of_order);
}

#[test]
fn every_layout_ends_in_time_and_gives_the_same_bytes_twice() {
    let started = Instant::now();
    for (name, input) in inputs() {
        let t = Instant::now();
        let text = diagram_layout::layout(&request(input));
        assert!(
            t.elapsed() < Duration::from_secs(10),
            "{name}: more than 10 s"
        );
        assert!(text.starts_with("v 2\n"), "{name}: the version line");
        assert_eq!(
            text,
            diagram_layout::layout(&request(input)),
            "{name}: the same bytes at a second run"
        );
        assert_eq!(
            diagram_layout::record(input),
            diagram_layout::record(input),
            "{name}: the same record twice"
        );
    }
    assert!(
        started.elapsed() < Duration::from_secs(300),
        "the whole set in 5 minutes"
    );
}

fn hostile() -> Vec<(String, String)> {
    let rep = |s: &str, n: usize| s.repeat(n);
    let to_each = |n: usize, back: bool| -> String {
        (1..=n)
            .map(|i| {
                if back {
                    format!("edge 0 {i} 100 50\nedge {i} 0 100 50\n")
                } else {
                    format!("edge 0 {i} 100 50\n")
                }
            })
            .collect()
    };
    let base = "node 400 200 1\nnode 400 200\nnode 400 200\nedge 0 1 100 50\nedge 1 2 100 50\nedge 2 0 100 50\nedge 1 1 80 40\n";
    let cases: Vec<(&str, String)> = vec![
        ("empty", String::new()),
        ("no states", "edge 0 1 10 10\nedge 1 0 10 10\n".into()),
        ("one state", "node 400 200 1\n".into()),
        ("self loop only", "node 400 200 1\nedge 0 0 100 50\n".into()),
        ("arrow to a missing state", "node 400 200 1\nnode 400 200\nedge 0 7 100 50\nedge 9 0 10 10\n".into()),
        ("arrow listed twice", format!("node 400 200 1\nnode 400 200\n{}{}", rep("edge 0 1 100 50\n", 2), rep("edge 1 0 100 50\n", 2))),
        ("300 states in one layer", format!("node 400 200 1\n{}{}", rep("node 400 200\n", 300), to_each(300, false))),
        ("300 in one layer with returns", format!("node 400 200 1\n{}{}", rep("node 400 200\n", 300), to_each(300, true))),
        ("60 parallel arrows", format!("node 400 200 1\nnode 400 200\n{}", rep("edge 0 1 100 50\n", 60))),
        ("60 arrows out to 60 states", format!("node 400 200 1\n{}{}", rep("node 400 200\n", 60), to_each(60, false))),
        ("60 returns into one state", format!("node 400 200 1\n{}{}", rep("node 400 200\n", 60), (1..=60).map(|i| format!("edge {} {i} 100 50\nedge {i} 0 100 50\n", i - 1)).collect::<String>())),
        ("route zeros", format!("route 0 0 0 0 0 0 0 0 0\n{base}")),
        ("route negative", format!("route -5 -5 -5 -5 -5 -5 -5 -5 -5\n{base}")),
        ("route 1e9", format!("route {}\n{base}", ["1000000000"; 9].join(" "))),
        ("route not numbers", format!("route a b c d e f g h i\n{base}")),
        ("route missing fields", format!("route 400\n{base}")),
        ("route twice", format!("route 80 80 100 120 60 40 40 0 8\nroute 3200 360 220 260 260 240 300 160 35\n{base}")),
        ("sep 0", format!("sep 0 0\n{base}")),
        ("sep negative", format!("sep -1000 -1000\n{base}")),
        ("sep huge", format!("sep 9000000000000000000 9000000000000000000\n{base}")),
        ("max 0", format!("max 0\n{base}")),
        ("max negative", format!("max -100\n{base}")),
        ("a return over a chain of 40", format!("node 400 200 1\n{}{}edge 40 0 100 50\n", rep("node 400 200\n", 40), (0..40).map(|i| format!("edge {i} {} 100 50\n", i + 1)).collect::<String>())),
        ("frame points nested", "node 400 200 1 0 1\nnode 400 200 0 0 1\nnode 400 200 1\nnode 400 200\nedge 0 1 10 10\nedge 1 2 10 10\nedge 2 3 100 50\nedge 3 2 100 50\nedge 0 3 10 10\n".into()),
        ("a label 5000 characters wide", "node 400 200 1\nnode 400 200\nedge 0 1 500000 50\nedge 1 0 500000 50\nedge 1 1 500000 50\n".into()),
        ("a label at the i64 limit", "node 400 200 1\nnode 400 200\nedge 0 1 9223372036854775807 9223372036854775807\nedge 1 0 9223372036854775807 50\n".into()),
        ("states of size 0", "node 0 0 1\nnode 0 0\nedge 0 1 100 50\nedge 1 0 100 50\n".into()),
        ("negative sizes", "node -400 -200 1\nnode -400 -200\nedge 0 1 100 50\nedge 1 0 100 50\nedge 1 1 10 10\n".into()),
        ("a state at the i64 limit", "node 9223372036854775807 9223372036854775807 1\nnode 400 200\nedge 0 1 100 50\nedge 1 0 100 50\n".into()),
        ("a state at the negative i64 limit", "node -9223372036854775807 -9223372036854775807 1\nnode 400 200\nedge 0 1 100 50\nedge 1 0 100 50\n".into()),
        ("several dots and initial states", "node 0 0 1 0 0 1\nnode 0 0 1 0 0 1\nnode 400 200 1\nnode 400 200 1\nedge 0 2 10 10\nedge 1 3 10 10\nedge 2 3 10 10\nedge 3 2 10 10\n".into()),
        ("an arrow end past u64", "node 400 200 1\nedge 0 18446744073709551615 10 10\nedge 18446744073709551615 0 10 10\n".into()),
        ("names, tabs, CR and junk", "node 400 200 1 x y\r\nnode\t400\t200\n\n\nedge 0 1 a b\nedge 0 1\nfoo bar\n".into()),
        ("a self loop on a frame point", "node 791 321 0 0 0 0\nnode 762 375 0 0 0 1\nnode 909 623 0 0 0 0\nnode 511 485 0 0 1 0\nnode 1523 364 1 0 0 0\nnode 1640 553 0 0 0 0\nnode 1485 152 0 0 0 1\nnode 414 352 1 0 0 0\nnode 1173 221 0 0 0 0\nnode 1500 376 1 0 0 0\nnode 1165 181 1 0 0 0\nnode 1489 272 0 0 1 0\nnode 457 179 0 0 1 0\nnode 1663 649 0 0 0 0\nnode 505 602 1 0 0 0\nedge 12 12 1534 58\nedge 12 12 631 10\nedge 1 4 470 148\nedge 0 3 2303 79\nedge 7 5 678 224\nedge 2 7 312 216\nedge 5 0 1953 0\nedge 8 10 967 266\nedge 6 11 1839 189\nedge 0 14 468 293\nedge 6 4 1630 286\nedge 2 3 1585 230\nedge 0 14 15 14\nedge 12 4 1579 75\nedge 8 11 259 8\nedge 3 12 1670 256\nedge 7 8 2439 233\nedge 14 10 923 184\nedge 11 2 323 164\nedge 5 13 1764 31\nedge 8 1 1825 106\nedge 7 10 127 287\nedge 6 1 484 17\nedge 2 9 2430 220\nedge 3 1 951 277\nedge 1 12 1290 120\nedge 12 5 1728 287\nedge 10 10 1325 145\nedge 11 10 40 265\nedge 7 6 1849 160\n".into()),
        ("frame points and dots anywhere", "dir D\nnode 169 157 0 0 0 0\nnode 562 113 0 0 0 0\nnode 1203 555 0 0 0 0\nnode 872 602 1 0 0 0\nnode 502 570 0 0 0 0\nedge 1 0 423 284\nedge 4 1 2226 285\nedge 1 2 409 215\nedge 1 0 1821 175\nedge 3 1 1690 35\nedge 1 4 1209 217\nedge 3 2 2281 281\nedge 0 2 444 12\nedge 1 2 2291 220\nedge 1 1 321 172\nedge 4 4 465 120\nedge 4 3 1841 139\nedge 0 2 1544 12\nedge 1 3 833 15\nedge 1 3 1730 41\nedge 3 2 1966 276\nedge 4 1 2155 272\nedge 2 2 353 115\nedge 0 3 1545 9\nedge 3 4 1686 149\nedge 2 3 1431 154\nedge 2 2 657 198\nedge 0 3 1956 283\nedge 2 4 1138 45\nedge 3 1 1080 74\nedge 4 2 452 236\nedge 0 2 2318 226\nedge 0 0 1061 56\nedge 1 4 1923 21\nedge 3 0 1129 102\nedge 2 4 600 46\nedge 1 4 1620 184\nedge 2 0 2478 86\nedge 0 0 747 9\nedge 1 4 569 150\nedge 3 2 2333 24\nedge 0 4 2422 52\n".into()),
    ];
    let mut out = Vec::new();
    for (what, body) in cases {
        out.push((what.to_string(), body.clone()));
        out.push((format!("{what}, top to bottom"), format!("dir D\n{body}")));
    }
    out
}

fn answered_or_refused(what: &str, input: &str) -> Result<bool, String> {
    let text = if input.starts_with("v 2\n") {
        diagram_layout::layout(input)
    } else {
        diagram_layout::layout(&request(input))
    };
    let mut rows = text.lines();
    if rows.next() != Some("v 2") {
        return Err(format!("{what}: no version line"));
    }
    if let Some(e) = text.lines().find(|r| r.starts_with("error ")) {
        let mut p = e.splitn(3, ' ');
        let (_, line, message) = (p.next(), p.next(), p.next());
        if line.and_then(|l| l.parse::<usize>().ok()).is_none() || message.is_none_or(str::is_empty)
        {
            return Err(format!(
                "{what}: a refusal without a line number and a message: {e}"
            ));
        }
        return Ok(false);
    }
    let l = read(input, &diagram_layout::record(input));
    let edges = input.lines().filter(|r| r.starts_with("edge ")).count();
    let routes = text.lines().filter(|r| r.starts_with("route ")).count();
    let mut failed = guaranteed(&l);
    if routes != edges {
        failed.push(format!("{routes} routes for {edges} arrows"));
    }
    if failed.is_empty() {
        Ok(true)
    } else {
        Err(format!("{what}: answered wrongly: {}", failed.join("; ")))
    }
}

#[test]
fn hostile_inputs_are_answered_right_or_refused_with_a_message() {
    let mut failed = Vec::new();
    let (mut answered, mut refused) = (0, 0);
    let cases = hostile();
    assert_eq!(cases.len(), 70, "the hostile inputs");
    for (what, input) in &cases {
        let t = Instant::now();
        match answered_or_refused(what, input) {
            Ok(true) => answered += 1,
            Ok(false) => refused += 1,
            Err(e) => failed.push(e),
        }
        assert!(t.elapsed() < Duration::from_secs(60), "{what}: in time");
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(
        answered > 0 && refused > 0,
        "{answered} answered, {refused} refused"
    );
}

#[test]
fn a_request_without_its_version_is_refused() {
    let body = "dir R\nnode 600 360 1 0\nnode 600 360 0 0\nedge 0 1 300 170\n";
    for (input, line) in [
        (body.to_string(), 1),
        (format!("v 1\n{body}"), 1),
        (format!("{body}v 2\n"), 1),
        (String::new(), 0),
    ] {
        let text = diagram_layout::layout(&input);
        assert!(
            text.starts_with(&format!("v 2\nerror {line} ")),
            "{input:?} gives {text:?}"
        );
    }
    assert!(!diagram_layout::layout(&request(body)).contains("\nerror "));
}

#[test]
fn two_arrows_for_one_pair_and_two_loops_on_a_state_are_refused() {
    let states = "v 2\nnode 600 360 1 0\nnode 600 360 0 0\n";
    for (extra, line) in [
        ("edge 0 1 300 170\nedge 0 1 200 170\n", 5),
        ("edge 1 1 300 170\nedge 0 1 300 170\nedge 1 1 200 170\n", 6),
    ] {
        let text = diagram_layout::layout(&format!("{states}{extra}"));
        assert!(
            text.starts_with(&format!("v 2\nerror {line} a second arrow from ")),
            "{extra:?} gives {text:?}"
        );
    }
}

#[test]
fn the_failing_inputs_of_random_testing_keep_every_guaranteed_property() {
    let mut failed = Vec::new();
    for (name, input) in [
        (
            "start arrows through a state",
            include_str!("../../fixtures/layout/start-dot-through-a-state.txt"),
        ),
        (
            "frame points through a state",
            include_str!("../../fixtures/layout/frame-through-a-state.txt"),
        ),
        (
            "an error 0",
            include_str!("../../fixtures/layout/frame-error-0.txt"),
        ),
        (
            "runs 1.8 px apart",
            include_str!("../../fixtures/layout/runs-too-close.txt"),
        ),
        (
            "returns from a short state",
            include_str!("../../fixtures/layout/returns-from-a-short-state.txt"),
        ),
        (
            "a start dot with one arrow",
            include_str!("../../fixtures/layout/start-dot-one-arrow.txt"),
        ),
        (
            "two arrows on one line",
            include_str!("../../fixtures/layout/two-arrows-on-one-line.txt"),
        ),
        (
            "runs 4.4 px apart at the low ends",
            include_str!("../../fixtures/layout/low-ends-4-4-px.txt"),
        ),
        (
            "fallback levels stacked in one channel",
            include_str!("../../fixtures/layout/stacked-fallback-levels.txt"),
        ),
        (
            "an empty band above a frame arrow",
            include_str!("../../fixtures/layout/empty-band-rstage.txt"),
        ),
    ] {
        match answered_or_refused(name, input) {
            Ok(true) => {}
            Ok(false) => failed.push(format!("{name}: refused")),
            Err(e) => failed.push(e),
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn a_return_drops_beside_the_label_of_another_return() {
    let input = include_str!("../../fixtures/layout/label-through-return.txt");
    let l = read(input, &diagram_layout::record(input));
    let failed = guaranteed(&l);
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(l.arrows.iter().filter(|a| a.back).count() >= 2);
}

fn read_text(text: &str) -> Value {
    let mut lines = text.lines();
    assert_eq!(lines.next(), Some("v 2"));
    let mut nodes = Vec::new();
    let mut arrows = serde_json::Map::new();
    let (mut size, mut dot, mut start) = (Value::Null, Value::Null, Value::Null);
    let num = |s: &str| s.parse::<i64>().expect("a number");
    for line in lines {
        let p: Vec<&str> = line.split(' ').collect();
        match p[0] {
            "size" => size = serde_json::json!([num(p[1]), num(p[2])]),
            "node" => nodes.push(serde_json::json!([
                num(p[1]),
                num(p[2]),
                num(p[3]),
                num(p[4])
            ])),
            "dot" => dot = serde_json::json!([num(p[1]), num(p[2])]),
            "start" => {
                let n = num(p[1]) as usize;
                start = (0..n)
                    .map(|i| serde_json::json!([num(p[2 + 2 * i]), num(p[3 + 2 * i])]))
                    .collect();
            }
            "route" => {
                let n = num(p[10]) as usize;
                arrows.insert(
                    p[1].to_string(),
                    serde_json::json!({
                        "out": [p[2], num(p[3]), num(p[4])],
                        "in": [p[5], num(p[6]), num(p[7])],
                        "return": p[8] == "1",
                        "lane": num(p[9]),
                        "points": (0..n).map(|i| serde_json::json!([num(p[11 + 2 * i]), num(p[12 + 2 * i])])).collect::<Vec<_>>(),
                        "tracks": [],
                        "label": null,
                    }),
                );
            }
            "track" => {
                if let Some(a) = arrows.get_mut(p[1]) {
                    a["tracks"]
                        .as_array_mut()
                        .expect("tracks")
                        .push(serde_json::json!([num(p[2]), num(p[3])]));
                }
            }
            "label" => {
                if let Some(a) = arrows.get_mut(p[1]) {
                    a["label"] = serde_json::json!([num(p[2]), num(p[3]), num(p[4]), num(p[5])]);
                }
            }
            _ => {}
        }
    }
    serde_json::json!({"size": size, "nodes": nodes, "dot": dot, "start": start, "arrows": arrows})
}

#[test]
fn the_routes_equal_the_toy_routers_on_a_fixed_subset() {
    let mut n = 0;
    for line in REFERENCE.lines().filter(|l| !l.trim().is_empty()) {
        let r: Value = serde_json::from_str(line).expect("a reference line");
        let name = r["name"].as_str().expect("a name");
        let got = read_text(&diagram_layout::layout(&request(
            r["input"].as_str().expect("an input"),
        )));
        let want = &r["expected"];
        for key in ["size", "nodes", "dot", "start"] {
            assert_eq!(got[key], want[key], "{name}: {key}");
        }
        let (g, w) = (
            got["arrows"].as_object().expect("arrows"),
            want["arrows"].as_object().expect("arrows"),
        );
        assert_eq!(g.len(), w.len(), "{name}: the count of arrows");
        for (k, wa) in w {
            for f in ["points", "out", "in", "tracks", "label", "return", "lane"] {
                assert_eq!(g[k][f], wa[f], "{name}: arrow {k}: {f}");
            }
        }
        n += 1;
    }
    assert_eq!(n, 12, "the subset holds {n} layouts");
}

#[test]
fn the_measured_preferences_are_not_worse_than_recorded() {
    let mut measured: BTreeMap<&str, [i64; 3]> = BTreeMap::new();
    for (_, _, l) in layouts() {
        let dir = if l.down { "down" } else { "across" };
        let entry = measured.entry(dir).or_insert([0, 0, 0]);
        let all = lines(&l);
        for (i, (_, pa)) in all.iter().enumerate() {
            for (_, pb) in &all[i + 1..] {
                for ((ax, ay), (bx, by)) in segments(pa) {
                    for ((cx, cy), (dx, dy)) in segments(pb) {
                        let cross =
                            |(hx0, hx1, hy): (i64, i64, i64), (vx, vy0, vy1): (i64, i64, i64)| {
                                hx0.min(hx1) < vx
                                    && vx < hx0.max(hx1)
                                    && vy0.min(vy1) < hy
                                    && hy < vy0.max(vy1)
                            };
                        if (ay == by && cx == dx && cross((ax, bx, ay), (cx, cy, dy)))
                            || (ax == bx && cy == dy && cross((cx, dx, cy), (ax, ay, by)))
                        {
                            entry[0] += 1;
                        }
                    }
                }
            }
        }
        let maj = |p: (i64, i64)| if l.down { p.1 } else { p.0 };
        let mnr = |p: (i64, i64)| if l.down { p.0 } else { p.1 };
        let (far, near) = if l.down { ("b", "t") } else { ("r", "l") };
        for a in &l.arrows {
            if a.self_loop {
                continue;
            }
            entry[1] += segments(&a.points)
                .iter()
                .filter(|(p, q)| maj(*p) == maj(*q) && mnr(*p) != mnr(*q))
                .count() as i64;
            if a.back {
                continue;
            }
            for (e, is_out) in [(&a.out, true), (&a.into, false)] {
                if (is_out && e.side != far) || (!is_out && e.side != near) {
                    continue;
                }
                let Some(&s) = l.slot_of_state.get(&e.state) else {
                    continue;
                };
                let channel = if is_out { s } else { s - 1 };
                let pts: Vec<(i64, i64)> = if is_out {
                    a.points.clone()
                } else {
                    a.points.iter().rev().copied().collect()
                };
                let track = if is_out {
                    a.tracks.first()
                } else {
                    a.tracks.last()
                };
                if pts.len() >= 3
                    && track.is_some_and(|t| t.0 == channel)
                    && maj(pts[1]) == maj(pts[2])
                {
                    let step = (mnr(pts[2]) - mnr(pts[1])).abs();
                    if step > 0 && 2 * step < 3 * l.port {
                        entry[2] += 1;
                    }
                }
            }
        }
    }
    let mut recorded: BTreeMap<String, [i64; 3]> = BTreeMap::new();
    for line in PREFERENCES
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
    {
        let p: Vec<&str> = line.split('\t').collect();
        recorded.insert(
            p[0].to_string(),
            [
                p[1].parse().expect("n"),
                p[2].parse().expect("n"),
                p[3].parse().expect("n"),
            ],
        );
    }
    for (dir, m) in &measured {
        let r = recorded.get(*dir).copied().unwrap_or([0, 0, 0]);
        let names = ["crossings", "lane changes", "small steps"];
        for i in 0..3 {
            assert!(
                m[i] <= r[i],
                "{dir}: {} got worse: {} against the recorded {} (measured {m:?})",
                names[i],
                m[i],
                r[i]
            );
            assert!(
                m[i] >= r[i],
                "{dir}: {} got better: {} against the recorded {}: write the new numbers into tests/fixtures/layout/route-preferences.tsv (measured {m:?})",
                names[i],
                m[i],
                r[i]
            );
        }
    }
}

#[cfg(feature = "test-hooks")]
#[test]
fn the_free_level_falls_back_beyond_the_channel_and_stacks_without_a_fault() {
    let input = include_str!("../../fixtures/layout/stacked-fallback-levels.txt");
    let before = diagram_layout::dogleg_fallbacks();
    let text = diagram_layout::layout(input);
    let after = diagram_layout::dogleg_fallbacks();
    assert!(
        after.0 >= before.0 + 2 && after.1 > before.1,
        "{before:?} {after:?}"
    );
    assert!(!text.contains("\nerror "));
    let l = read(input, &diagram_layout::record(input));
    let failed = guaranteed(&l);
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn no_empty_band_across_the_drawing_is_wider_than_the_room_a_label_and_two_lanes() {
    let input = include_str!("../../fixtures/layout/empty-band-rstage.txt");
    let text = diagram_layout::layout(input);
    let num = |s: &str| s.parse::<i64>().expect("a number");
    let mut spans: Vec<(i64, i64)> = Vec::new();
    let mut tallest = 0;
    for row in text.lines() {
        let p: Vec<&str> = row.split(' ').collect();
        match p[0] {
            "node" if p[2] != p[4] => spans.push((num(p[2]), num(p[4]))),
            "label" => {
                spans.push((num(p[3]), num(p[5])));
                tallest = tallest.max(num(p[5]) - num(p[3]));
            }
            "route" => {
                let pts: Vec<i64> = p[11..].iter().map(|s| num(s)).collect();
                for w in pts.chunks(2).collect::<Vec<_>>().windows(2) {
                    if w[0][1] == w[1][1] {
                        spans.push((w[0][1], w[0][1]));
                    }
                }
            }
            _ => {}
        }
    }
    spans.sort_unstable();
    let mut widest = 0;
    let mut covered = spans[0].1;
    for &(lo, hi) in &spans[1..] {
        widest = widest.max(lo - covered);
        covered = covered.max(hi);
    }
    let bound = 460 + tallest + 2 * 90;
    assert!(
        widest <= bound,
        "a band of {widest} tenths across the drawing, more than {bound}"
    );
}
