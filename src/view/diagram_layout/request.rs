use std::collections::BTreeSet;

use super::{KNOB_RANGES, VERSION};

pub(crate) const MAX_SIZE: i64 = 100_000;
pub(crate) const MAX_NODES: usize = 1_000;
pub(crate) const MAX_EDGES: usize = 3_000;
const SEP_RANGE: (i64, i64) = (0, 3_200);
const MAX_RANGE: (i64, i64) = (100, MAX_SIZE);
const KNOB_NAMES: [&str; 9] = [
    "rows", "port", "label", "state", "wrap", "lane", "track", "corner", "weight",
];

#[derive(Debug, PartialEq)]
pub(crate) struct Refused {
    pub(crate) line: usize,
    pub(crate) text: String,
}

fn refuse<T>(line: usize, text: impl Into<String>) -> Result<T, Refused> {
    Err(Refused {
        line,
        text: text.into(),
    })
}

fn number(line: usize, what: &str, s: &str, (lo, hi): (i64, i64)) -> Result<i64, Refused> {
    match s.parse::<i64>() {
        Ok(n) if (lo..=hi).contains(&n) => Ok(n),
        Ok(n) => refuse(line, format!("{what} is {n}; it must be from {lo} to {hi}")),
        Err(_) => refuse(
            line,
            format!("{what} is `{s}`, which is not a whole number"),
        ),
    }
}

fn flag(line: usize, what: &str, s: Option<&&str>) -> Result<bool, Refused> {
    match s.copied() {
        None | Some("0") => Ok(false),
        Some("1") => Ok(true),
        Some(other) => refuse(
            line,
            format!("the flag {what} is `{other}`; it must be 0 or 1"),
        ),
    }
}

struct NodeFlags {
    border: bool,
    dot: bool,
}

pub(crate) fn check(input: &str) -> Result<(), Refused> {
    let lines: Vec<(usize, Vec<&str>)> = input
        .lines()
        .enumerate()
        .map(|(i, l)| (i + 1, l.split_whitespace().collect::<Vec<&str>>()))
        .filter(|(_, p)| !p.is_empty())
        .collect();
    let version = format!("v {VERSION}");
    match lines.first() {
        Some((_, p)) if p.join(" ") == version => {}
        Some((n, p)) if p.first() == Some(&"v") => {
            return refuse(
                *n,
                format!(
                    "the request is in version `{}`; this engine reads `{version}`: use a page and a Talia of the same release",
                    p.join(" ")
                ),
            );
        }
        Some((n, _)) => {
            return refuse(
                *n,
                format!(
                    "the request has no version line; its first line must be `{version}`: use a page and a Talia of the same release"
                ),
            );
        }
        None => {
            return refuse(
                0,
                format!("the request is empty; its first line must be `{version}`"),
            );
        }
    }
    let mut nodes: Vec<NodeFlags> = Vec::new();
    let mut edges: Vec<(usize, usize, usize)> = Vec::new();
    let mut given: BTreeSet<&str> = BTreeSet::new();
    for (n, p) in lines.iter().skip(1) {
        let n = *n;
        let kind = p[0];
        let args = &p[1..];
        let arity = |lo: usize, hi: usize| -> Result<(), Refused> {
            if (lo..=hi).contains(&args.len()) {
                Ok(())
            } else if lo == hi {
                refuse(
                    n,
                    format!(
                        "`{kind}` takes {lo} numbers, and this line has {}",
                        args.len()
                    ),
                )
            } else {
                refuse(
                    n,
                    format!(
                        "`{kind}` takes {lo} to {hi} numbers, and this line has {}",
                        args.len()
                    ),
                )
            }
        };
        if matches!(kind, "route" | "dir" | "max" | "sep") && !given.insert(kind) {
            return refuse(n, format!("`{kind}` is given twice"));
        }
        match kind {
            "v" => return refuse(n, "the version line `v` may only be the first line"),
            "route" => {
                arity(9, 9)?;
                for (i, s) in args.iter().enumerate() {
                    number(
                        n,
                        &format!("the {} number", KNOB_NAMES[i]),
                        s,
                        KNOB_RANGES[i],
                    )?;
                }
            }
            "dir" => {
                arity(1, 1)?;
                if !matches!(args[0], "R" | "D") {
                    return refuse(
                        n,
                        format!("the direction is `{}`; it must be R or D", args[0]),
                    );
                }
            }
            "max" => {
                arity(1, 1)?;
                number(n, "the width limit", args[0], MAX_RANGE)?;
            }
            "sep" => {
                arity(2, 2)?;
                number(n, "the room between states", args[0], SEP_RANGE)?;
                number(n, "the room between other items", args[1], SEP_RANGE)?;
            }
            "node" => {
                arity(2, 6)?;
                if nodes.len() == MAX_NODES {
                    return refuse(n, format!("the request has more than {MAX_NODES} nodes"));
                }
                number(n, "the width", args[0], (0, MAX_SIZE))?;
                number(n, "the height", args[1], (0, MAX_SIZE))?;
                let initial = flag(n, "INITIAL", args.get(2))?;
                let any = flag(n, "ANY", args.get(3))?;
                let border = flag(n, "BORDER", args.get(4))?;
                let dot = flag(n, "DOT", args.get(5))?;
                if u8::from(any) + u8::from(border) + u8::from(dot) > 1
                    || (initial && (border || dot))
                {
                    return refuse(
                        n,
                        "a node is one of: a state (initial or not), the `any` box, a frame point, the start dot",
                    );
                }
                if dot && nodes.iter().any(|f| f.dot) {
                    return refuse(n, "a second start dot; a diagram has at most one");
                }
                nodes.push(NodeFlags { border, dot });
            }
            "edge" => {
                arity(4, 4)?;
                if edges.len() == MAX_EDGES {
                    return refuse(n, format!("the request has more than {MAX_EDGES} arrows"));
                }
                let index = |s: &str| s.parse::<usize>().ok();
                let (Some(from), Some(to)) = (index(args[0]), index(args[1])) else {
                    return refuse(
                        n,
                        format!(
                            "the arrow `{} {}` has an end that is not a node number",
                            args[0], args[1]
                        ),
                    );
                };
                number(n, "the label's width", args[2], (0, MAX_SIZE))?;
                number(n, "the label's height", args[3], (0, MAX_SIZE))?;
                edges.push((n, from, to));
            }
            other => return refuse(n, format!("`{other}` is not a line of a layout request")),
        }
    }
    let mut pairs: BTreeSet<(usize, usize)> = BTreeSet::new();
    for &(n, from, to) in &edges {
        let count = nodes.len();
        let (Some(f), Some(t)) = (nodes.get(from), nodes.get(to)) else {
            return refuse(
                n,
                format!(
                    "the arrow {from} to {to} names a node that the request does not have ({count} nodes)"
                ),
            );
        };
        if t.border {
            return refuse(
                n,
                format!(
                    "the arrow {from} to {to} ends on a frame point; a frame point only starts arrows"
                ),
            );
        }
        if t.dot {
            return refuse(
                n,
                format!(
                    "the arrow {from} to {to} ends on the start dot; the start dot only starts arrows"
                ),
            );
        }
        if from == to && (f.border || f.dot) {
            return refuse(
                n,
                format!("a self loop on node {from}, which is not a state"),
            );
        }
        if f.border && edges.iter().filter(|e| e.1 == from).count() > 1 {
            return refuse(
                n,
                format!("a second arrow from frame point {from}; a frame point starts one arrow"),
            );
        }
        if !pairs.insert((from, to)) {
            return refuse(
                n,
                format!(
                    "a second arrow from {from} to {to}; send one arrow for each pair, with all its label lines"
                ),
            );
        }
    }
    Ok(())
}

pub(crate) fn refusal(r: &Refused) -> String {
    format!("v {VERSION}\nerror {} {}\n", r.line, r.text)
}
