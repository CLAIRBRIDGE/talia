use super::*;
use crate::explore::liveness::paged_stack::PagedStack;

enum Starts {
    All { next: usize, end: usize },
    Listed { list: Vec<u32>, next: usize },
}

impl Starts {
    fn next(&mut self, inside: &[u64]) -> Option<u32> {
        match self {
            Starts::All { next, end } => {
                while *next < *end {
                    let vertex = *next;
                    *next += 1;
                    if get(inside, vertex) {
                        return Some(vertex as u32);
                    }
                }
                None
            }
            Starts::Listed { list, next } => {
                let vertex = list.get(*next).copied()?;
                *next += 1;
                Some(vertex)
            }
        }
    }
}

struct Level {
    starts: Starts,
    fresh: u32,
    base: usize,
    truncate: Option<usize>,
}

const VERTEX: usize = 0;
const START: usize = 1;
const NEXT: usize = 2;
const END: usize = 3;
const PENDING: usize = 4;

struct Stacks {
    words: Vec<u32>,
    vertices: PagedStack,
    roots: PagedStack,
    frames: PagedStack,
    successors: PagedStack,
    edges: Vec<(u32, u32)>,
    root: Vec<u64>,
    frame: Vec<u64>,
}

impl Stacks {
    fn new(slots: usize, facts: usize, place: Option<(&std::path::Path, usize)>) -> Self {
        let (folder, budget) = place.map_or((None, usize::MAX), |(folder, budget)| {
            (Some(folder), budget)
        });
        let quarter = budget / 4;
        Stacks {
            words: vec![0u32; slots],
            vertices: PagedStack::new(1, quarter, folder, "vertex"),
            roots: PagedStack::new(1 + facts, quarter, folder, "root"),
            frames: PagedStack::new(PENDING + facts, quarter, folder, "frame"),
            successors: PagedStack::new(1, quarter, folder, "successor"),
            edges: Vec::new(),
            root: vec![0; 1 + facts],
            frame: vec![0; PENDING + facts],
        }
    }

    fn fault(&self) -> Option<String> {
        [&self.vertices, &self.roots, &self.frames, &self.successors]
            .iter()
            .find_map(|stack| stack.fault().map(str::to_string))
    }

    fn visit(&mut self, facts: &Facts<'_, '_, '_>, inside: &[u64], vertex: u32) {
        let position = self.vertices.len();
        assert!(
            position < (u32::MAX - 8) as usize,
            "liveness search: a vertex stack position past the word range"
        );
        self.words[vertex as usize] = 2 + position as u32;
        self.vertices.push(&[vertex as u64]);
        facts.edges(vertex, &mut self.edges);
        self.root.fill(0);
        self.root[0] = position as u64;
        facts.vertex_with(vertex, &self.edges, &mut self.root[1..]);
        self.roots.push(&self.root);
        let start = self.successors.len() as u64;
        for (target, edge) in &self.edges {
            if *target != vertex && get(inside, *target as usize) {
                self.successors
                    .push(&[(u64::from(*target) << 32) | u64::from(*edge)]);
            }
        }
        self.frame.fill(0);
        self.frame[VERTEX] = vertex as u64;
        self.frame[START] = start;
        self.frame[NEXT] = start;
        self.frame[END] = self.successors.len() as u64;
        self.frames.push(&self.frame);
    }

    fn count(&self, counts: &mut Counts) {
        let stacks = [&self.vertices, &self.roots, &self.frames, &self.successors];
        counts.frames = counts.frames.max(self.frames.max_len);
        counts.stack_bytes = counts
            .stack_bytes
            .max(stacks.iter().map(|stack| stack.memory_bytes()).sum());
        counts.stack_spilled = counts
            .stack_spilled
            .max(stacks.iter().map(|stack| stack.max_spilled).sum());
        counts.pages_written += stacks.iter().map(|stack| stack.pages_written).sum::<u64>();
        counts.pages_read += stacks.iter().map(|stack| stack.pages_read).sum::<u64>();
        counts.vertex_index_bytes = counts
            .vertex_index_bytes
            .max(self.words.capacity() * std::mem::size_of::<u32>());
    }
}

pub(super) fn couvreur(
    facts: &Facts<'_, '_, '_>,
    inside: &[u64],
    slots: usize,
    place: Option<(&std::path::Path, usize)>,
    counts: &mut Counts,
    decided: &mut Decided,
) -> Result<(), ()> {
    let peak_before = stack_meter::on().then(stack_meter::peak_resident);
    let width = facts.layout.words;
    let mut stacks = Stacks::new(slots, width, place);
    let mut levels = vec![Level {
        starts: Starts::All {
            next: 0,
            end: slots,
        },
        fresh: 0,
        base: 0,
        truncate: None,
    }];
    let mut merged = facts.zero();
    let mut steps = 0u32;
    let result = loop {
        let Some(level) = levels.last_mut() else {
            break Ok(());
        };
        steps = steps.wrapping_add(1);
        if steps.is_multiple_of(4096) && (timed_out(facts.graph) || stacks.fault().is_some()) {
            break Err(());
        }
        let fresh = level.fresh;
        if stacks.frames.len() == level.base {
            match level.starts.next(inside) {
                Some(vertex) => {
                    if stacks.words[vertex as usize] == fresh {
                        stacks.visit(facts, inside, vertex);
                    }
                }
                None => {
                    let level = levels.pop().unwrap();
                    if let Some(position) = level.truncate {
                        stacks.vertices.truncate(position);
                    }
                }
            }
            continue;
        }
        let frame = stacks.frames.top();
        let vertex = frame[VERTEX] as u32;
        let next = frame[NEXT] as usize;
        if next < frame[END] as usize {
            frame[NEXT] += 1;
            let entry = stacks.successors.get(next, 0);
            let (target, edge) = ((entry >> 32) as u32, entry as u32);
            let word = stacks.words[target as usize];
            if word == DEAD || word == ACCEPTED {
                continue;
            }
            if word == fresh {
                let pending = &mut stacks.frames.top()[PENDING..];
                pending.fill(0);
                facts.edge(vertex, edge, pending);
                stacks.visit(facts, inside, target);
                continue;
            }
            debug_assert!(word >= 2, "liveness search reached an unvisited vertex");
            let position = u64::from(word - 2);
            merged.fill(0);
            facts.edge(vertex, edge, &mut merged);
            while stacks.roots.top()[0] > position {
                stacks.roots.pop_into(&mut stacks.root);
                or(&mut merged, &stacks.root[1..]);
            }
            or(&mut stacks.roots.top()[1..], &merged);
            continue;
        }
        stacks.frames.pop_into(&mut stacks.frame);
        stacks.successors.truncate(stacks.frame[START] as usize);
        let position = (stacks.words[vertex as usize] - 2) as usize;
        if stacks.roots.top()[0] == position as u64 {
            stacks.roots.pop_into(&mut stacks.root);
            let order: Vec<u32> = stacks
                .vertices
                .firsts(position)
                .into_iter()
                .map(|vertex| vertex as u32)
                .collect();
            let members: Vec<u32> = order.iter().rev().copied().collect();
            counts.component_peak_bytes = counts
                .component_peak_bytes
                .max((order.capacity() + members.capacity()) * std::mem::size_of::<u32>());
            counts.components += 1;
            let nested = levels.len() > 1;
            match facts.decide(&stacks.root[1..], &members) {
                Decision::Refine(cause, removed) => {
                    match cause {
                        Cause::Trigger => counts.trigger += 1,
                        Cause::Threaded => counts.threaded += 1,
                        Cause::Strong => counts.strong += 1,
                    }
                    counts.depth = counts.depth.max(levels.len());
                    let mut starts = Vec::new();
                    for member in order {
                        if removed.contains(&member) {
                            stacks.words[member as usize] = DEAD;
                        } else {
                            stacks.words[member as usize] = FRESH;
                            starts.push(member);
                        }
                    }
                    levels.push(Level {
                        starts: Starts::Listed {
                            list: starts,
                            next: 0,
                        },
                        fresh: FRESH,
                        base: stacks.frames.len(),
                        truncate: Some(position),
                    });
                }
                decision => {
                    let mark = if matches!(decision, Decision::Accept) {
                        ACCEPTED
                    } else {
                        DEAD
                    };
                    if nested {
                        if mark == ACCEPTED {
                            counts.nested_accepted += 1;
                        } else {
                            counts.nested_rejected += 1;
                        }
                    }
                    for member in &members {
                        stacks.words[*member as usize] = mark;
                    }
                    stacks.vertices.truncate(position);
                    settle(decided, decision, members);
                }
            }
        } else {
            let pending = &stacks.frames.top()[PENDING..];
            or(&mut stacks.roots.top()[1..], pending);
        }
    };
    stacks.count(counts);
    if let Some(fault) = stacks.fault() {
        if let Some(prepared) = system::live(facts.graph) {
            prepared.read_failed(fault);
        }
        return Err(());
    }
    if let Some(before) = peak_before {
        stack_meter::log_peak(before, counts.frames, counts.stack_bytes);
    }
    result
}
