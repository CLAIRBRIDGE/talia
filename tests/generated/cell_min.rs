//! The minimizer of the instance tests. It works on the cell and the shape of
//! the entry, never on text, so a model with several files keeps its files:
//! it removes indexes, clash declarations, links, properties, actions and the
//! optional parts of the cell while the finding keeps its signature.

use std::time::{Duration, Instant};

use crate::generated::{
    cell_forms::{Dom, Link, Shape},
    cells::{ActKind, Cell},
};

pub struct Minimized {
    pub cell: Cell,
    pub shape: Shape,
    pub tries: usize,
    pub kept: usize,
    pub secs: f64,
}

/// Each smaller model one edit away.
fn candidates(cell: &Cell, shape: &Shape) -> Vec<(Cell, Shape)> {
    let mut out = Vec::new();
    let mut shape_edit = |edit: &dyn Fn(&mut Shape)| {
        let mut next = shape.clone();
        edit(&mut next);
        out.push((cell.clone(), next));
    };
    if let Some(dom) = shape.dom.shrink() {
        shape_edit(&|s| {
            s.dom = dom.clone();
            if s.link.guard.is_some_and(|g| g >= dom.size()) {
                s.link.guard = Some(0);
            }
        });
    }
    if let Dom::Param(n, true) = shape.dom {
        shape_edit(&|s| s.dom = Dom::Param(n, false));
    }
    if !matches!(shape.dom, Dom::Range(_)) {
        shape_edit(&|s| s.dom = Dom::Range(s.dom.size()));
    }
    if !shape.clash.is_empty() {
        shape_edit(&|s| s.clash.clear());
    }
    for at in 0..shape.clash.len() {
        shape_edit(&|s| {
            s.clash.remove(at);
        });
    }
    if !shape.link.free() {
        shape_edit(&|s| s.link = Link::default());
    }
    if shape.link.outside {
        shape_edit(&|s| s.link.outside = false);
    }
    if shape.link.own_state {
        shape_edit(&|s| s.link.own_state = false);
    }
    if shape.link.guard.is_some() {
        shape_edit(&|s| s.link.guard = None);
    }
    for at in 0..shape.own.len() {
        shape_edit(&|s| {
            let (name, _) = s.own.remove(at);
            s.check.retain(|c| *c != name);
        });
    }
    for at in 0..shape.check.len() {
        if shape.check.len() > 1 {
            shape_edit(&|s| {
                s.check.remove(at);
            });
        }
    }
    let mut cell_edit = |edit: &dyn Fn(&mut Cell)| {
        let mut next = cell.clone();
        edit(&mut next);
        out.push((next, shape.clone()));
    };
    if cell.file != "cell" {
        cell_edit(&|c| c.file = "cell".into());
    }
    let live: Vec<usize> = cell.live_props().map(|(at, _)| at).collect();
    if live.len() > 1 {
        for at in live {
            cell_edit(&|c| c.props[at].removed = true);
        }
    }
    for (at, action) in cell.actions.iter().enumerate() {
        if action.removed {
            continue;
        }
        if action.kind != ActKind::Inc {
            cell_edit(&|c| {
                c.actions[at].removed = true;
                match c.actions[at].kind {
                    ActKind::Add => c.k = None,
                    ActKind::Flip => c.has_m = false,
                    _ => {}
                }
            });
        }
        if action.assert.is_some() {
            cell_edit(&|c| c.actions[at].assert = None);
        }
    }
    if cell.jump {
        cell_edit(&|c| c.jump = false);
    }
    if cell.const_d {
        cell_edit(&|c| c.const_d = false);
    }
    if cell.id {
        cell_edit(&|c| c.id = false);
    }
    if cell.builtin != 0 {
        cell_edit(&|c| c.builtin = 0);
    }
    if cell.use_fn {
        cell_edit(&|c| c.use_fn = false);
    }
    if cell.use_derived {
        cell_edit(&|c| c.use_derived = false);
    }
    if cell.use_const {
        cell_edit(&|c| c.use_const = false);
    }
    if !cell.fair.is_empty() {
        cell_edit(&|c| c.fair.clear());
    }
    if cell.top > 2 {
        cell_edit(&|c| c.top = 2);
    }
    out
}

/// Takes each edit that keeps `fails` true, until none does or the time is over.
pub fn minimize(
    cell: &Cell,
    shape: &Shape,
    fails: &dyn Fn(&Cell, &Shape) -> bool,
    budget: Duration,
) -> Minimized {
    let start = Instant::now();
    let mut result = Minimized {
        cell: cell.clone(),
        shape: shape.clone(),
        tries: 0,
        kept: 0,
        secs: 0.0,
    };
    'outer: loop {
        for (next_cell, next_shape) in candidates(&result.cell, &result.shape) {
            if start.elapsed() > budget {
                break 'outer;
            }
            result.tries += 1;
            if fails(&next_cell, &next_shape) {
                result.cell = next_cell;
                result.shape = next_shape;
                result.kept += 1;
                continue 'outer;
            }
        }
        break;
    }
    result.secs = start.elapsed().as_secs_f64();
    result
}
