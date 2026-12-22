use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

const SAMPLE_EVERY: u64 = 100;
const TOP_EXPR: usize = 25;
const TOP_REPEAT: usize = 15;

pub struct Expr {
    kind: String,
    file: String,
    line: usize,
    column: usize,
    start: usize,
    end: usize,
    calls: AtomicU64,
    sampled: AtomicU64,
    repeats: AtomicU64,
}

static ALL: Mutex<Vec<Arc<Expr>>> = Mutex::new(Vec::new());
static STATES: AtomicU64 = AtomicU64::new(0);
static SAMPLED_STATES: AtomicU64 = AtomicU64::new(0);

thread_local! {
    static SAMPLING: Cell<bool> = const { Cell::new(false) };
    static SEEN: RefCell<HashSet<u64>> = RefCell::new(HashSet::new());
}

pub fn register(kind: String, span: &crate::ast::Span) -> Arc<Expr> {
    let expr = Arc::new(Expr {
        kind,
        file: span.file.clone(),
        line: span.line,
        column: span.column,
        start: span.start,
        end: span.end,
        calls: AtomicU64::new(0),
        sampled: AtomicU64::new(0),
        repeats: AtomicU64::new(0),
    });
    if let Ok(mut all) = ALL.lock() {
        all.push(Arc::clone(&expr));
    }
    expr
}

pub fn begin_state() {
    let on = STATES.fetch_add(1, Ordering::Relaxed) % SAMPLE_EVERY == 0;
    if on {
        SAMPLED_STATES.fetch_add(1, Ordering::Relaxed);
    }
    let _ = SAMPLING.try_with(|s| s.set(on));
    let _ = SEEN.try_with(|seen| seen.borrow_mut().clear());
}

#[inline]
pub(in crate::explore) fn call(
    expr: &Expr,
    state: Option<&super::super::State<'_>>,
    environment: &super::super::environment::Environment<'_>,
) {
    expr.calls.fetch_add(1, Ordering::Relaxed);
    if !SAMPLING.try_with(Cell::get).unwrap_or(false) {
        return;
    }
    let mut hasher = std::hash::DefaultHasher::new();
    (expr as *const Expr as usize).hash(&mut hasher);
    state.map(|s| s.0.as_slice()).hash(&mut hasher);
    for slot in environment.iter() {
        slot.hash(&mut hasher);
    }
    let key = hasher.finish();
    expr.sampled.fetch_add(1, Ordering::Relaxed);
    let fresh = SEEN
        .try_with(|seen| seen.borrow_mut().insert(key))
        .unwrap_or(true);
    if !fresh {
        expr.repeats.fetch_add(1, Ordering::Relaxed);
    }
}

fn text(files: &mut HashMap<String, String>, row: &Row) -> String {
    let source = files
        .entry(row.file.clone())
        .or_insert_with(|| std::fs::read_to_string(&row.file).unwrap_or_default());
    let raw = source.get(row.start..row.end).unwrap_or("?");
    let mut short: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if short.chars().count() > 70 {
        short = short.chars().take(67).collect::<String>() + "...";
    }
    short
}

struct Row {
    kind: String,
    file: String,
    line: usize,
    column: usize,
    start: usize,
    end: usize,
    calls: u64,
    sampled: u64,
    repeats: u64,
}

pub fn print(transitions: u64, states: u64) {
    let per = |total: u64, by: u64| {
        if by == 0 {
            0.0
        } else {
            total as f64 / by as f64
        }
    };
    let all = ALL.lock().map(|all| all.clone()).unwrap_or_default();
    let mut rows: HashMap<(String, String, usize, usize, usize, usize), Row> = HashMap::new();
    for expr in &all {
        let key = (
            expr.kind.clone(),
            expr.file.clone(),
            expr.line,
            expr.column,
            expr.start,
            expr.end,
        );
        let row = rows.entry(key).or_insert_with(|| Row {
            kind: expr.kind.clone(),
            file: expr.file.clone(),
            line: expr.line,
            column: expr.column,
            start: expr.start,
            end: expr.end,
            calls: 0,
            sampled: 0,
            repeats: 0,
        });
        row.calls += expr.calls.load(Ordering::Relaxed);
        row.sampled += expr.sampled.load(Ordering::Relaxed);
        row.repeats += expr.repeats.load(Ordering::Relaxed);
    }
    let mut rows: Vec<Row> = rows.into_values().filter(|r| r.calls > 0).collect();
    let total: u64 = rows.iter().map(|r| r.calls).sum();
    let sampled: u64 = rows.iter().map(|r| r.sampled).sum();
    let repeats: u64 = rows.iter().map(|r| r.repeats).sum();
    eprintln!(
        "COUNT_EXPR_TOTAL calls {total} {:.3} {:.3} expressions {}",
        per(total, transitions),
        per(total, states),
        rows.len()
    );
    let mut kinds: HashMap<String, (u64, usize)> = HashMap::new();
    for row in &rows {
        let entry = kinds.entry(row.kind.clone()).or_insert((0, 0));
        entry.0 += row.calls;
        entry.1 += 1;
    }
    let mut kinds: Vec<(String, (u64, usize))> = kinds.into_iter().collect();
    kinds.sort_by(|a, b| b.1.0.cmp(&a.1.0).then_with(|| a.0.cmp(&b.0)));
    for (kind, (calls, exprs)) in &kinds {
        eprintln!(
            "COUNT_KIND {kind} {calls} {:.3} {:.3} {:.1}% expressions {exprs}",
            per(*calls, transitions),
            per(*calls, states),
            100.0 * per(*calls, total)
        );
    }
    let mut files = HashMap::new();
    rows.sort_by(|a, b| b.calls.cmp(&a.calls).then_with(|| a.start.cmp(&b.start)));
    for row in rows.iter().take(TOP_EXPR) {
        eprintln!(
            "COUNT_EXPR {:.3} {:.3} {} {}:{}:{} {}",
            per(row.calls, states),
            per(row.calls, transitions),
            row.kind,
            row.file,
            row.line,
            row.column,
            text(&mut files, row)
        );
    }
    let sampled_states = SAMPLED_STATES.load(Ordering::Relaxed);
    eprintln!(
        "COUNT_REPEAT sampled_states {sampled_states} sampled_calls {sampled} repeats {repeats} ({:.1}%) every {SAMPLE_EVERY}",
        100.0 * per(repeats, sampled)
    );
    rows.sort_by(|a, b| {
        b.repeats
            .cmp(&a.repeats)
            .then_with(|| a.start.cmp(&b.start))
    });
    for row in rows.iter().take(TOP_REPEAT).filter(|r| r.repeats > 0) {
        eprintln!(
            "COUNT_REPEAT {:.3} {}/{} ({:.1}%) {} {}:{}:{} {}",
            per(row.repeats, sampled_states),
            row.repeats,
            row.sampled,
            100.0 * per(row.repeats, row.sampled),
            row.kind,
            row.file,
            row.line,
            row.column,
            text(&mut files, row)
        );
    }
}
