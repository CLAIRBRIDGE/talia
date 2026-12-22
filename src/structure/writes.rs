use super::expressions::is_name;
use super::*;

pub(super) fn delta(next: &Next, updates: &BTreeMap<&str, &[Stmt]>) -> Vec<DeltaGroup> {
    let mut groups = Groups::default();
    push_group(
        &mut groups,
        None,
        next.updates
            .iter()
            .map(|update| write_entry(update, next.conditional, None))
            .collect(),
    );
    let mut visiting = BTreeSet::new();
    for fragment in &next.fragments {
        let Some(name) = call_name(fragment) else {
            continue;
        };
        collect_update_delta(name, updates, &mut visiting, &mut groups);
    }
    groups.values
}

pub(super) fn collect_update_delta(
    name: &str,
    updates: &BTreeMap<&str, &[Stmt]>,
    visiting: &mut BTreeSet<String>,
    groups: &mut Groups,
) {
    if !visiting.insert(name.into()) {
        return;
    }
    if let Some(body) = updates.get(name) {
        collect_update_body(name, body, updates, visiting, groups);
    }
    visiting.remove(name);
}

pub(super) fn collect_update_body(
    name: &str,
    body: &[Stmt],
    updates: &BTreeMap<&str, &[Stmt]>,
    visiting: &mut BTreeSet<String>,
    groups: &mut Groups,
) {
    for statement in body {
        match &statement.kind {
            StmtKind::Next(next) => {
                push_group(
                    groups,
                    Some(name.into()),
                    next.updates
                        .iter()
                        .map(|update| write_entry(update, next.conditional, Some(name)))
                        .collect(),
                );
                for fragment in &next.fragments {
                    if let Some(nested) = call_name(fragment) {
                        collect_update_delta(nested, updates, visiting, groups);
                    }
                }
            }
            StmtKind::Inline(body) | StmtKind::Choose { body, .. } => {
                collect_update_body(name, body, updates, visiting, groups)
            }
            _ => {}
        }
    }
}

pub(super) fn push_group(
    groups: &mut Groups,
    via: Option<String>,
    writes: Vec<(String, String, Write)>,
) {
    if writes.is_empty() {
        return;
    }
    let index = *groups.indices.entry(via.clone()).or_insert_with(|| {
        let index = groups.values.len();
        groups.values.push(DeltaGroup {
            via,
            writes: Vec::new(),
            assignments: Vec::new(),
            items: Vec::new(),
        });
        groups.seen.push(BTreeSet::new());
        index
    });
    let group = &mut groups.values[index];
    for (write, assignment, item) in writes {
        if groups.seen[index].insert(write.clone()) {
            group.writes.push(write);
            group.assignments.push(assignment);
            group.items.push(item);
        }
    }
}

#[derive(Default)]
pub(super) struct Groups {
    values: Vec<DeltaGroup>,
    indices: BTreeMap<Option<String>, usize>,
    seen: Vec<BTreeSet<String>>,
}

pub(super) fn write_entry(
    update: &Update,
    conditional: bool,
    via: Option<&str>,
) -> (String, String, Write) {
    let (write, assignment) = write_pair(update, conditional);
    (write, assignment, write_item(update, conditional, via))
}

pub(crate) fn write_item(update: &Update, conditional: bool, via: Option<&str>) -> Write {
    let target = primed(&update.target);
    let via = via.map(str::to_string);
    if let Some(added) = union_added(&update.target, &update.value) {
        return Write {
            target,
            operator: "adds".into(),
            value: added,
            via,
            condition: None,
        };
    }
    if conditional
        && let ExprKind::Case(condition, arms) = &update.value.unparenthesized().kind
        && arms.len() == 2
        && is_name(&arms[0].0, "True")
        && is_name(&arms[1].0, "_")
    {
        let current = expression_text(&update.target);
        let (yes, no) = (&arms[0].1.value, &arms[1].1.value);
        if expression_text(no) == current {
            return Write {
                target,
                operator: "=".into(),
                value: Source::of(yes),
                via,
                condition: Some(Source::of(condition)),
            };
        }
        if expression_text(yes) == current {
            return Write {
                target,
                operator: "=".into(),
                value: Source::of(no),
                via,
                condition: Some(Source {
                    source: format!("!({})", expression_text(condition)),
                    span: condition.span.clone(),
                }),
            };
        }
    }
    Write {
        target,
        operator: "=".into(),
        value: Source::of(&update.value),
        via,
        condition: None,
    }
}

pub(crate) fn union_added(target: &Expr, value: &Expr) -> Option<Source> {
    let ExprKind::Binary(operator, left, right) = &value.unparenthesized().kind else {
        return None;
    };
    if operator != "union" || expression_text(left) != expression_text(target) {
        return None;
    }
    let text = expression_text(right);
    text.strip_prefix('{')
        .and_then(|inner| inner.strip_suffix('}'))
        .filter(|_| matches!(right.unparenthesized().kind, ExprKind::Call(..)))
        .map(|inner| match &right.unparenthesized().kind {
            ExprKind::Call(_, arguments) if arguments.len() == 1 => Source::of(&arguments[0]),
            _ => Source {
                source: inner.to_string(),
                span: right.span.clone(),
            },
        })
}

pub(crate) fn write_pair(update: &Update, conditional: bool) -> (String, String) {
    let write = write_text(update, conditional);
    let assignment = if write.contains(" = ") {
        write.clone()
    } else {
        format!("{write} = {}", expression_text(&update.value))
    };
    (write, assignment)
}

pub(super) fn write_text(update: &Update, conditional: bool) -> String {
    let target = expression_text(&update.target);
    let written = primed(&update.target);
    if conditional
        && let ExprKind::Case(condition, arms) = &update.value.unparenthesized().kind
        && arms.len() == 2
        && is_name(&arms[0].0, "True")
        && is_name(&arms[1].0, "_")
    {
        let yes = expression_text(&arms[0].1.value);
        let no = expression_text(&arms[1].1.value);
        let condition = expression_text(condition);
        if no == target {
            return format!("{written} = {yes} if {condition}");
        }
        if yes == target {
            return format!("{written} = {no} if !({condition})");
        }
        return format!("{written} = {yes} if {condition}, else {no}");
    }
    written
}

pub(crate) fn primed(target: &Expr) -> String {
    match &target.unparenthesized().kind {
        ExprKind::Index(root, key) => format!("{}[{}]", primed(root), expression_text(key)),
        ExprKind::Member(root, field) => format!("{}.{field}", primed(root)),
        _ => format!("{}'", expression_text(target)),
    }
}

pub(super) fn write_root(write: &str) -> &str {
    write.split(['[', '\'', ' ', '=']).next().unwrap_or(write)
}

pub(super) fn call_name(expression: &Expr) -> Option<&str> {
    match &expression.unparenthesized().kind {
        ExprKind::Call(callee, _) => match &callee.unparenthesized().kind {
            ExprKind::Name(name) => Some(name),
            _ => None,
        },
        _ => None,
    }
}
