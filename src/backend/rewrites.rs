use super::tla;
use crate::ast::Span;

mod explain;
mod text;
pub(crate) use explain::{Snapshot, same_tree};
pub use text::short_text;

pub const LOG_SCHEMA: &str = "talia-emitter-log-v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Before {
    Input(usize),
    Output(usize),
}

#[derive(Clone, Debug)]
pub struct Entry {
    pub pass: &'static str,
    pub run: usize,
    pub rule: &'static str,
    pub ledger: Option<tla::FactClass>,
    pub origin: Span,
    pub source: Option<usize>,
    pub before: Option<Before>,
    pub after: Option<usize>,
    pub parts: Vec<(usize, usize)>,
    pub before_text: Option<String>,
    pub after_text: Option<String>,
}

#[derive(Clone, Debug)]
pub struct PassCheck {
    pub pass: &'static str,
    pub run: usize,
    pub entries: usize,
    pub definitions: usize,
    pub unexplained: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Log {
    pub entries: Vec<Entry>,
    pub checks: Vec<PassCheck>,
    pass: Option<&'static str>,
    runs: Vec<(&'static str, usize)>,
    snapshot: Option<Snapshot>,
    first: usize,
}

pub fn table_name(rule: &str) -> Option<&'static str> {
    Some(match rule {
        "inline-state-args" => "R1",
        "constant-hoist" => "R2",
        "membership" => "R3",
        "type-membership" => "R3c",
        "lex-leq" => "R4",
        "let-share" => "R5",
        "force-once" => "R6",
        "boolean-case" => "R7",
        "known-tag" => "R8",
        "let-name" | "let-dead" | "let-one-use" | "let-alias" => "R9",
        "dominated-check" => "R10",
        "proved-override" => "R11",
        "range-value" | "range-write" | "range-force" => "R12",
        "range-entries" => "R13",
        "above-binder" => "R14",
        "slice-bound" => "R15",
        "pass-through" => "pass-through definition",
        "type-ok-range" => "TaliaTypeOK range conjuncts",
        _ => return None,
    })
}

pub(crate) fn note_name_order(module: &mut tla::Module) {
    if module.rewrites.is_none() {
        return;
    }
    let Some(definition) = module
        .definitions
        .iter()
        .find(|definition| module.symbols[definition.name.0].generated_name == "TaliaNameOrder")
    else {
        return;
    };
    let after = definition.value;
    let entry = Entry {
        pass: "name-order",
        run: 1,
        rule: "name-order",
        ledger: None,
        origin: module.expressions[after.0].origin.clone(),
        source: None,
        before: None,
        after: Some(after.0),
        parts: vec![],
        before_text: None,
        after_text: Some(short_text(module, after)),
    };
    if let Some(log) = module.rewrites.as_mut() {
        log.entries.push(entry);
    }
}

impl Log {
    pub fn pass(&self) -> &'static str {
        self.pass.unwrap_or("lower")
    }

    fn run(&self) -> usize {
        let pass = self.pass();
        self.runs
            .iter()
            .find(|(name, _)| *name == pass)
            .map_or(1, |(_, run)| *run)
    }

    pub(crate) fn begin(&mut self, pass: &'static str, snapshot: Snapshot) {
        match self.runs.iter_mut().find(|(name, _)| *name == pass) {
            Some((_, run)) => *run += 1,
            None => self.runs.push((pass, 1)),
        }
        self.pass = Some(pass);
        self.snapshot = Some(snapshot);
        self.first = self.entries.len();
    }

    pub(crate) fn end(&mut self, module: &tla::Module, root: Option<(usize, usize)>) {
        let Some(snapshot) = self.snapshot.take() else {
            return;
        };
        let entries = &self.entries[self.first..];
        let (definitions, unexplained) = explain::check(&snapshot, module, entries, root);
        let check = PassCheck {
            pass: self.pass(),
            run: self.run(),
            entries: entries.len(),
            definitions,
            unexplained,
        };
        self.checks.push(check);
        self.pass = None;
    }

    pub(crate) fn input_kind(&self, id: usize) -> Option<&tla::Kind> {
        self.snapshot.as_ref()?.kind(id)
    }

    pub(crate) fn before_text(&self, module: &tla::Module, before: Before) -> String {
        match (before, &self.snapshot) {
            (Before::Input(id), Some(snapshot)) => snapshot.text(id),
            (Before::Input(id) | Before::Output(id), _) => short_text(module, tla::Id(id)),
        }
    }

    pub(crate) fn note(&mut self, mut entry: Entry) {
        entry.pass = self.pass();
        entry.run = self.run();
        if let Some(last) = self.entries.last_mut()
            && last.rule == entry.rule
            && last.ledger.is_some()
            && last.after.is_none()
            && last.before.is_none()
            && last.pass == entry.pass
        {
            last.before = entry.before;
            last.after = entry.after;
            last.parts = entry.parts;
            last.before_text = entry.before_text;
            last.after_text = entry.after_text;
            last.source = last.source.or(entry.source);
            return;
        }
        self.entries.push(entry);
    }

    pub(crate) fn ledger(&mut self, rule: &'static str, class: tla::FactClass, origin: &Span) {
        let entry = Entry {
            pass: self.pass(),
            run: self.run(),
            rule,
            ledger: Some(class),
            origin: origin.clone(),
            source: None,
            before: None,
            after: None,
            parts: vec![],
            before_text: None,
            after_text: None,
        };
        self.entries.push(entry);
    }

    pub fn json_lines(&self, module: &tla::Module) -> String {
        let mut out = serde_json::json!({
            "schema": LOG_SCHEMA,
            "module": module.name,
            "apalache": module.apalache,
            "ledger_mode": match module.ledger.mode {
                super::EmitterFacts::Off => "off",
                super::EmitterFacts::Facts => "facts",
                super::EmitterFacts::NoProofs => "no-proofs",
            },
            "entries": self.entries.len(),
            "checks": self.checks.len(),
        })
        .to_string();
        out.push('\n');
        for entry in &self.entries {
            let before = entry.before.map(|before| {
                let (side, id) = match before {
                    Before::Input(id) => ("input", id),
                    Before::Output(id) => ("output", id),
                };
                serde_json::json!({ "side": side, "id": id, "text": entry.before_text })
            });
            let after = entry
                .after
                .map(|id| serde_json::json!({ "id": id, "text": entry.after_text }));
            let line = serde_json::json!({
                "pass": entry.pass,
                "run": entry.run,
                "rule": entry.rule,
                "table": table_name(entry.rule),
                "ledger": entry.ledger.map(tla::FactClass::name),
                "file": entry.origin.file,
                "line": entry.origin.line,
                "column": entry.origin.column,
                "source": entry.source,
                "before": before,
                "after": after,
                "parts": entry.parts,
            });
            out.push_str(&line.to_string());
            out.push('\n');
        }
        for check in &self.checks {
            let line = serde_json::json!({
                "check": check.pass,
                "run": check.run,
                "entries": check.entries,
                "definitions": check.definitions,
                "unexplained": check.unexplained,
            });
            out.push_str(&line.to_string());
            out.push('\n');
        }
        out
    }
}
