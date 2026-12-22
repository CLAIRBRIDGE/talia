use crate::clock::Instant;
use serde_json::{Map, Value, json};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, Mutex};
use std::time::Duration;

const KEPT_COMMANDS: usize = 32;

#[derive(Default)]
pub(crate) struct Views {
    state: Mutex<State>,
    changed: Condvar,
    agent: AtomicBool,
}

#[derive(Default)]
struct State {
    pages: Vec<Page>,
    next_id: u64,
    clock: u64,
    last_target: Option<u64>,
}

struct Page {
    id: u64,
    used: u64,
    report: Option<String>,
    version: u64,
    commands: Vec<String>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum NoAnswer {
    NoPage,
    NotOpen(u64),
    Closed(u64),
    Late(u64),
}

pub(crate) struct Sent {
    pub(crate) page: u64,
    version: u64,
    pub(crate) note: Option<String>,
}

pub(crate) struct OpenPage<'a> {
    views: &'a Views,
    pub(crate) id: u64,
}

impl Drop for OpenPage<'_> {
    fn drop(&mut self) {
        self.views.lock().pages.retain(|page| page.id != self.id);
        self.views.changed.notify_all();
    }
}

impl Views {
    fn lock(&self) -> std::sync::MutexGuard<'_, State> {
        self.state
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    pub(crate) fn serve_agent(&self) {
        self.agent.store(true, Ordering::Release);
    }

    pub(crate) fn open_page(&self) -> OpenPage<'_> {
        let mut state = self.lock();
        state.next_id += 1;
        state.clock += 1;
        let page = Page {
            id: state.next_id,
            used: state.clock,
            report: None,
            version: 0,
            commands: Vec::new(),
        };
        let id = page.id;
        state.pages.push(page);
        OpenPage { views: self, id }
    }

    pub(crate) fn agent_works_on(&self, id: u64) -> bool {
        self.agent.load(Ordering::Acquire)
            && target(&self.lock().pages).is_some_and(|page| page.id == id)
    }

    pub(crate) fn report(&self, body: &str) -> Result<(), String> {
        let value: Value =
            serde_json::from_str(body).map_err(|error| format!("invalid views JSON: {error}"))?;
        let Value::Object(mut fields) = value else {
            return Err("views must be a JSON object".into());
        };
        let id = fields
            .remove("page")
            .and_then(|id| id.as_u64())
            .ok_or("views need `page`, the id from the page event")?;
        let used = fields.remove("used") == Some(Value::Bool(true));
        let mut state = self.lock();
        state.clock += 1;
        let clock = state.clock;
        let page = state
            .pages
            .iter_mut()
            .find(|page| page.id == id)
            .ok_or_else(|| format!("page {id} is not open"))?;
        if used {
            page.used = clock;
        }
        if !fields.is_empty() {
            page.report = Some(Value::Object(fields).to_string());
            page.version += 1;
        }
        drop(state);
        self.changed.notify_all();
        Ok(())
    }

    pub(crate) fn current(&self) -> Option<String> {
        let state = self.lock();
        let page = target(&state.pages)?;
        Some(with_page(page, &state.pages, None))
    }

    pub(crate) fn send(&self, command: String, chosen: Option<u64>) -> Result<Sent, NoAnswer> {
        let mut state = self.lock();
        let id = match chosen {
            Some(id) if state.pages.iter().any(|page| page.id == id) => id,
            Some(id) => return Err(NoAnswer::NotOpen(id)),
            None => target(&state.pages).ok_or(NoAnswer::NoPage)?.id,
        };
        let note = match state.last_target {
            Some(last) if last != id && chosen.is_none() => {
                Some(if state.pages.iter().any(|page| page.id == last) {
                    format!("Now on page {id}, the page the person used last, not page {last}.")
                } else {
                    format!("Page {last} closed. Now on page {id}, the page the person used last.")
                })
            }
            _ => None,
        };
        state.last_target = Some(id);
        let page = state
            .pages
            .iter_mut()
            .find(|page| page.id == id)
            .ok_or(NoAnswer::NotOpen(id))?;
        page.commands.push(command);
        let extra = page.commands.len().saturating_sub(KEPT_COMMANDS);
        page.commands.drain(..extra);
        Ok(Sent {
            page: id,
            version: page.version,
            note,
        })
    }

    pub(crate) fn wait(&self, sent: &Sent, timeout: Duration) -> Result<String, NoAnswer> {
        let deadline = Instant::now() + timeout;
        let mut state = self.lock();
        loop {
            let Some(page) = state.pages.iter().find(|page| page.id == sent.page) else {
                return Err(NoAnswer::Closed(sent.page));
            };
            if page.version > sent.version {
                return Ok(with_page(page, &state.pages, sent.note.as_deref()));
            }
            let Some(left) = deadline.checked_duration_since(Instant::now()) else {
                return Err(NoAnswer::Late(sent.page));
            };
            state = self
                .changed
                .wait_timeout(state, left)
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .0;
        }
    }

    pub(crate) fn take_commands(&self, id: u64) -> Vec<String> {
        let mut state = self.lock();
        state
            .pages
            .iter_mut()
            .find(|page| page.id == id)
            .map(|page| std::mem::take(&mut page.commands))
            .unwrap_or_default()
    }
}

fn target(pages: &[Page]) -> Option<&Page> {
    pages.iter().max_by_key(|page| page.used)
}

fn with_page(page: &Page, pages: &[Page], note: Option<&str>) -> String {
    let mut fields = page
        .report
        .as_deref()
        .and_then(|report| serde_json::from_str::<Map<String, Value>>(report).ok())
        .unwrap_or_default();
    let mut out = Map::new();
    out.insert("page".into(), json!(page.id));
    if let Some(note) = note {
        out.insert("note".into(), json!(note));
    }
    if pages.len() > 1 {
        let mut open: Vec<&Page> = pages.iter().collect();
        open.sort_by_key(|page| std::cmp::Reverse(page.used));
        let listed: Vec<Value> = open
            .iter()
            .map(|page| {
                let path = page
                    .report
                    .as_deref()
                    .and_then(|report| serde_json::from_str::<Value>(report).ok())
                    .and_then(|report| report.get("path").cloned())
                    .unwrap_or(Value::Null);
                json!({ "page": page.id, "path": path })
            })
            .collect();
        out.insert("pages".into(), Value::Array(listed));
    }
    out.append(&mut fields);
    Value::Object(out).to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    const WAIT: Duration = Duration::from_millis(10);

    #[test]
    fn a_command_goes_only_to_the_page_used_last() {
        let views = Views::default();
        assert_eq!(views.send("{}".into(), None).err(), Some(NoAnswer::NoPage));
        let first = views.open_page();
        let second = views.open_page();
        let sent = views.send("a".into(), None).unwrap();
        assert_eq!(sent.page, second.id);
        assert_eq!(views.take_commands(first.id), Vec::<String>::new());
        assert_eq!(views.take_commands(second.id), vec!["a".to_string()]);
        views
            .report(&format!(r#"{{"page":{},"used":true}}"#, first.id))
            .unwrap();
        let moved = views.send("b".into(), None).unwrap();
        assert_eq!(moved.page, first.id);
        assert!(moved.note.unwrap().contains("not page"));
        assert_eq!(
            views.send("c".into(), Some(second.id)).unwrap().page,
            second.id
        );
        assert_eq!(
            views.send("d".into(), Some(99)).err(),
            Some(NoAnswer::NotOpen(99))
        );
        assert_eq!(views.send("x".into(), None).unwrap().page, first.id);
        drop(first);
        let after = views.send("e".into(), None).unwrap();
        assert_eq!(after.page, second.id);
        assert!(after.note.unwrap().contains("closed"));
        drop(second);
        assert_eq!(views.send("f".into(), None).err(), Some(NoAnswer::NoPage));
    }

    #[test]
    fn only_the_page_of_a_command_answers_it() {
        let views = Views::default();
        let first = views.open_page();
        let second = views.open_page();
        assert!(views.report("[]").is_err());
        assert!(views.report(r#"{"shown":[]}"#).is_err());
        assert!(views.report(r#"{"page":9,"shown":[]}"#).is_err());
        let sent = views.send("a".into(), None).unwrap();
        views
            .report(&format!(r#"{{"page":{},"shown":[1]}}"#, first.id))
            .unwrap();
        views
            .report(&format!(r#"{{"page":{},"used":true}}"#, second.id))
            .unwrap();
        assert_eq!(views.wait(&sent, WAIT), Err(NoAnswer::Late(second.id)));
        views
            .report(&format!(r#"{{"page":{},"shown":[2]}}"#, second.id))
            .unwrap();
        let answer: Value = serde_json::from_str(&views.wait(&sent, WAIT).unwrap()).unwrap();
        assert_eq!(answer["page"], second.id);
        assert_eq!(answer["shown"], json!([2]));
        assert_eq!(answer["pages"].as_array().unwrap().len(), 2);
        let current: Value = serde_json::from_str(&views.current().unwrap()).unwrap();
        assert_eq!(current["page"], second.id);
        let late = views.send("b".into(), None).unwrap();
        drop(second);
        assert_eq!(views.wait(&late, WAIT), Err(NoAnswer::Closed(late.page)));
    }

    #[test]
    fn the_sign_shows_on_the_target_only_with_an_agent() {
        let views = Views::default();
        let first = views.open_page();
        let second = views.open_page();
        assert!(!views.agent_works_on(second.id));
        views.serve_agent();
        assert!(views.agent_works_on(second.id));
        assert!(!views.agent_works_on(first.id));
    }
}
