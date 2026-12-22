use super::tools::text;
use super::*;
use crate::serve::NoAnswer;
use std::time::Duration;

const PAGE_WAIT: Duration = Duration::from_secs(3);

pub(super) fn list() -> Value {
    let none = json!({ "type": "object", "properties": {}, "additionalProperties": false });
    let mut tools = json!([
        {
            "name": "views",
            "title": "Views",
            "description": "What the person's page shows, and what can be added to it. `shown` \
                lists the views on the canvas, each with its id; id 0 is the main grid, which \
                stays. `available` lists each kind of view with `reason` set when it cannot be \
                added now. For a grid it gives the axes and the pairs that hide least: `hidden` \
                counts the states that share a cell and the steps that stay inside one. \
                `layout` gives the place and size of each drawing on the canvas. This is the \
                page the person used last, `page` gives its id, and the view commands go to it. \
                When the person has more than one page open, `pages` lists them, the one used \
                last first. The page reports this, so the person must have it open.",
            "inputSchema": none,
            "annotations": { "readOnlyHint": true },
        },
        {
            "name": "show_view",
            "title": "Show a view",
            "description": "Adds a view to the person's page: a state grid with axes x and y; the \
                sequence chart of the trace or walk on show, one lane for each key of a machine; \
                the timeline of every variable along that trace or walk; or the matrix of which \
                variables each action and check reads and writes. Pick the view that shows the \
                person what you are explaining, and say why. Gives the views after the page \
                applies it, or the page's reason when it cannot.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "kind": { "type": "string", "enum": ["grid", "sequence", "timeline", "matrix"] },
                    "x": { "type": "string", "description": "A grid's column axis, from views." },
                    "y": { "type": "string", "description": "A grid's row axis, from views." },
                },
                "required": ["kind"],
                "additionalProperties": false,
            },
        },
        {
            "name": "arrange_views",
            "title": "Arrange the views",
            "description": "Lays out the drawings of the person's page in rows: each row left to \
                right, the rows top to bottom, with the tops of a row in line. Name each drawing \
                once, as in the layout of views: machines, states (the main grid and every added \
                grid), sequence, timeline and matrix. A drawing on the page that the rows leave \
                out goes in one more row at the end. The page keeps this layout until \
                tidy_views. Gives the views after the page applies it.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "rows": {
                        "type": "array",
                        "minItems": 1,
                        "items": {
                            "type": "array",
                            "minItems": 1,
                            "items": { "type": "string", "enum": DRAWINGS },
                        },
                    },
                },
                "required": ["rows"],
                "additionalProperties": false,
            },
        },
        {
            "name": "focus_view",
            "title": "Focus a view",
            "description": "Zooms the person's page to one drawing, to show them where to look. \
                The drawing is named as in the layout of views. Gives the views after the page \
                applies it.",
            "inputSchema": {
                "type": "object",
                "properties": { "drawing": { "type": "string", "enum": DRAWINGS } },
                "required": ["drawing"],
                "additionalProperties": false,
            },
        },
        {
            "name": "tidy_views",
            "title": "Tidy the views",
            "description": "Lets the person's page arrange every drawing by itself again, in rows in \
                the order they were added. Gives the views after the page applies it.",
            "inputSchema": none,
        },
        {
            "name": "hide_view",
            "title": "Hide a view",
            "description": "Removes a view from the person's page by its id from views, as its \
                remove button does. The main grid, id 0, stays. Gives the views after the page \
                applies it.",
            "inputSchema": {
                "type": "object",
                "properties": { "id": { "type": "integer", "minimum": 1 } },
                "required": ["id"],
                "additionalProperties": false,
            },
        },
    ]);
    for tool in tools.as_array_mut().into_iter().flatten().skip(1) {
        tool["inputSchema"]["properties"]["page"] = json!({
            "type": "integer",
            "minimum": 1,
            "description": "The id of an open page from views. Leave it out to use the page the \
                person used last.",
        });
    }
    tools
}

pub(super) fn call(
    session: &Session,
    name: &str,
    arguments: &serde_json::Map<String, Value>,
) -> Option<Value> {
    let unknown = |allowed: &[&str]| {
        arguments
            .keys()
            .find(|field| !allowed.contains(&field.as_str()))
            .map(|field| text(format!("{name} has no argument {field:?}"), true))
    };
    Some(match name {
        "views" => unknown(&[]).unwrap_or_else(|| match session.app.views.current() {
            Some(report) => match serde_json::from_str::<Value>(&report) {
                Ok(mut value) => {
                    if let Some(object) = value.as_object_mut() {
                        object.remove("refused");
                    }
                    text(value.to_string(), false)
                }
                Err(_) => text(report, false),
            },
            None => text(no_page(session), true),
        }),
        "show_view" => {
            unknown(&["kind", "x", "y", "page"]).unwrap_or_else(|| match show(arguments) {
                Ok(command) => send(session, arguments, command),
                Err(message) => text(message, true),
            })
        }
        "arrange_views" => unknown(&["rows", "page"]).unwrap_or_else(|| match rows(arguments) {
            Ok(command) => send(session, arguments, command),
            Err(message) => text(message, true),
        }),
        "focus_view" => unknown(&["drawing", "page"]).unwrap_or_else(|| {
            match arguments.get("drawing").and_then(Value::as_str) {
                Some(drawing) if DRAWINGS.contains(&drawing) => send(
                    session,
                    arguments,
                    json!({ "action": "focus", "drawing": drawing }),
                ),
                _ => text(
                    format!("drawing must be one of {}", DRAWINGS.join(", ")),
                    true,
                ),
            }
        }),
        "tidy_views" => unknown(&["page"])
            .unwrap_or_else(|| send(session, arguments, json!({ "action": "tidy" }))),
        "hide_view" => unknown(&["id", "page"]).unwrap_or_else(|| {
            match arguments.get("id").and_then(Value::as_u64) {
                Some(id @ 1..) => send(session, arguments, json!({ "action": "hide", "id": id })),
                _ => text(
                    "id must be the id of a view from views, 1 or more".into(),
                    true,
                ),
            }
        }),
        _ => return None,
    })
}

const DRAWINGS: [&str; 5] = ["machines", "states", "sequence", "timeline", "matrix"];

fn rows(arguments: &serde_json::Map<String, Value>) -> Result<Value, String> {
    let shape = || "rows must be a list of rows, each a list of drawing names".to_string();
    let rows = arguments
        .get("rows")
        .and_then(Value::as_array)
        .ok_or_else(shape)?;
    if rows.is_empty() {
        return Err(shape());
    }
    let mut named: Vec<&str> = Vec::new();
    for row in rows {
        let row = row
            .as_array()
            .filter(|row| !row.is_empty())
            .ok_or_else(shape)?;
        for drawing in row {
            let drawing = drawing
                .as_str()
                .filter(|name| DRAWINGS.contains(name))
                .ok_or_else(|| format!("each drawing must be one of {}", DRAWINGS.join(", ")))?;
            if named.contains(&drawing) {
                return Err(format!("{drawing} is named twice"));
            }
            named.push(drawing);
        }
    }
    Ok(json!({ "action": "arrange", "rows": rows }))
}

fn show(arguments: &serde_json::Map<String, Value>) -> Result<Value, String> {
    let axis = |name: &str| arguments.get(name).and_then(Value::as_str);
    match arguments.get("kind").and_then(Value::as_str) {
        Some(kind @ ("sequence" | "timeline" | "matrix")) => {
            if axis("x").is_none() && axis("y").is_none() {
                Ok(json!({ "action": "show", "view": { "kind": kind } }))
            } else {
                Err(format!("a {kind} view takes no axes"))
            }
        }
        Some("grid") => match (axis("x"), axis("y")) {
            (Some(x), Some(y)) if x != y => {
                Ok(json!({ "action": "show", "view": { "kind": "grid", "x": x, "y": y } }))
            }
            (Some(_), Some(_)) => Err("x and y must be two different axes".into()),
            _ => Err("a grid needs x and y, two axes from views".into()),
        },
        _ => Err("kind must be grid, sequence, timeline or matrix".into()),
    }
}

pub(super) fn send(
    session: &Session,
    arguments: &serde_json::Map<String, Value>,
    command: Value,
) -> Value {
    let chosen = match arguments.get("page") {
        None => None,
        Some(page) => match page.as_u64().filter(|id| *id >= 1) {
            Some(id) => Some(id),
            None => {
                return text(
                    "page must be the id of an open page from views".into(),
                    true,
                );
            }
        },
    };
    let views = &session.app.views;
    let answer = views
        .send(command.to_string(), chosen)
        .and_then(|sent| views.wait(&sent, PAGE_WAIT));
    match answer {
        Ok(report) => {
            let refused = serde_json::from_str::<Value>(&report)
                .ok()
                .is_some_and(|value| value.get("refused").is_some());
            text(report, refused)
        }
        Err(NoAnswer::NoPage) => text(no_page(session), true),
        Err(NoAnswer::NotOpen(id)) => text(
            format!("Page {id} is not open. See views for the open pages."),
            true,
        ),
        Err(NoAnswer::Closed(id)) => text(
            format!("Page {id} closed before it applied the command."),
            true,
        ),
        Err(NoAnswer::Late(id)) => text(
            format!(
                "Sent to page {id}, but it did not report its views within {} seconds.",
                PAGE_WAIT.as_secs()
            ),
            true,
        ),
    }
}

fn no_page(session: &Session) -> String {
    format!(
        "No page is open. Give the person the address {} and try again once they open it.",
        session.page
    )
}
