use super::grid::GridData;
use super::http::error_json;
use super::*;
use serde_json::value::RawValue;

const CELL_STATES: usize = 50;

pub(super) struct KeptGrid {
    data: GridData,
    candidates: Vec<String>,
    ranked: Box<RawValue>,
    auto: Option<Axes>,
    states: usize,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Axes {
    x: String,
    y: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct GridRequest {
    #[serde(default)]
    scenario: Vec<String>,
    #[serde(default)]
    property: Vec<String>,
    file: Option<bool>,
    run: Option<u64>,
    axes: Option<Axes>,
    cell: Option<CellRequest>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CellRequest {
    x: Option<String>,
    y: Option<String>,
}

#[derive(Serialize)]
struct GridAnswer<'a> {
    protocol: &'static str,
    candidates: &'a [String],
    ranked: &'a RawValue,
    auto: Option<&'a Axes>,
    states: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    grid: Option<Box<RawValue>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    cell_states: Option<Box<RawValue>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    cell_total: Option<usize>,
}

impl KeptGrid {
    pub(super) fn new(graph: &str) -> Result<Self, String> {
        Ok(Self::of(GridData::from_json(graph)?))
    }

    pub(super) fn from_folder(dir: &Path) -> Result<Self, String> {
        Ok(Self::of(GridData::from_folder(dir)?))
    }

    fn of(data: GridData) -> Self {
        let auto = data.auto_axes().map(|auto| Axes {
            x: auto.x,
            y: auto.y,
        });
        Self {
            candidates: data.candidates(),
            ranked: raw(&data.rank_axes()),
            auto,
            states: data.states(),
            data,
        }
    }

    fn answer(
        &self,
        axes: Option<&Axes>,
        cell: Option<&CellRequest>,
        orders: &std::collections::HashMap<String, Vec<String>>,
    ) -> (u16, String) {
        if let Some(axes) = axes
            && let Some(axis) = [&axes.x, &axes.y]
                .into_iter()
                .find(|&axis| !self.candidates.contains(axis))
        {
            let message = format!(
                "{axis:?} is not an axis; the axes are {}",
                self.candidates.join(", ")
            );
            return (400, error_json(&message));
        }
        let mut answer = GridAnswer {
            protocol: PROTOCOL,
            candidates: &self.candidates,
            ranked: &self.ranked,
            auto: self.auto.as_ref(),
            states: self.states,
            grid: None,
            cell_states: None,
            cell_total: None,
        };
        match (axes, cell) {
            (Some(axes), Some(cell)) => {
                let (states, total) = self.data.cell_states(
                    (axes.x.as_str(), cell.x.as_deref()),
                    (axes.y.as_str(), cell.y.as_deref()),
                    CELL_STATES,
                );
                answer.cell_states = Some(raw(&states));
                answer.cell_total = Some(total);
            }
            (Some(axes), None) => {
                answer.grid = Some(raw(&self
                    .data
                    .build_grid_with_orders(&axes.x, &axes.y, orders)
                    .slim()));
            }
            _ => {}
        }
        (200, json(&answer))
    }
}

pub(super) fn grid_json(cache: &RevisionCache, kept: &KeptResults, body: &str) -> (u16, String) {
    let text = if body.trim().is_empty() { "{}" } else { body };
    let request = match serde_json::from_str::<GridRequest>(text) {
        Ok(request) => request,
        Err(error) => return (400, error_json(&format!("invalid grid request: {error}"))),
    };
    if request.cell.is_some() && request.axes.is_none() {
        return (400, error_json("a cell request needs axes"));
    }
    let selection = plan::SelectionRequest {
        scenario: request.scenario,
        property: request.property,
    };
    let snapshot = cache.snapshot();
    if let Some(run) = request.run
        && !kept.holds_run(snapshot.revision, run)
    {
        let message = format!(
            "the server no longer holds run {run}: the source changed or a newer check replaced \
             it; run the check again"
        );
        return (409, error_json(&message));
    }
    let orders = snapshot.checked().ok().map(enum_orders).unwrap_or_default();
    match kept.grid(
        snapshot.revision,
        &selection,
        (request.file, request.run),
        &snapshot.files(),
    ) {
        Some(Ok(grid)) => grid.answer(request.axes.as_ref(), request.cell.as_ref(), &orders),
        Some(Err(error)) => (
            422,
            error_json(&format!("the graph cannot be read: {error}")),
        ),
        None => (
            404,
            error_json("the server holds no graph for this request"),
        ),
    }
}

pub(super) fn enum_orders(
    checked: &check::Checked,
) -> std::collections::HashMap<String, Vec<String>> {
    let mut orders = std::collections::HashMap::new();
    for declaration in &checked.declarations {
        if !matches!(declaration.kind, crate::ast::DeclKind::State { .. }) {
            continue;
        }
        let Some(&ty) = checked.globals.get(&declaration.name) else {
            continue;
        };
        let mut current = ty;
        let enum_name = loop {
            match &checked.types.nodes[checked.types.root(current)] {
                check::Type::Map(_, value) => current = *value,
                check::Type::Enum(name) => break Some(name.as_str()),
                _ => break None,
            }
        };
        let Some(variants) = enum_name.and_then(|name| checked.enums.get(name)) else {
            continue;
        };
        let display: Vec<String> = variants
            .iter()
            .map(|variant| checked.names.display(variant).to_owned())
            .collect();
        orders.insert(
            checked.names.display(&declaration.name).to_owned(),
            display.clone(),
        );
        orders.entry(declaration.name.clone()).or_insert(display);
    }
    orders
}

#[cfg(test)]
#[path = "grid_route_tests.rs"]
mod tests;
