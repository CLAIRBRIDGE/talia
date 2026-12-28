use super::axes::{CellKeys, base};
use super::value::js_number;
use super::*;
use serde::{Serialize, Serializer, ser::SerializeStruct};
use std::cmp::Ordering;
use std::collections::HashSet;

#[derive(Serialize)]
pub(crate) struct Cell {
    pub key: String,
    pub col: i64,
    pub row: i64,
    pub count: usize,
    #[serde(serialize_with = "ids_as_text")]
    pub ids: Vec<u32>,
    pub initial: bool,
}

pub(crate) struct Link {
    pub key: String,
    pub from: usize,
    pub to: usize,
    pub count: usize,
    pub actions: Vec<String>,
    pub back: bool,
    pub blocked: bool,
    pub span: i64,
}

pub(crate) struct Grid {
    pub x: String,
    pub y: String,
    pub cols: Vec<String>,
    pub rows: Vec<String>,
    pub cells: Vec<Cell>,
    pub links: Vec<Link>,
    pub shared: usize,
    pub steps: usize,
    pub inside: usize,
}

fn ids_as_text<S: Serializer>(ids: &[u32], serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_seq(ids.iter().map(u32::to_string))
}

impl Serialize for Grid {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        #[derive(Serialize)]
        struct Sent<'a> {
            key: &'a str,
            from: &'a Cell,
            to: &'a Cell,
            count: usize,
            actions: &'a [String],
            back: bool,
            blocked: bool,
            span: i64,
        }
        let links: Vec<Sent> = self
            .links
            .iter()
            .map(|link| Sent {
                key: &link.key,
                from: &self.cells[link.from],
                to: &self.cells[link.to],
                count: link.count,
                actions: &link.actions,
                back: link.back,
                blocked: link.blocked,
                span: link.span,
            })
            .collect();
        let mut out = serializer.serialize_struct("Grid", 9)?;
        out.serialize_field("x", &self.x)?;
        out.serialize_field("y", &self.y)?;
        out.serialize_field("cols", &self.cols)?;
        out.serialize_field("rows", &self.rows)?;
        out.serialize_field("cells", &self.cells)?;
        out.serialize_field("links", &links)?;
        out.serialize_field("shared", &self.shared)?;
        out.serialize_field("steps", &self.steps)?;
        out.serialize_field("inside", &self.inside)?;
        out.end()
    }
}

fn next_permutation(items: &mut [usize]) -> bool {
    let Some(i) = (1..items.len()).rev().find(|&i| items[i - 1] < items[i]) else {
        return false;
    };
    let j = (i..items.len())
        .rev()
        .find(|&j| items[j] > items[i - 1])
        .unwrap_or(i);
    items.swap(i - 1, j);
    items[i..].reverse();
    true
}

const SEARCHED_VALUES: usize = 8;

impl GridData {
    fn axis_order(&self, names: &[Option<usize>], declared: Option<&[String]>) -> Vec<String> {
        let mut values: Vec<&str> = Vec::new();
        let mut index: HashMap<&str, usize> = HashMap::new();
        let mut value_of: Vec<Vec<usize>> = names
            .iter()
            .map(|name| vec![usize::MAX; name.map_or(0, |name| self.texts[name].len())])
            .collect();
        for state in 0..self.state_count() {
            for (at, &name) in names.iter().enumerate() {
                let id = self.at(name, state);
                if id == ABSENT || value_of[at][id as usize] != usize::MAX {
                    continue;
                }
                let text = self.text(name, id);
                let next = values.len();
                let value = *index.entry(text).or_insert(next);
                if value == next {
                    values.push(text);
                }
                value_of[at][id as usize] = value;
            }
        }
        if let Some(order) = declared
            && !values.is_empty()
            && values.iter().all(|v| order.iter().any(|d| d == v))
        {
            return order
                .iter()
                .filter(|d| index.contains_key(d.as_str()))
                .cloned()
                .collect();
        }
        let texts = |order: &[usize]| -> Vec<String> {
            order
                .iter()
                .map(|&value| values[value].to_owned())
                .collect()
        };
        let numbers: Option<Vec<f64>> = values
            .iter()
            .map(|text| Some(js_number(text)).filter(|number| !text.is_empty() && !number.is_nan()))
            .collect();
        if let Some(numbers) = numbers {
            let mut order: Vec<usize> = (0..values.len()).collect();
            order.sort_by(|&a, &b| {
                numbers[a]
                    .partial_cmp(&numbers[b])
                    .unwrap_or(Ordering::Equal)
            });
            return texts(&order);
        }
        if values
            .iter()
            .all(|text| *text == "true" || *text == "false")
        {
            let mut sorted: Vec<String> = values.iter().map(|text| (*text).to_owned()).collect();
            sorted.sort();
            return sorted;
        }
        let in_order: Vec<usize> = (0..values.len()).collect();
        if values.len() > SEARCHED_VALUES {
            return texts(&in_order);
        }
        let mut moves: HashMap<(usize, usize), u64> = HashMap::new();
        for edge in &self.edges {
            if edge.from == ABSENT || edge.to == ABSENT {
                continue;
            }
            for (at, &name) in names.iter().enumerate() {
                let (a, b) = (
                    self.at(name, edge.from as usize),
                    self.at(name, edge.to as usize),
                );
                if a == b {
                    continue;
                }
                if a == ABSENT || b == ABSENT {
                    return texts(&in_order);
                }
                let pair = (value_of[at][a as usize], value_of[at][b as usize]);
                *moves.entry(pair).or_insert(0) += 1;
            }
        }
        let start = (0..self.state_count())
            .find(|&state| self.initial[state])
            .map(|state| self.at(names[0], state))
            .filter(|&id| id != ABSENT)
            .map(|id| value_of[0][id as usize]);
        let mut order = in_order;
        let mut place = vec![0; values.len()];
        let mut best: Option<(Vec<usize>, u64, usize)> = None;
        loop {
            for (at, &value) in order.iter().enumerate() {
                place[value] = at;
            }
            let cost: u64 = moves
                .iter()
                .map(|(&(a, b), &times)| place[a].abs_diff(place[b]) as u64 * times)
                .sum();
            let first = start.map_or(0, |value| place[value]);
            let better = best.as_ref().is_none_or(|(_, best_cost, best_first)| {
                cost < *best_cost || (cost == *best_cost && first < *best_first)
            });
            if better {
                best = Some((order.clone(), cost, first));
            }
            if !next_permutation(&mut order) {
                break;
            }
        }
        texts(&best.map(|(order, _, _)| order).unwrap_or_default())
    }

    pub(crate) fn build_grid(&self, x: &str, y: &str) -> Grid {
        self.build_grid_with_orders(x, y, &HashMap::new())
    }

    pub(crate) fn build_grid_with_orders(
        &self,
        x: &str,
        y: &str,
        orders: &HashMap<String, Vec<String>>,
    ) -> Grid {
        let sibling = base(x) == base(y);
        let (x_name, y_name) = (self.column(x), self.column(y));
        let both = [x_name, y_name];
        let x_declared = orders.get(base(x)).map(Vec::as_slice);
        let y_declared = orders.get(base(y)).map(Vec::as_slice);
        let cols = self.axis_order(if sibling { &both[..] } else { &both[..1] }, x_declared);
        let rows = if sibling {
            cols.clone()
        } else {
            self.axis_order(&[y_name], y_declared)
        };
        let place = |axis: &[String], name: Option<usize>, state: usize| {
            let id = self.at(name, state);
            if id == ABSENT {
                return -1;
            }
            let text = self.text(name, id);
            axis.iter()
                .position(|value| value == text)
                .map_or(-1, |at| at as i64)
        };
        let mut keys = CellKeys::new(self, x_name, y_name);
        let mut cells: Vec<Cell> = Vec::new();
        let mut cell_of: Vec<u32> = Vec::with_capacity(self.state_count());
        for state in 0..self.state_count() {
            let key = keys.of(state) as usize;
            if key == cells.len() {
                cells.push(Cell {
                    key: keys.keys[key].clone(),
                    col: place(&cols[..], x_name, state),
                    row: place(&rows[..], y_name, state),
                    count: 0,
                    ids: Vec::new(),
                    initial: false,
                });
            }
            let cell = &mut cells[key];
            cell.count += 1;
            cell.ids.push(state as u32);
            cell.initial = cell.initial || self.initial[state];
            cell_of.push(key as u32);
        }
        let mut links: Vec<Link> = Vec::new();
        let mut link_of_pair: HashMap<(u32, u32), usize> = HashMap::new();
        let mut link_of_key: HashMap<String, usize> = HashMap::new();
        let (mut steps, mut inside) = (0, 0);
        for edge in &self.edges {
            if edge.from == ABSENT || edge.to == ABSENT {
                continue;
            }
            let (from, to) = (cell_of[edge.from as usize], cell_of[edge.to as usize]);
            if edge.from != edge.to {
                steps += 1;
            }
            if from == to {
                if edge.from != edge.to {
                    inside += 1;
                }
                continue;
            }
            let known = link_of_pair.get(&(from, to)).copied();
            let at = known.unwrap_or_else(|| {
                let key = format!("{}>{}", cells[from as usize].key, cells[to as usize].key);
                let next = links.len();
                let at = *link_of_key.entry(key.clone()).or_insert(next);
                if at == next {
                    links.push(Link {
                        key,
                        from: from as usize,
                        to: to as usize,
                        count: 0,
                        actions: Vec::new(),
                        back: false,
                        blocked: false,
                        span: 0,
                    });
                }
                link_of_pair.insert((from, to), at);
                at
            });
            let link = &mut links[at];
            link.count += 1;
            if let Some(action) = self.action(edge).filter(|action| !action.is_empty())
                && !link.actions.iter().any(|known| known == action)
            {
                link.actions.push(action.to_owned());
            }
        }
        let occupied: HashSet<(i64, i64)> = cells.iter().map(|cell| (cell.row, cell.col)).collect();
        for link in &mut links {
            let (from, to) = (&cells[link.from], &cells[link.to]);
            link.back = link_of_key.contains_key(&format!("{}>{}", to.key, from.key));
            let (rows_moved, cols_moved) = (to.row - from.row, to.col - from.col);
            let span = rows_moved.abs().max(cols_moved.abs());
            link.span = span;
            link.blocked = (1..span).any(|i| {
                rows_moved * i % span == 0
                    && cols_moved * i % span == 0
                    && occupied.contains(&(
                        from.row + rows_moved * i / span,
                        from.col + cols_moved * i / span,
                    ))
            });
        }
        Grid {
            x: x.to_owned(),
            y: y.to_owned(),
            cols,
            rows,
            shared: self.state_count() - cells.len(),
            cells,
            links,
            steps,
            inside,
        }
    }
}
