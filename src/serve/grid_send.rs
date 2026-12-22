use super::build::Grid;
use super::*;
use serde::{Serialize, Serializer, ser::SerializeStruct};

pub(crate) struct Slim<'a>(&'a Grid);

pub(crate) struct Flat<'a>(Vec<(&'a str, &'a str)>);

impl Grid {
    pub(crate) fn slim(&self) -> Slim<'_> {
        Slim(self)
    }
}

impl Serialize for Slim<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        #[derive(Serialize)]
        struct SentCell<'a> {
            key: &'a str,
            col: i64,
            row: i64,
            count: usize,
            initial: bool,
        }
        #[derive(Serialize)]
        struct SentLink<'a> {
            from: usize,
            to: usize,
            count: usize,
            actions: &'a [String],
            back: bool,
            blocked: bool,
            span: i64,
        }
        let grid = self.0;
        let cells: Vec<SentCell> = grid
            .cells
            .iter()
            .map(|cell| SentCell {
                key: &cell.key,
                col: cell.col,
                row: cell.row,
                count: cell.count,
                initial: cell.initial,
            })
            .collect();
        let links: Vec<SentLink> = grid
            .links
            .iter()
            .map(|link| SentLink {
                from: link.from,
                to: link.to,
                count: link.count,
                actions: &link.actions,
                back: link.back,
                blocked: link.blocked,
                span: link.span,
            })
            .collect();
        let mut out = serializer.serialize_struct("Grid", 9)?;
        out.serialize_field("x", &grid.x)?;
        out.serialize_field("y", &grid.y)?;
        out.serialize_field("cols", &grid.cols)?;
        out.serialize_field("rows", &grid.rows)?;
        out.serialize_field("cells", &cells)?;
        out.serialize_field("links", &links)?;
        out.serialize_field("shared", &grid.shared)?;
        out.serialize_field("steps", &grid.steps)?;
        out.serialize_field("inside", &grid.inside)?;
        out.end()
    }
}

impl Serialize for Flat<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_map(self.0.iter().copied())
    }
}

impl GridData {
    pub(crate) fn states(&self) -> usize {
        self.state_count()
    }

    pub(crate) fn cell_states(
        &self,
        (x, at_x): (&str, Option<&str>),
        (y, at_y): (&str, Option<&str>),
        most: usize,
    ) -> (Vec<Flat<'_>>, usize) {
        let (Some(x), Some(y)) = (self.wanted(x, at_x), self.wanted(y, at_y)) else {
            return (Vec::new(), 0);
        };
        let mut states = Vec::new();
        let mut total = 0;
        for state in 0..self.state_count() {
            if self.at(x.0, state) != x.1 || self.at(y.0, state) != y.1 {
                continue;
            }
            total += 1;
            if states.len() < most {
                states.push(self.flat(state));
            }
        }
        (states, total)
    }

    fn wanted(&self, name: &str, text: Option<&str>) -> Option<(Option<usize>, u32)> {
        let column = self.column(name);
        let Some(text) = text else {
            return Some((column, ABSENT));
        };
        let at = self.texts[column?].iter().position(|have| have == text)?;
        Some((column, at as u32))
    }

    fn flat(&self, state: usize) -> Flat<'_> {
        Flat(
            (0..self.names.len())
                .filter_map(|name| {
                    let id = self.cells[name][state];
                    (id != ABSENT).then(|| {
                        (
                            self.names[name].as_str(),
                            self.texts[name][id as usize].as_str(),
                        )
                    })
                })
                .collect(),
        )
    }
}
