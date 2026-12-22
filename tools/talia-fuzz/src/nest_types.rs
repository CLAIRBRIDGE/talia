use crate::nest::Idx;

#[derive(Clone, Debug)]
pub enum Ty {
    Int,
    Bool,
    Map(Idx, Box<Ty>),
}

impl Ty {
    pub fn text(&self, bound: i64) -> String {
        match self {
            Ty::Int if bound == 0 => "Int".into(),
            Ty::Int => format!("0..{bound}"),
            Ty::Bool => "Bool".into(),
            Ty::Map(idx, inner) => format!("Map({}, {})", idx.text(), inner.text(bound)),
        }
    }
    pub fn size(&self, bound: i64) -> u64 {
        match self {
            Ty::Int => bound as u64 + 1,
            Ty::Bool => 2,
            Ty::Map(idx, inner) => inner.size(bound).saturating_pow(idx.members().len() as u32),
        }
    }
    pub fn init(&self) -> String {
        match self {
            Ty::Int => "0".into(),
            Ty::Bool => "False".into(),
            Ty::Map(idx, inner) => {
                let items: Vec<String> = idx
                    .members()
                    .iter()
                    .map(|m| format!("{m}: {}", inner.init()))
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
        }
    }
    pub fn mapped(&self, expr: &str, function: bool) -> String {
        match self {
            Ty::Int if function => format!("{expr} // 2"),
            Ty::Map(idx, inner) if function => {
                let items: Vec<String> = idx
                    .members()
                    .iter()
                    .map(|m| format!("{m}: {}", inner.mapped(&format!("{expr}[{m}]"), true)))
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
            _ => expr.to_string(),
        }
    }
}
