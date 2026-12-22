use super::{ArenaSlice, ArenaString, ExprId, SymbolId, ValueMap, ValueSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FunctionValue<'a> {
    Named(SymbolId, ExprId),
    Lambda(ArenaSlice<'a, Value<'a>>, ExprId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Value<'a> {
    Int(i64),
    Bool(bool),
    String(ArenaString<'a>),
    Enum(SymbolId, usize),
    Record(SymbolId, ArenaSlice<'a, Value<'a>>),
    Message(SymbolId, ArenaString<'a>, ArenaSlice<'a, Value<'a>>),
    Tuple(ArenaSlice<'a, Value<'a>>),
    Set(ValueSet<'a>),
    List(ArenaSlice<'a, Value<'a>>),
    Map(ValueMap<'a>),
    Function(FunctionValue<'a>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct State<'a>(pub Vec<Value<'a>>);

impl Drop for State<'_> {
    fn drop(&mut self) {
        super::scratch::recycle_state_vec(std::mem::take(&mut self.0));
    }
}
