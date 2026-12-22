use super::*;
use read_value::{ReadValue, Root};

pub(super) enum Operand<'a, T> {
    State(usize),
    Slot(usize, Span),
    Literal(Option<T>, Span),
    Node(Thunk<'a, T>),
}

impl<'a, T: Scalar> Operand<'a, T> {
    #[inline(always)]
    pub(super) fn get(
        &self,
        e: &Explorer<'a>,
        s: Option<&State<'a>>,
        b: &mut Environment<'a>,
        c: &mut EvalCache<'a>,
    ) -> Result<T, RuntimeError> {
        match self {
            Self::State(slot) => Ok(T::extract(s.expect("current state").0[*slot])),
            Self::Slot(symbol, source) => b[*symbol].map(T::extract).ok_or_else(|| RuntimeError {
                stop: None,
                message: "value has no runtime binding".into(),
                source: source.clone(),
            }),
            Self::Literal(value, source) => {
                let value = value.ok_or_else(|| RuntimeError {
                    stop: None,
                    message: NATIVE_INTEGER_LIMIT.into(),
                    source: source.clone(),
                })?;
                value.literal(e, source);
                Ok(value)
            }
            Self::Node(f) => f(e, s, b, c),
        }
    }
}

pub(super) struct IntegerPath<'a> {
    root: Box<ReadOperand<'a>>,
    keys: Box<[(Operand<'a, i64>, Span)]>,
}

impl<'a> IntegerPath<'a> {
    #[inline(always)]
    pub(super) fn value(
        &self,
        e: &Explorer<'a>,
        s: Option<&State<'a>>,
        b: &mut Environment<'a>,
        c: &mut EvalCache<'a>,
    ) -> Result<Value<'a>, RuntimeError> {
        let root = self.root.get(e, s, b, c)?;
        let mut current = *root.get(e, s, b);
        for (key, source) in &self.keys {
            let key = key.get(e, s, b, c)?;
            let map = e.map_value(&current, source)?;
            let index = map.integer_position(key).ok_or_else(|| RuntimeError {
                stop: None,
                message: "map lookup key is absent".into(),
                source: source.clone(),
            })?;
            current = *map.value_at(index);
        }
        Ok(current)
    }
}

pub(super) enum ReadOperand<'a> {
    State(usize),
    Literal(usize),
    Binding(usize, Node<'a>),
    Path(IntegerPath<'a>),
    Read(Thunk<'a, ReadValue<'a>>),
}

impl<'a> ReadOperand<'a> {
    #[inline(always)]
    pub(super) fn get(
        &self,
        e: &Explorer<'a>,
        s: Option<&State<'a>>,
        b: &mut Environment<'a>,
        c: &mut EvalCache<'a>,
    ) -> Result<ReadValue<'a>, RuntimeError> {
        match self {
            Self::State(slot) => Ok(ReadValue::new(Root::State(*slot))),
            Self::Literal(id) => Ok(ReadValue::new(Root::Literal(*id))),
            Self::Binding(symbol, node) => {
                if b[*symbol].is_some() {
                    return Ok(ReadValue::new(Root::Binding(*symbol)));
                }
                node.eval(e, s, b, c)
                    .map(|v| ReadValue::new(Root::Owned(v)))
            }
            Self::Path(path) => path
                .value(e, s, b, c)
                .map(|v| ReadValue::new(Root::Owned(v))),
            Self::Read(f) => f(e, s, b, c),
        }
    }
}

pub(super) enum ValueOperand<'a> {
    State(usize),
    Slot(usize, Span),
    Path(IntegerPath<'a>),
    Node(Thunk<'a, Value<'a>>),
}

impl<'a> ValueOperand<'a> {
    #[inline(always)]
    pub(super) fn get(
        &self,
        e: &Explorer<'a>,
        s: Option<&State<'a>>,
        b: &mut Environment<'a>,
        c: &mut EvalCache<'a>,
    ) -> Result<Value<'a>, RuntimeError> {
        match self {
            Self::State(slot) => Ok(s.expect("current state").0[*slot]),
            Self::Slot(symbol, source) => b[*symbol].ok_or_else(|| RuntimeError {
                stop: None,
                message: "value has no runtime binding".into(),
                source: source.clone(),
            }),
            Self::Path(path) => path.value(e, s, b, c),
            Self::Node(f) => f(e, s, b, c),
        }
    }
}

enum Leaf {
    State(usize),
    Slot(usize),
}

impl<'a> Builder<'_, 'a> {
    pub(super) fn fusable(&self, id: ExprId) -> bool {
        !self.explorer.no_operand_fusion && !self.explorer.model.inlined_requires.contains_key(&id)
    }
    fn leaf(&self, id: ExprId) -> Option<Leaf> {
        if !self.fusable(id) {
            return None;
        }
        let ExprKind::Name(symbol) = self.explorer.model.expression(id).kind else {
            return None;
        };
        if let Some(slot) = self.explorer.state_indices[symbol.0] {
            return Some(Leaf::State(slot));
        }
        (self.explorer.definitions[symbol.0].is_none()).then_some(Leaf::Slot(symbol.0))
    }
    pub(super) fn operand<T: Scalar>(&mut self, id: ExprId) -> Operand<'a, T> {
        let source = self.explorer.model.expression(id).origin.clone();
        match self.leaf(id) {
            Some(Leaf::State(slot)) => return Operand::State(slot),
            Some(Leaf::Slot(symbol)) => return Operand::Slot(symbol, source),
            None => {}
        }
        if self.fusable(id)
            && let ExprKind::Literal(literal) = &self.explorer.model.expression(id).kind
            && let Some(value) = T::from_literal(literal)
        {
            return Operand::Literal(value, source);
        }
        Operand::Node(T::thunk(self.node(id)))
    }
    pub(super) fn integer_path(&mut self, id: ExprId) -> Option<IntegerPath<'a>> {
        if self.explorer.no_read_owned {
            return None;
        }
        let mut levels = Vec::new();
        let mut current = id;
        while self.fusable(current) && self.explorer.literal_values[current.0].is_none() {
            let expression = self.explorer.model.expression(current);
            let ExprKind::Index(base, key) = expression.kind else {
                break;
            };
            let integer_key = matches!(
                &self.explorer.model.expression(base).ty,
                ValueType::Map(key, _) if matches!(key.as_ref(), ValueType::Int)
            );
            if !integer_key {
                break;
            }
            levels.push((key, expression.origin.clone()));
            current = base;
        }
        if levels.is_empty() {
            return None;
        }
        let root = Box::new(self.read_operand(current));
        let keys = levels
            .into_iter()
            .rev()
            .map(|(key, source)| (self.operand::<i64>(key), source))
            .collect();
        Some(IntegerPath { root, keys })
    }
    pub(super) fn value_operand(&mut self, id: ExprId) -> ValueOperand<'a> {
        if let Some(path) = self.integer_path(id) {
            return ValueOperand::Path(path);
        }
        let source = self.explorer.model.expression(id).origin.clone();
        match self.leaf(id) {
            Some(Leaf::State(slot)) => ValueOperand::State(slot),
            Some(Leaf::Slot(symbol)) => ValueOperand::Slot(symbol, source),
            None => ValueOperand::Node(self.node(id).value()),
        }
    }
    pub(super) fn read_operand(&mut self, id: ExprId) -> ReadOperand<'a> {
        if !self.fusable(id) {
            return ReadOperand::Read(self.read(id));
        }
        if self.explorer.literal_values[id.0].is_some() {
            return ReadOperand::Literal(id.0);
        }
        if let Some(path) = self.integer_path(id) {
            return ReadOperand::Path(path);
        }
        if let ExprKind::Name(symbol) = self.explorer.model.expression(id).kind {
            if let Some(slot) = self.explorer.state_indices[symbol.0] {
                return ReadOperand::State(slot);
            }
            if self.explorer.model.symbol(symbol).kind != SymbolKind::Derived {
                return ReadOperand::Binding(symbol.0, self.node(id));
            }
        }
        ReadOperand::Read(self.read(id))
    }
}
