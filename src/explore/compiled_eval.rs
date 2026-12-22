use super::*;

mod calls;
mod maps;
mod operand;
mod ops;
mod scalars;
mod sets;
#[cfg(all(test, feature = "native", not(target_arch = "wasm32")))]
mod tests;
mod unreachable;
use calls::lambdas::CompiledLambda;
use scalars::Scalar;

type Thunk<'a, T> = Arc<
    dyn Fn(
            &Explorer<'a>,
            Option<&State<'a>>,
            &mut Environment<'a>,
            &mut EvalCache<'a>,
        ) -> Result<T, RuntimeError>
        + Send
        + Sync
        + 'a,
>;

#[derive(Clone)]
pub(super) enum Node<'a> {
    Int(Thunk<'a, i64>),
    Bool(Thunk<'a, bool>),
    Value(Thunk<'a, Value<'a>>),
}

impl<'a> Node<'a> {
    pub(super) fn eval(
        &self,
        e: &Explorer<'a>,
        s: Option<&State<'a>>,
        b: &mut Environment<'a>,
        c: &mut EvalCache<'a>,
    ) -> Result<Value<'a>, RuntimeError> {
        match self {
            Self::Int(f) => f(e, s, b, c).map(Value::Int),
            Self::Bool(f) => f(e, s, b, c).map(Value::Bool),
            Self::Value(f) => f(e, s, b, c),
        }
    }
    fn int(self) -> Thunk<'a, i64> {
        let Self::Int(f) = self else {
            unreachable!("typed integer expression")
        };
        f
    }
    fn boolean(self) -> Thunk<'a, bool> {
        let Self::Bool(f) = self else {
            unreachable!("typed Boolean expression")
        };
        f
    }
    fn value(self) -> Thunk<'a, Value<'a>> {
        match self {
            Self::Value(f) => f,
            Self::Int(f) => Arc::new(move |e, s, b, c| f(e, s, b, c).map(Value::Int)),
            Self::Bool(f) => Arc::new(move |e, s, b, c| f(e, s, b, c).map(Value::Bool)),
        }
    }
}

fn guarded<'a, T: 'a, F>(f: F, call: bool) -> Thunk<'a, T>
where
    F: Fn(
            &Explorer<'a>,
            Option<&State<'a>>,
            &mut Environment<'a>,
            &mut EvalCache<'a>,
        ) -> Result<T, RuntimeError>
        + Send
        + Sync
        + 'a,
{
    Arc::new(move |e, s, b, c| {
        crate::count!(eval_node_calls);
        c.expression_depth += 1;
        let result = if call || c.expression_depth % 64 == 0 {
            crate::stack::maybe_grow(|| f(e, s, b, c))
        } else {
            f(e, s, b, c)
        };
        c.expression_depth -= 1;
        result
    })
}

#[cfg(feature = "counters")]
fn counted<'a, T: 'a>(f: Thunk<'a, T>, counter: Arc<super::counters::exprs::Expr>) -> Thunk<'a, T> {
    Arc::new(move |e, s, b, c| {
        super::counters::exprs::call(&counter, s, b);
        f(e, s, b, c)
    })
}

#[cfg(feature = "counters")]
fn kind_name(kind: &ExprKind) -> String {
    match kind {
        ExprKind::Binary(op, ..) => format!("Binary::{op:?}"),
        ExprKind::Unary(op, _) => format!("Unary::{op:?}"),
        ExprKind::Builtin(builtin, _) => format!("Builtin::{builtin:?}"),
        _ => {
            let text = format!("{kind:?}");
            text.split(['(', ' ', '{']).next().unwrap_or("").to_string()
        }
    }
}

#[derive(Default)]
pub(super) struct Program<'a> {
    nodes: Vec<Option<Node<'a>>>,
    pub(super) reads: Vec<Option<Thunk<'a, read_value::ReadValue<'a>>>>,
    order: Vec<(bool, ExprId)>,
    lambdas: HashMap<ExprId, CompiledLambda>,
}
impl<'a> Program<'a> {
    pub(super) fn lambda(
        &self,
        model: &'a core::Model,
        lambda: ExprId,
    ) -> (&'a [SymbolId], &CompiledLambda, ExprId) {
        let ExprKind::Lambda { parameters, body } = &model.expression(lambda).kind else {
            unreachable!("a lambda value names a lambda expression")
        };
        (parameters, &self.lambdas[&lambda], *body)
    }

    pub(super) fn replace(&mut self, id: ExprId, node: Node<'a>) -> Option<Node<'a>> {
        self.nodes.get_mut(id.0)?.replace(node)
    }
}
impl<'a> std::ops::Deref for Program<'a> {
    type Target = [Option<Node<'a>>];
    fn deref(&self) -> &Self::Target {
        &self.nodes
    }
}
impl Drop for Program<'_> {
    fn drop(&mut self) {
        for &(read, id) in self.order.iter().rev() {
            if read {
                self.reads[id.0].take();
            } else {
                self.nodes[id.0].take();
            }
        }
    }
}

pub(super) fn compile<'a>(explorer: &Explorer<'a>) -> Program<'a> {
    let mut builder = Builder {
        explorer,
        memo: vec![None; explorer.model.expressions.len()],
        order: Vec::with_capacity(explorer.model.expressions.len()),
        reads: vec![None; explorer.model.expressions.len()],
        lambdas: HashMap::default(),
    };
    for id in 0..builder.memo.len() {
        builder.node(ExprId(id));
    }
    for id in 0..builder.memo.len() {
        builder.read(ExprId(id));
    }
    Program {
        reads: builder.reads,
        nodes: builder.memo,
        order: builder.order,
        lambdas: builder.lambdas,
    }
}

struct Builder<'e, 'a> {
    explorer: &'e Explorer<'a>,
    memo: Vec<Option<Node<'a>>>,
    reads: Vec<Option<Thunk<'a, read_value::ReadValue<'a>>>>,
    order: Vec<(bool, ExprId)>,
    lambdas: HashMap<ExprId, CompiledLambda>,
}
impl<'a> Builder<'_, 'a> {
    fn node(&mut self, id: ExprId) -> Node<'a> {
        if let Some(node) = &self.memo[id.0] {
            return node.clone();
        }
        let node = crate::stack::maybe_grow(|| self.build(id));
        let node = if let Some(contracts) = self.explorer.model.inlined_requires.get(&id).cloned() {
            let checks: Vec<_> = contracts
                .into_iter()
                .map(|contract| {
                    let condition = self.node(contract.condition).boolean();
                    (contract, condition)
                })
                .collect();
            calls::typed(
                &self.explorer.model.expression(id).ty,
                guarded(
                    move |e, s, b, c| {
                        for (contract, condition) in &checks {
                            if !condition(e, s, b, c)? {
                                return Err(e.requires_error(contract.function, &contract.source));
                            }
                        }
                        node.eval(e, s, b, c)
                    },
                    false,
                ),
            )
        } else {
            node
        };
        #[cfg(feature = "counters")]
        let node = {
            let expression = self.explorer.model.expression(id);
            let counter =
                super::counters::exprs::register(kind_name(&expression.kind), &expression.origin);
            match node {
                Node::Int(f) => Node::Int(counted(f, counter)),
                Node::Bool(f) => Node::Bool(counted(f, counter)),
                Node::Value(f) => Node::Value(counted(f, counter)),
            }
        };
        self.memo[id.0] = Some(node.clone());
        self.order.push((false, id));
        node
    }
    fn read(&mut self, id: ExprId) -> Thunk<'a, read_value::ReadValue<'a>> {
        if let Some(read) = &self.reads[id.0] {
            return read.clone();
        }
        let read = crate::stack::maybe_grow(|| maps::read(self, id));
        #[cfg(feature = "counters")]
        let read = {
            let expression = self.explorer.model.expression(id);
            let kind = format!("Read:{}", kind_name(&expression.kind));
            counted(
                read,
                super::counters::exprs::register(kind, &expression.origin),
            )
        };
        self.reads[id.0] = Some(read.clone());
        self.order.push((true, id));
        read
    }
    fn build(&mut self, id: ExprId) -> Node<'a> {
        if let Some(node) = unreachable::build(self, id) {
            return node;
        }
        if let Some(node) = sets::build(self, id) {
            return node;
        }
        if let Some(node) = maps::build(self, id) {
            return node;
        }
        if let Some(node) = calls::build(self, id) {
            return node;
        }
        let expression = self.explorer.model.expression(id);
        let kind = expression.kind.clone();
        let source = expression.origin.clone();
        if let ExprKind::After(value) = kind {
            let value = self.node(value);
            let f: Thunk<'a, Value<'a>> = guarded(
                move |e, _, b, _| {
                    let after = State(e.model.states.iter().map(|symbol| b[symbol.0]
                    .ok_or_else(|| RuntimeError {
                        stop: None,
                        message: "internal error: after-state expression has no successor binding".into(),
                        source: source.clone(),
                    })).collect::<Result<Vec<_>, _>>()?);
                    value.eval(e, Some(&after), b, &mut eval_cache::CacheLease::new())
                },
                false,
            );
            return match expression.ty {
                ValueType::Int => {
                    Node::Int(Arc::new(move |e, s, b, c| f(e, s, b, c).map(i64::extract)))
                }
                ValueType::Bool => {
                    Node::Bool(Arc::new(move |e, s, b, c| f(e, s, b, c).map(bool::extract)))
                }
                _ => Node::Value(f),
            };
        }
        match expression.ty {
            ValueType::Int => {
                if let Some(f) = self.primitive::<i64>(&kind, &source) {
                    return Node::Int(f);
                }
                let f: Thunk<'a, i64> = match kind {
                    ExprKind::Literal(Literal::Int(ref text)) => {
                        let parsed = text.parse::<i64>();
                        Arc::new(move |e, _, _, _| {
                            let value = parsed.as_ref().copied().map_err(|_| RuntimeError {
                                stop: None,
                                message: NATIVE_INTEGER_LIMIT.into(),
                                source: source.clone(),
                            })?;
                            e.integer_range.record(value, &source);
                            Ok(value)
                        })
                    }
                    ExprKind::Unary(Unary::Neg, value) => {
                        if let ExprKind::Literal(Literal::Int(text)) =
                            &self.explorer.model.expression(value).kind
                        {
                            let parsed = text
                                .parse::<i128>()
                                .ok()
                                .and_then(|v| v.checked_neg())
                                .and_then(|v| i64::try_from(v).ok());
                            Arc::new(move |e, _, _, _| {
                                let value = parsed.ok_or_else(|| RuntimeError {
                                    stop: None,
                                    message: NATIVE_INTEGER_LIMIT.into(),
                                    source: source.clone(),
                                })?;
                                e.integer_range.record(value, &source);
                                Ok(value)
                            })
                        } else {
                            let value = self.node(value).int();
                            guarded(
                                move |e, s, b, c| {
                                    let v = value(e, s, b, c)?.checked_neg().ok_or_else(|| {
                                        RuntimeError {
                                            stop: None,
                                            message: NATIVE_INTEGER_LIMIT.into(),
                                            source: source.clone(),
                                        }
                                    })?;
                                    e.integer_range.record(v, &source);
                                    Ok(v)
                                },
                                false,
                            )
                        }
                    }
                    ExprKind::Binary(op, left, right) => {
                        ops::arithmetic(op, self.operand(left), self.operand(right), source)
                    }
                    _ => unreachable!("uncompiled scalar expression: {kind:?}"),
                };
                Node::Int(f)
            }
            ValueType::Bool => {
                if let Some(f) = self.primitive::<bool>(&kind, &source) {
                    return Node::Bool(f);
                }
                let f: Thunk<'a, bool> = match kind {
                    ExprKind::Literal(Literal::Bool(v)) => Arc::new(move |_, _, _, _| Ok(v)),
                    ExprKind::Unary(Unary::Always | Unary::Eventually, _) => guarded(
                        move |_, _, _, _| {
                            Err(RuntimeError {
                                stop: None,
                                message:
                                    "temporal expression is not checked by the native explorer"
                                        .into(),
                                source: source.clone(),
                            })
                        },
                        false,
                    ),
                    ExprKind::Unary(Unary::Not, value) => {
                        let value = self.node(value).boolean();
                        guarded(move |e, s, b, c| value(e, s, b, c).map(|v| !v), false)
                    }
                    ExprKind::Binary(op @ (Binary::Equal | Binary::NotEqual), left, right)
                        if !matches!(
                            self.explorer.model.expression(left).ty,
                            ValueType::Int | ValueType::Bool
                        ) =>
                    {
                        let empty = |id: ExprId| {
                            self.fusable(id)
                                && matches!(
                                    self.explorer.literal_values[id.0],
                                    Some(Value::List(list)) if list.is_empty()
                                )
                                || matches!(
                                    self.explorer.literal_values[id.0],
                                    Some(Value::Set(set)) if set.is_empty()
                                )
                        };
                        let empty = if empty(right) {
                            Some(left)
                        } else if empty(left) {
                            Some(right)
                        } else {
                            None
                        };
                        if let Some(other) = empty {
                            let other = self.read_operand(other);
                            return Node::Bool(guarded(
                                move |e, s, b, c| {
                                    let other = other.get(e, s, b, c)?;
                                    let empty = match other.get(e, s, b) {
                                        Value::List(list) => list.is_empty(),
                                        Value::Set(set) => set.is_empty(),
                                        _ => unreachable!("typed empty collection comparison"),
                                    };
                                    Ok(if op == Binary::Equal { empty } else { !empty })
                                },
                                false,
                            ));
                        }
                        let left = self.read_operand(left);
                        let right = self.read_operand(right);
                        guarded(
                            move |e, s, b, c| {
                                let left = left.get(e, s, b, c)?;
                                let right = right.get(e, s, b, c)?;
                                let equal = left.get(e, s, b) == right.get(e, s, b);
                                Ok(if op == Binary::Equal { equal } else { !equal })
                            },
                            false,
                        )
                    }
                    ExprKind::Binary(
                        op @ (Binary::Less
                        | Binary::Greater
                        | Binary::LessEqual
                        | Binary::GreaterEqual
                        | Binary::Equal
                        | Binary::NotEqual),
                        left,
                        right,
                    ) if matches!(self.explorer.model.expression(left).ty, ValueType::Int) => {
                        ops::compare_int(op, self.operand(left), self.operand(right))
                    }
                    ExprKind::Binary(op @ (Binary::Equal | Binary::NotEqual), left, right) => {
                        ops::compare_bool(op, self.operand(left), self.operand(right))
                    }
                    ExprKind::Binary(op, left, right) => {
                        let left = self.node(left);
                        let right = self.node(right);
                        ops::boolean(op, left, right).expect("compiled Boolean operator")
                    }
                    ExprKind::Quant {
                        universal,
                        binder,
                        domain,
                        value,
                    } => {
                        let value = self.node(value).boolean();
                        let range = match self.explorer.model.expression(domain).kind {
                            ExprKind::Binary(Binary::Range, lo, hi) => {
                                Some((self.node(lo).int(), self.node(hi).int()))
                            }
                            _ => None,
                        };
                        ops::quantifier(universal, binder, domain, value, range)
                    }
                    _ => unreachable!("uncompiled scalar expression: {kind:?}"),
                };
                Node::Bool(f)
            }
            _ => {
                let f: Thunk<'a, Value<'a>> = match kind {
                    ExprKind::Name(symbol) if self.explorer.state_indices[symbol.0].is_some() => {
                        let slot = self.explorer.state_indices[symbol.0].unwrap();
                        Arc::new(move |_, s, _, _| Ok(s.expect("current state").0[slot]))
                    }
                    ExprKind::Prime(symbol) => {
                        guarded(
                            move |_, _, b, _| {
                                b[symbol.0].ok_or_else(|| RuntimeError {
                            stop: None,
                            message: "internal error: primed state value has no successor binding".into(),
                            source: source.clone(),
                        })
                            },
                            false,
                        )
                    }
                    ExprKind::Literal(Literal::String(_)) => {
                        Arc::new(move |e, _, _, _| Ok(e.literal_values[id.0].unwrap()))
                    }
                    ExprKind::Literal(Literal::Enum { owner, variant }) => {
                        let variant = self.explorer.enum_index(owner, &variant);
                        Arc::new(move |_, _, _, _| Ok(Value::Enum(owner, variant)))
                    }
                    _ => unreachable!("uncompiled expression: {kind:?}"),
                };
                Node::Value(f)
            }
        }
    }
}
