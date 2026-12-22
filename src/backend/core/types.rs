use super::*;
use std::sync::Arc;

#[derive(Clone)]
pub enum ValueType {
    Variable(usize),
    Int,
    Bool,
    String,
    Enum(SymbolId),
    Record(SymbolId),
    Set(Arc<ValueType>),
    List(Arc<ValueType>),
    Map(Arc<ValueType>, Arc<ValueType>),
    Tuple(Arc<[ValueType]>),
    Function(Arc<[ValueType]>, Arc<ValueType>),
}

impl ValueType {
    pub fn tuple(values: Vec<ValueType>) -> Self {
        Self::Tuple(values.into())
    }
    pub fn function(arguments: Vec<ValueType>, result: Arc<ValueType>) -> Self {
        Self::Function(arguments.into(), result)
    }

    pub fn any(&self, mut predicate: impl FnMut(&Self) -> bool) -> bool {
        let mut pending = vec![self];
        let mut seen = std::collections::HashSet::new();
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty as *const Self) {
                continue;
            }
            if predicate(ty) {
                return true;
            }
            match ty {
                Self::Set(v) | Self::List(v) => pending.push(v),
                Self::Map(k, v) => {
                    pending.push(v);
                    pending.push(k);
                }
                Self::Tuple(values) => pending.extend(values.iter().rev()),
                Self::Function(args, result) => {
                    pending.push(result);
                    pending.extend(args.iter().rev());
                }
                _ => {}
            }
        }
        false
    }

    pub fn fold<T: Clone>(&self, mut f: impl FnMut(&Self, &[T]) -> T) -> T {
        fn visit<T: Clone>(
            ty: &ValueType,
            f: &mut impl FnMut(&ValueType, &[T]) -> T,
            memo: &mut std::collections::HashMap<*const ValueType, T>,
        ) -> T {
            let key = ty as *const ValueType;
            if let Some(value) = memo.get(&key) {
                return value.clone();
            }
            let children: Vec<T> = match ty {
                ValueType::Set(v) | ValueType::List(v) => vec![visit(v, f, memo)],
                ValueType::Map(k, v) => vec![visit(k, f, memo), visit(v, f, memo)],
                ValueType::Tuple(values) => values.iter().map(|v| visit(v, f, memo)).collect(),
                ValueType::Function(args, result) => args
                    .iter()
                    .chain(std::iter::once(result.as_ref()))
                    .map(|v| visit(v, f, memo))
                    .collect(),
                _ => vec![],
            };
            let value = f(ty, &children);
            memo.insert(key, value.clone());
            value
        }
        visit(self, &mut f, &mut std::collections::HashMap::new())
    }

    pub fn complete(&self) -> bool {
        match self {
            Self::Variable(_) => false,
            Self::Set(_) | Self::List(_) | Self::Map(..) | Self::Tuple(_) | Self::Function(..) => {
                !self.any(|ty| matches!(ty, Self::Variable(_)))
            }
            _ => true,
        }
    }
}

impl PartialEq for ValueType {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for ValueType {}
impl PartialOrd for ValueType {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for ValueType {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        enum Part<'a> {
            Pair(&'a ValueType, &'a ValueType),
            Length(usize, usize),
        }
        fn tag(ty: &ValueType) -> u8 {
            match ty {
                ValueType::Variable(_) => 0,
                ValueType::Int => 1,
                ValueType::Bool => 2,
                ValueType::String => 3,
                ValueType::Enum(_) => 4,
                ValueType::Record(_) => 5,
                ValueType::Set(_) => 6,
                ValueType::List(_) => 7,
                ValueType::Map(..) => 8,
                ValueType::Tuple(_) => 9,
                ValueType::Function(..) => 10,
            }
        }
        if std::ptr::eq(self, other) {
            return Ordering::Equal;
        }
        let order = tag(self).cmp(&tag(other));
        if order != Ordering::Equal {
            return order;
        }
        match (self, other) {
            (Self::Variable(a), Self::Variable(b)) => return a.cmp(b),
            (Self::Enum(a), Self::Enum(b)) | (Self::Record(a), Self::Record(b)) => return a.cmp(b),
            (Self::Int, Self::Int) | (Self::Bool, Self::Bool) | (Self::String, Self::String) => {
                return Ordering::Equal;
            }
            (Self::Set(a), Self::Set(b)) | (Self::List(a), Self::List(b)) if Arc::ptr_eq(a, b) => {
                return Ordering::Equal;
            }
            (Self::Tuple(a), Self::Tuple(b)) if Arc::ptr_eq(a, b) => return Ordering::Equal,
            (Self::Map(ak, av), Self::Map(bk, bv))
                if Arc::ptr_eq(ak, bk) && Arc::ptr_eq(av, bv) =>
            {
                return Ordering::Equal;
            }
            (Self::Function(a, ar), Self::Function(b, br))
                if Arc::ptr_eq(a, b) && Arc::ptr_eq(ar, br) =>
            {
                return Ordering::Equal;
            }
            _ => {}
        }
        let mut pending = vec![Part::Pair(self, other)];
        let mut seen = std::collections::HashSet::new();
        while let Some(part) = pending.pop() {
            let (a, b) = match part {
                Part::Length(a, b) => {
                    let c = a.cmp(&b);
                    if c != Ordering::Equal {
                        return c;
                    }
                    continue;
                }
                Part::Pair(a, b) => (a, b),
            };
            if std::ptr::eq(a, b) || !seen.insert((a as *const Self, b as *const Self)) {
                continue;
            }
            let c = tag(a).cmp(&tag(b));
            if c != Ordering::Equal {
                return c;
            }
            let c = match (a, b) {
                (Self::Variable(a), Self::Variable(b)) => a.cmp(b),
                (Self::Enum(a), Self::Enum(b)) | (Self::Record(a), Self::Record(b)) => a.cmp(b),
                (Self::Set(a), Self::Set(b)) | (Self::List(a), Self::List(b)) => {
                    pending.push(Part::Pair(a, b));
                    Ordering::Equal
                }
                (Self::Map(ak, av), Self::Map(bk, bv)) => {
                    pending.push(Part::Pair(av, bv));
                    pending.push(Part::Pair(ak, bk));
                    Ordering::Equal
                }
                (Self::Function(a, ar), Self::Function(b, br)) => {
                    pending.push(Part::Pair(ar, br));
                    pending.push(Part::Length(a.len(), b.len()));
                    pending.extend(a.iter().zip(b.iter()).rev().map(|(a, b)| Part::Pair(a, b)));
                    Ordering::Equal
                }
                (Self::Tuple(a), Self::Tuple(b)) => {
                    pending.push(Part::Length(a.len(), b.len()));
                    pending.extend(a.iter().zip(b.iter()).rev().map(|(a, b)| Part::Pair(a, b)));
                    Ordering::Equal
                }
                _ => Ordering::Equal,
            };
            if c != Ordering::Equal {
                return c;
            }
        }
        Ordering::Equal
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    Constant,
    State,
    Action,
    Temporal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Effect {
    pub base: Level,
    pub parameters: BTreeSet<SymbolId>,
}

impl Effect {
    pub fn at(base: Level) -> Self {
        Self {
            base,
            parameters: BTreeSet::new(),
        }
    }
    pub fn parameter(id: SymbolId) -> Self {
        Self {
            base: Level::Constant,
            parameters: BTreeSet::from([id]),
        }
    }
    pub fn join(mut self, other: &Self) -> Self {
        self.base = self.base.max(other.base);
        self.parameters.extend(&other.parameters);
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    State,
    Derived,
    Parameter,
    Constant,
    Function,
    Action,
    Branch,
    Init,
    Enum,
    Record,
    Property,
    Spec,
    Scenario,
    Local,
}

#[derive(Clone, Debug)]
pub struct Signature {
    pub parameters: Vec<SymbolId>,
    pub result: ValueType,
    pub effect: Effect,
    pub type_parameters: Vec<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StructuralKind {
    List,
    Set,
    Natural,
}

#[derive(Clone, Debug)]
pub struct RecursiveCall {
    pub function: SymbolId,
    pub parameter: Option<SymbolId>,
    pub kind: Option<StructuralKind>,
}

#[derive(Clone, Debug)]
pub struct FunctionContract {
    pub requires: Option<ExprId>,
    pub decreases: Option<ExprId>,
    pub recursive: bool,
    pub declaration: Span,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Refinement {
    #[default]
    None,
    Range {
        low: ExprId,
        high: ExprId,
        origin: Span,
    },
    Set(Box<Refinement>),
    List(Box<Refinement>),
    Map(Box<Refinement>, Box<Refinement>),
    Tuple(Vec<Refinement>),
    Constructors(BTreeMap<String, Vec<Refinement>>),
}

impl Refinement {
    pub fn is_none(&self) -> bool {
        matches!(self, Self::None)
    }

    pub fn first_origin(&self) -> Option<&Span> {
        match self {
            Self::None => None,
            Self::Range { origin, .. } => Some(origin),
            Self::Set(value) | Self::List(value) => value.first_origin(),
            Self::Map(key, value) => key.first_origin().or_else(|| value.first_origin()),
            Self::Tuple(values) => values.iter().find_map(Self::first_origin),
            Self::Constructors(values) => values.values().flatten().find_map(Self::first_origin),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Symbol {
    pub source_name: String,
    pub generated_name: String,
    pub kind: SymbolKind,
    pub ty: Option<ValueType>,
    pub signature: Option<Signature>,
    pub effect: Effect,
    pub origin: Span,
}

#[derive(Clone, Debug)]
pub struct RecordType {
    pub constructor: String,
    pub fields: Vec<(String, ValueType)>,
    pub field_refinements: Vec<Refinement>,
    pub constructors: BTreeMap<String, Vec<(String, ValueType)>>,
    pub constructor_refinements: BTreeMap<String, Vec<Refinement>>,
}

impl RecordType {
    pub fn is_message(&self) -> bool {
        self.constructors.len() > 1
    }

    pub fn constructor_fields(&self, constructor: &str) -> Option<&[(String, ValueType)]> {
        self.constructors.get(constructor).map(Vec::as_slice)
    }
}

#[derive(Clone, Debug)]
pub struct Range {
    pub symbol: SymbolId,
    pub low: ExprId,
    pub high: ExprId,
    pub origin: Span,
}

impl std::hash::Hash for ValueType {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        use std::hash::Hasher;
        let digest = self.fold(|ty, children: &[u64]| {
            let mut state = std::collections::hash_map::DefaultHasher::new();
            std::mem::discriminant(ty).hash(&mut state);
            match ty {
                Self::Variable(id) => id.hash(&mut state),
                Self::Enum(id) | Self::Record(id) => id.hash(&mut state),
                _ => {}
            }
            children.hash(&mut state);
            state.finish()
        });
        state.write_u64(digest);
    }
}

impl std::fmt::Debug for ValueType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        struct Rendered<'a>(&'a str);
        impl std::fmt::Debug for Rendered<'_> {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str(self.0)
            }
        }
        struct Fields<'a>(&'a [String]);
        impl std::fmt::Debug for Fields<'_> {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.debug_list()
                    .entries(self.0.iter().map(|s| Rendered(s)))
                    .finish()
            }
        }
        struct Node<'a>(&'a ValueType, &'a [String]);
        impl std::fmt::Debug for Node<'_> {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                match self.0 {
                    ValueType::Variable(id) => f.debug_tuple("Variable").field(id).finish(),
                    ValueType::Int => f.write_str("Int"),
                    ValueType::Bool => f.write_str("Bool"),
                    ValueType::String => f.write_str("String"),
                    ValueType::Enum(id) => f.debug_tuple("Enum").field(id).finish(),
                    ValueType::Record(id) => f.debug_tuple("Record").field(id).finish(),
                    ValueType::Set(_) => f.debug_tuple("Set").field(&Rendered(&self.1[0])).finish(),
                    ValueType::List(_) => {
                        f.debug_tuple("List").field(&Rendered(&self.1[0])).finish()
                    }
                    ValueType::Map(..) => f
                        .debug_tuple("Map")
                        .field(&Rendered(&self.1[0]))
                        .field(&Rendered(&self.1[1]))
                        .finish(),
                    ValueType::Tuple(_) => f.debug_tuple("Tuple").field(&Fields(self.1)).finish(),
                    ValueType::Function(args, _) => f
                        .debug_tuple("Function")
                        .field(&Fields(&self.1[..args.len()]))
                        .field(&Rendered(&self.1[args.len()]))
                        .finish(),
                }
            }
        }
        let pretty = f.alternate();
        let text = self.fold(|node, children: &[String]| {
            if pretty {
                format!("{:#?}", Node(node, children))
            } else {
                format!("{:?}", Node(node, children))
            }
        });
        f.write_str(&text)
    }
}
