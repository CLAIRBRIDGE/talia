use super::Value;

pub(super) enum Arguments<'a> {
    Inline { values: [Value<'a>; 4], len: usize },
    Heap(Vec<Value<'a>>),
}

impl<'a> FromIterator<Value<'a>> for Arguments<'a> {
    fn from_iter<T: IntoIterator<Item = Value<'a>>>(items: T) -> Self {
        let mut values = [const { Value::Bool(false) }; 4];
        let mut iter = items.into_iter();
        for len in 0..4 {
            match iter.next() {
                Some(value) => values[len] = value,
                None => return Self::Inline { values, len },
            }
        }
        match iter.next() {
            None => Self::Inline { values, len: 4 },
            Some(next) => Self::Heap(values.into_iter().chain([next]).chain(iter).collect()),
        }
    }
}

impl<'a, const N: usize> From<[Value<'a>; N]> for Arguments<'a> {
    fn from(values: [Value<'a>; N]) -> Self {
        values.into_iter().collect()
    }
}

impl<'a> std::ops::Deref for Arguments<'a> {
    type Target = [Value<'a>];
    fn deref(&self) -> &[Value<'a>] {
        match self {
            Self::Inline { values, len } => &values[..*len],
            Self::Heap(values) => values,
        }
    }
}

impl<'a, 'b> IntoIterator for &'b Arguments<'a> {
    type Item = &'b Value<'a>;
    type IntoIter = std::slice::Iter<'b, Value<'a>>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> IntoIterator for Arguments<'a> {
    type Item = Value<'a>;
    type IntoIter = std::iter::Chain<
        std::iter::Take<std::array::IntoIter<Value<'a>, 4>>,
        std::vec::IntoIter<Value<'a>>,
    >;
    fn into_iter(self) -> Self::IntoIter {
        let (values, len, heap) = match self {
            Self::Inline { values, len } => (values, len, Vec::new()),
            Self::Heap(heap) => ([const { Value::Bool(false) }; 4], 0, heap),
        };
        values.into_iter().take(len).chain(heap)
    }
}

impl<'a> Arguments<'a> {
    pub fn into_vec(self) -> Vec<Value<'a>> {
        match self {
            Self::Heap(values) => values,
            inline => inline.into_iter().collect(),
        }
    }
}
