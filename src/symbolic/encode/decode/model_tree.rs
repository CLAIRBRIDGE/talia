use super::*;
use std::{borrow::Cow, rc::Rc};

#[derive(Debug)]
pub(super) enum Node {
    Atom(String),
    List(Vec<ModelValue>),
}
pub(super) type ModelValue = Rc<Node>;

pub(super) enum Input<'a> {
    Text(&'a str),
    Tree(&'a ModelValue),
}
impl Input<'_> {
    pub(super) fn text(&self) -> Cow<'_, str> {
        match self {
            Self::Text(text) => Cow::Borrowed(text),
            Self::Tree(value) => match value.as_ref() {
                Node::Atom(text) => Cow::Borrowed(text),
                _ => Cow::Owned(render(value)),
            },
        }
    }
    pub(super) fn expanded(&self) -> Result<ModelValue, String> {
        match self {
            Self::Text(text) => expand_lets(SExpr::parse(text)?, &mut BTreeMap::new()),
            Self::Tree(value) => Ok((*value).clone()),
        }
    }
}
impl std::fmt::Display for Input<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.text())
    }
}

pub(super) fn atom(text: impl Into<String>) -> ModelValue {
    Rc::new(Node::Atom(text.into()))
}
pub(super) fn list(values: Vec<ModelValue>) -> ModelValue {
    Rc::new(Node::List(values))
}
pub(super) fn model_atom_is(value: &ModelValue, text: &str) -> bool {
    matches!(value.as_ref(), Node::Atom(value) if value == text)
}
pub(super) fn render(value: &ModelValue) -> String {
    fn append(value: &ModelValue, out: &mut String) {
        match value.as_ref() {
            Node::Atom(text) => out.push_str(text),
            Node::List(values) => {
                out.push('(');
                for (i, value) in values.iter().enumerate() {
                    if i != 0 {
                        out.push(' ');
                    }
                    append(value, out);
                }
                out.push(')');
            }
        }
    }
    let mut out = String::new();
    append(value, &mut out);
    out
}

pub(super) fn expand_lets(
    value: SExpr,
    environment: &mut BTreeMap<String, ModelValue>,
) -> Result<ModelValue, String> {
    match value {
        SExpr::Atom(name) => Ok(environment
            .get(&name)
            .cloned()
            .unwrap_or_else(|| atom(name))),
        SExpr::List(mut values) if matches!(values.first(), Some(SExpr::Atom(name)) if name == "let") =>
        {
            if values.len() != 3 {
                return Err("invalid let expression in Z3 model".into());
            }
            let body = values.pop().unwrap();
            let SExpr::List(bindings) = values.pop().unwrap() else {
                return Err("invalid let bindings in Z3 model".into());
            };
            let mut expanded = Vec::with_capacity(bindings.len());
            for binding in bindings {
                let SExpr::List(mut pair) = binding else {
                    return Err("invalid let binding in Z3 model".into());
                };
                if pair.len() != 2 {
                    return Err("invalid let binding in Z3 model".into());
                }
                let expression = expand_lets(pair.pop().unwrap(), environment)?;
                let SExpr::Atom(name) = pair.pop().unwrap() else {
                    return Err("invalid let name in Z3 model".into());
                };
                expanded.push((name, expression));
            }
            let previous = expanded
                .into_iter()
                .map(|(name, expression)| {
                    let old = environment.insert(name.clone(), expression);
                    (name, old)
                })
                .collect::<Vec<_>>();
            let result = expand_lets(body, environment);
            for (name, old) in previous.into_iter().rev() {
                if let Some(old) = old {
                    environment.insert(name, old);
                } else {
                    environment.remove(&name);
                }
            }
            result
        }
        SExpr::List(values) => Ok(list(
            values
                .into_iter()
                .map(|value| expand_lets(value, environment))
                .collect::<Result<_, _>>()?,
        )),
    }
}

pub(super) fn datatype_parts(value: &Input<'_>) -> Result<(String, Vec<ModelValue>), String> {
    let expanded = value.expanded()?;
    match expanded.as_ref() {
        Node::Atom(constructor) => Ok((constructor.clone(), Vec::new())),
        Node::List(values) if !values.is_empty() => {
            let Node::Atom(constructor) = values[0].as_ref() else {
                return Err(format!("invalid datatype value from Z3: {value}"));
            };
            Ok((constructor.clone(), values[1..].to_vec()))
        }
        _ => Err(format!("invalid datatype value from Z3: {value}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn cost_model_lets_share_diamonds_and_preserve_scopes() {
        let mut body = "x40".to_owned();
        for depth in (1..=40).rev() {
            body = format!(
                "(let ((x{depth} (pair x{} x{}))) {body})",
                depth - 1,
                depth - 1
            );
        }
        let text = format!("(let ((x0 7)) {body})");
        let root = Input::Text(&text).expanded().unwrap();
        let mut value = &root;
        for _ in 0..40 {
            let Node::List(children) = value.as_ref() else {
                panic!("expected shared pair")
            };
            assert!(Rc::ptr_eq(&children[1], &children[2]));
            value = &children[1];
        }
        assert!(model_atom_is(value, "7"));
        let scoped = Input::Text("(let ((x 1)) (pair (let ((x 2) (y x)) (pair x y)) x))")
            .expanded()
            .unwrap();
        assert_eq!(render(&scoped), "(pair (pair 2 1) 1)");
    }
}
