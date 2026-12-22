use super::*;

pub(super) fn permutations(model: &Checked) -> Vec<CheckWarning> {
    let declarations = model
        .authored_declarations
        .iter()
        .map(|d| (d.name.as_str(), d))
        .collect::<BTreeMap<_, _>>();
    let mut output = Vec::new();
    let mut seen = BTreeSet::new();
    let mut bound = Bound {
        model,
        declarations: &declarations,
        locals: BTreeMap::new(),
        saved: Vec::new(),
        integers: Default::default(),
        sets: Default::default(),
    };
    for declaration in model
        .authored_declarations
        .iter()
        .filter(|declaration| !declaration.name.contains(crate::modules::WATCH_MARK))
    {
        scope::declaration(declaration, &mut bound, &mut |bound, expression| {
            let ExprKind::Call(callee, arguments) = &expression.kind else {
                return;
            };
            let [argument] = arguments.as_slice() else {
                return;
            };
            if model.resolved_builtin(expression) != Some("list.permutations")
                && call_name(callee).as_deref() != Some("list.permutations")
            {
                return;
            }
            let Some(n) = bound.set(argument, &mut BTreeSet::new(), true) else {
                return;
            };
            let position = Span {
                node: None,
                ..expression.span.clone()
            };
            if n <= 9 || !seen.insert(position) {
                return;
            }
            let written = model
                .names
                .permutation_arguments
                .get(&argument.span)
                .map(|text| text.as_str().to_owned())
                .unwrap_or_else(|| {
                    model
                        .names
                        .translate_text(&crate::structure::expression_text(argument))
                });
            output.push(CheckWarning {
                kind: CheckWarningKind::LargePermutations,
                message: format!("list.permutations({written}) has up to {n}! = {} elements; every engine enumerates them", factorial(n)),
                help: String::new(), span: expression.span.clone(),
            });
        });
    }
    output
}

struct Bound<'a> {
    model: &'a Checked,
    declarations: &'a BTreeMap<&'a str, &'a Decl>,
    locals: BTreeMap<String, Local>,
    saved: Vec<(String, Option<Local>)>,
    integers: std::cell::RefCell<BTreeMap<String, Option<i128>>>,
    sets: std::cell::RefCell<BTreeMap<String, Option<u64>>>,
}
impl Bound<'_> {
    fn integer(&self, value: &Expr, active: &mut BTreeSet<String>, local: bool) -> Option<i128> {
        match &value.unparenthesized().kind {
            ExprKind::Int(value) => value.parse().ok(),
            ExprKind::Unary(op, value) if op == "-" => {
                self.integer(value, active, local)?.checked_neg()
            }
            ExprKind::Name(name) if local && self.locals.contains_key(name) => {
                self.locals[name].integer
            }
            ExprKind::Name(name) if active.insert(name.clone()) => {
                if let Some(value) = self.integers.borrow().get(name) {
                    active.remove(name);
                    return *value;
                }
                let result = self
                    .declarations
                    .get(name.as_str())
                    .and_then(|d| match &d.kind {
                        DeclKind::Const(value, _) => self.integer(value, active, false),
                        _ => None,
                    });
                active.remove(name);
                self.integers.borrow_mut().insert(name.clone(), result);
                result
            }
            ExprKind::Binary(op, left, right) => {
                let a = self.integer(left, active, local)?;
                let b = self.integer(right, active, local)?;
                match op.as_str() {
                    "+" => a.checked_add(b),
                    "-" => a.checked_sub(b),
                    "*" => a.checked_mul(b),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn set(&self, value: &Expr, active: &mut BTreeSet<String>, local: bool) -> Option<u64> {
        let syntax = match &value.unparenthesized().kind {
            ExprKind::Binary(op, a, b) if op == ".." => {
                let low = self.integer(a, active, local)?;
                let high = self.integer(b, active, local)?;
                Some(u64::try_from((high.checked_sub(low)?.checked_add(1)?).max(0)).ok()?)
            }
            ExprKind::Call(callee, values) => match call_name(callee).as_deref() {
                Some("set.of") => Some(values.len() as u64),
                Some("set.empty") => Some(0),
                _ => None,
            },
            ExprKind::Name(name) if local && self.locals.contains_key(name) => {
                self.locals[name].set
            }
            ExprKind::Name(name) if active.insert(name.clone()) => {
                if let Some(value) = self.sets.borrow().get(name) {
                    active.remove(name);
                    return *value;
                }
                let result = self
                    .declarations
                    .get(name.as_str())
                    .and_then(|d| match &d.kind {
                        DeclKind::Const(value, _) => self.set(value, active, false),
                        DeclKind::Enum(values) => Some(values.len() as u64),
                        DeclKind::State {
                            annotation: Some(annotation),
                            ..
                        }
                        | DeclKind::Param(Some(annotation)) => {
                            self.annotation(annotation, active, false)
                        }
                        _ => None,
                    });
                active.remove(name);
                self.sets.borrow_mut().insert(name.clone(), result);
                result
            }
            _ => None,
        };
        syntax.or_else(|| {
            let Type::Set(element) = self.model.types.get(self.model.source_type(value)?) else {
                return None;
            };
            match self.model.types.get(*element) {
                Type::Enum(name) => Some(self.model.enums.get(name)?.len() as u64),
                Type::Bool => Some(2),
                _ => None,
            }
        })
    }
    fn annotation(
        &self,
        annotation: &TypeSyntax,
        active: &mut BTreeSet<String>,
        local: bool,
    ) -> Option<u64> {
        if annotation.name != "Set" {
            return None;
        }
        let [element] = annotation.args.as_slice() else {
            return None;
        };
        if let Some((a, b)) = element.range.as_deref() {
            return u64::try_from(
                (self
                    .integer(b, active, local)?
                    .checked_sub(self.integer(a, active, local)?)?
                    .checked_add(1)?)
                .max(0),
            )
            .ok();
        }
        self.model
            .enums
            .get(&element.name)
            .map(|values| values.len() as u64)
    }
}

fn factorial(n: u64) -> String {
    let mut limbs = vec![1u64];
    for factor in 2..=n {
        let mut carry = 0u128;
        for limb in &mut limbs {
            let value = u128::from(*limb) * u128::from(factor) + carry;
            *limb = (value % 1_000) as u64;
            carry = value / 1_000;
        }
        while carry > 0 {
            limbs.push((carry % 1_000) as u64);
            carry /= 1_000;
        }
    }
    let mut result = limbs.pop().unwrap().to_string();
    for limb in limbs.into_iter().rev() {
        result.push_str(&format!(",{limb:03}"));
    }
    result
}

#[derive(Clone, Copy, Default)]
struct Local {
    integer: Option<i128>,
    set: Option<u64>,
}
impl Bound<'_> {
    fn bind(&mut self, name: &str, value: Local) {
        let previous = self.locals.insert(name.to_owned(), value);
        self.saved.push((name.to_owned(), previous));
    }
    fn restore(&mut self, checkpoint: usize) {
        while self.saved.len() > checkpoint {
            let (name, previous) = self.saved.pop().unwrap();
            if let Some(previous) = previous {
                self.locals.insert(name, previous);
            } else {
                self.locals.remove(&name);
            }
        }
    }
    fn local(&self, value: &Expr) -> Local {
        Local {
            integer: self.integer(value, &mut BTreeSet::new(), true),
            set: self.set(value, &mut BTreeSet::new(), true),
        }
    }
}
mod scope;
