use arbitrary::Arbitrary;

use crate::cover::Features;

choice! {
    Shape {
        Tree,
        Chain,
    }
}

choice! {
    Place {
        Expression,
        FnParam,
        FnResult,
        Const,
        Derived,
        State,
        Param,
    }
}

const DECLARED: [Place; 4] = [Place::Const, Place::Derived, Place::State, Place::Param];

choice! {
    Use {
        Equal,
        NotEqual,
        Order,
        SetMin,
        Default,
        InSet,
        Field,
    }
}

#[derive(Arbitrary, Clone, Debug)]
pub struct RecordSpec {
    pub shape: Shape,
    pub place: Place,
    pub usage: Use,
    pub ranged: bool,
    pub declared_roll: u8,
    pub order_roll: u8,
}

impl RecordSpec {
    pub fn normalize(&mut self) {
        if DECLARED.contains(&self.place) {
            self.place = Place::Expression;
        }
        if self.declared_roll >= 208 {
            self.place = DECLARED[self.declared_roll as usize % 4];
        }
        let ordered = matches!(self.usage, Use::SetMin | Use::InSet);
        if ordered && self.order_roll < 208 {
            self.usage = Use::Equal;
        }
    }

    pub fn shape(&self) -> String {
        format!(
            "record {:?} at {:?} used by {:?}{}",
            self.shape,
            self.place,
            self.usage,
            if self.ranged { " ranged" } else { "" }
        )
    }

    pub fn features(&self, out: &mut Features) {
        out.add("record shape", format!("{:?}", self.shape).to_lowercase());
        out.add("record place", format!("{:?}", self.place).to_lowercase());
        out.add("record use", format!("{:?}", self.usage).to_lowercase());
        out.add("record field ranged", self.ranged.to_string());
    }

    pub fn render(&self) -> Vec<(String, String)> {
        let field = if self.ranged { "0..2" } else { "Int" };
        let tree = self.shape == Shape::Tree;
        let name = if tree { "Tree" } else { "Chain" };
        let mut out: Vec<String> = Vec::new();
        out.push(if tree {
            format!("type Tree {{\n  Leaf\n  Node(v: {field}, kid: Tree)\n}}\n")
        } else {
            format!("type Chain {{\n  Chain(v: {field}, rest: Chain)\n}}\n")
        });
        out.push("state t: 0..2\n".into());
        let state_init = match (self.place, tree) {
            (Place::State, true) => "init {\n  t = 0\n  p2 = Leaf\n}\n",
            (Place::State, false) => "init {\n  t = 0\n  p2 = p2\n}\n",
            _ => "init { t = 0 }\n",
        };
        out.push(state_init.into());
        out.push("action up {\n  require t < 2\n  next { t' = t + 1 }\n}\n".into());
        out.push("step { up }\n".into());
        if tree {
            out.push(
                "fn grow(n: Int) -> Tree {\n  if n == 0 { Leaf } else { Node(v: n, kid: grow(n - 1)) }\n}\n"
                    .into(),
            );
            out.push(
                "fn top(x: Tree) -> Int {\n  case x {\n    Leaf -> 0\n    Node(v: w, ..) -> w\n  }\n}\n".into(),
            );
        } else {
            out.push("fn keep(x: Chain) -> Chain { x }\n".into());
            out.push("fn first(x: Chain) -> Int { x.v }\n".into());
        }
        out.push(match (self.place, tree) {
            (Place::Param, _) => format!("param p: {name}\n"),
            (Place::Const, true) => "const p = grow(1)\n".into(),
            (Place::Derived, true) => "derived p = grow(t)\n".into(),
            (Place::State, _) => format!("state p2: {name}\n"),
            _ => String::new(),
        });
        let invariant = if tree {
            let a = if matches!(self.place, Place::Const | Place::Derived) {
                "p"
            } else {
                "grow(t)"
            };
            let b = "grow(1)";
            match self.usage {
                Use::Equal => format!("{a} == {a}"),
                Use::NotEqual => format!("t == 1 || {a} != {b}"),
                Use::Order => format!("top({a}) <= 2"),
                Use::SetMin => format!("set.min({{{a}, {b}}}) == {a}"),
                Use::Default => format!("option.unwrap_or(Some({a}), Leaf) == {a}"),
                Use::InSet => format!("{a} in {{{a}, {b}}}"),
                Use::Field => format!("top({a}) == t || t == 0"),
            }
        } else {
            if self.usage == Use::SetMin {
                out.push("fn least(s: Set(Chain)) -> Chain { set.min(s) }\n".into());
            }
            if self.place == Place::Param {
                "first(p) >= 0".into()
            } else {
                "t >= 0".into()
            }
        };
        out.push(format!("invariant r0 {{ {invariant} }}"));
        if self.place == Place::Param {
            let value = if tree { "Leaf" } else { "p" };
            out.push(format!("scenario small {{ p = {value} }}"));
            out.push("\nspec main {\n  allow Deadlock\n  run small\n}\n".into());
        } else {
            out.push("\nspec main {\n  allow Deadlock\n}\n".into());
        }
        vec![("main.tal".into(), out.join("\n"))]
    }
}
