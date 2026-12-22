use super::generate::{COLORS, Gen, Generator, STRINGS, int_literal, string_literal};
use super::types::Ty;

impl Generator {
    pub(super) fn twin_equality(&mut self) -> Gen {
        self.form("bool.eq_twin");
        let ty = self.any_type();
        let (left, right, bound) = self.twin(&ty);
        let part = Gen::new("", bound, &[]);
        Gen::new(format!("({left} == {right})"), 0, &[&part])
    }

    fn twin(&mut self, ty: &Ty) -> (String, String, i128) {
        match ty {
            Ty::Int => {
                let value = int_literal(self.rng.below(21) as i128 - 10);
                (value.text.clone(), value.text, value.bound)
            }
            Ty::Bool => {
                let text = self.rng.pick(&["True", "False"]).to_string();
                (text.clone(), text, 0)
            }
            Ty::Str => {
                let text = string_literal(self.rng.pick(STRINGS));
                (text.clone(), text, 0)
            }
            Ty::Color => {
                let text = self.rng.pick(COLORS).to_string();
                (text.clone(), text, 0)
            }
            Ty::Rec => {
                let (b1, b2, bound) = self.twin(&Ty::Int);
                let (a1, a2, _) = self.twin(&Ty::Color);
                (
                    format!("Rec(b: {b1}, a: {a1})"),
                    format!("Rec(a: {a2}, b: {b2})"),
                    bound,
                )
            }
            Ty::Shape => {
                if self.rng.chance(1, 3) {
                    ("Mark".into(), "Mark".into(), 0)
                } else {
                    let (w1, w2, bound) = self.twin(&Ty::Int);
                    (format!("Pin(w: {w1})"), format!("Pin(w: {w2})"), bound)
                }
            }
            Ty::Pair(left, right) => {
                let (l1, l2, lb) = self.twin(left);
                let (r1, r2, rb) = self.twin(right);
                (format!("({l1}, {r1})"), format!("({l2}, {r2})"), lb.max(rb))
            }
            Ty::Set(element) if **element == Ty::Int && self.rng.chance(1, 3) => {
                let low = self.rng.below(7) as i128 - 3;
                let high = low + self.rng.below(5) as i128 - 1;
                let mut items = (low..=high)
                    .map(|value| int_literal(value).text)
                    .collect::<Vec<_>>();
                self.shuffle(&mut items);
                let range = format!("({} .. {})", int_literal(low).text, int_literal(high).text);
                (
                    range,
                    format!("{{{}}}", items.join(", ")),
                    low.abs().max(high.abs()),
                )
            }
            Ty::Set(element) => {
                let (mut left, mut right, bound) = self.twin_items(element);
                if !right.is_empty() && self.rng.chance(1, 2) {
                    let repeated = right[self.rng.below(right.len())].clone();
                    right.push(repeated);
                }
                self.shuffle(&mut right);
                if self.rng.chance(1, 2) {
                    left.reverse();
                }
                (
                    format!("{{{}}}", left.join(", ")),
                    format!("{{{}}}", right.join(", ")),
                    bound,
                )
            }
            Ty::List(element) => {
                let (left, right, bound) = self.twin_items(element);
                (
                    format!("[{}]", left.join(", ")),
                    format!("[{}]", right.join(", ")),
                    bound,
                )
            }
            Ty::Map(key, value) => {
                let mut keys: Vec<String> = Vec::new();
                for _ in 0..1 + self.rng.below(3) {
                    let candidate = self.twin(key).0;
                    if !keys.contains(&candidate) {
                        keys.push(candidate);
                    }
                }
                let mut bound = 0;
                let mut left = Vec::new();
                let mut right = Vec::new();
                for k in keys {
                    let (v1, v2, b) = self.twin(value);
                    bound = bound.max(b);
                    left.push(format!("{k}: {v1}"));
                    right.push(format!("{k}: {v2}"));
                }
                right.reverse();
                (
                    format!("{{{}}}", left.join(", ")),
                    format!("{{{}}}", right.join(", ")),
                    bound,
                )
            }
        }
    }

    fn twin_items(&mut self, element: &Ty) -> (Vec<String>, Vec<String>, i128) {
        let mut left = Vec::new();
        let mut right = Vec::new();
        let mut bound = 0;
        for _ in 0..1 + self.rng.below(3) {
            let (a, b, item) = self.twin(element);
            left.push(a);
            right.push(b);
            bound = bound.max(item);
        }
        (left, right, bound)
    }

    fn shuffle(&mut self, items: &mut [String]) {
        for index in (1..items.len()).rev() {
            let other = self.rng.below(index + 1);
            items.swap(index, other);
        }
    }
}
