use super::generate::{Gen, Generator, LARGE, SIZE, int_literal, record, tuple, var_form};
use super::types::Ty;

impl Generator {
    pub(super) fn int(&mut self, depth: usize) -> Gen {
        let d = depth - 1;
        match self.rng.below(31) {
            0..=2 => {
                let (operator, form) =
                    *self
                        .rng
                        .pick(&[("+", "int.add"), ("-", "int.sub"), ("*", "int.mul")]);
                self.form(form);
                let (a, b) = (self.expr(&Ty::Int, d), self.expr(&Ty::Int, d));
                let bound = if operator == "*" {
                    a.bound.saturating_mul(b.bound)
                } else {
                    a.bound + b.bound
                };
                Gen::new(
                    format!("({} {operator} {})", a.text, b.text),
                    bound,
                    &[&a, &b],
                )
            }
            3..=6 => {
                let (spelling, form) = *self.rng.pick(&[
                    ("//", "int.div"),
                    ("%", "int.mod"),
                    ("int.div", "int.div_call"),
                    ("int.mod", "int.mod_call"),
                ]);
                self.form(form);
                let a = self.expr(&Ty::Int, d);
                let b = if self.rng.chance(7, 8) {
                    int_literal(*self.rng.pick(&[1, 2, 3, 7]))
                } else {
                    self.expr(&Ty::Int, d)
                };
                let bound = if spelling.contains("mod") || spelling == "%" {
                    b.bound
                } else {
                    a.bound
                };
                let text = if spelling.starts_with("int.") {
                    format!("{spelling}({}, {})", a.text, b.text)
                } else {
                    format!("({} {spelling} {})", a.text, b.text)
                };
                Gen::new(text, bound, &[&a, &b])
            }
            7 => {
                self.form("int.pow");
                let a = self.expr(&Ty::Int, d);
                let (b, exponent) = if self.rng.chance(7, 8) {
                    let exponent = self.rng.below(5) as u32;
                    (int_literal(exponent as i128), exponent)
                } else {
                    (self.expr(&Ty::Int, d), 64)
                };
                let bound = a.bound.max(1).checked_pow(exponent).unwrap_or(LARGE);
                Gen::new(format!("({} ^ {})", a.text, b.text), bound, &[&a, &b])
            }
            8 => {
                self.form("int.neg");
                let a = self.expr(&Ty::Int, d);
                Gen::new(format!("(-{})", a.text), a.bound, &[&a])
            }
            9 => {
                self.form("int.abs");
                let a = self.expr(&Ty::Int, d);
                Gen::new(format!("abs({})", a.text), a.bound, &[&a])
            }
            10 => {
                let (name, form) = *self.rng.pick(&[("min", "int.min"), ("max", "int.max")]);
                self.form(form);
                let (a, b) = (self.expr(&Ty::Int, d), self.expr(&Ty::Int, d));
                let bound = a.bound.max(b.bound);
                Gen::new(format!("{name}({}, {})", a.text, b.text), bound, &[&a, &b])
            }
            11 => {
                let (call, form) = *self.rng.pick(&[
                    ("set.size", "int.set_size"),
                    ("list.length", "int.list_length"),
                    ("map.size", "int.map_size"),
                ]);
                self.form(form);
                let element = self.element(0);
                let collection = match form {
                    "int.set_size" => self.expr(&Ty::set(element), d),
                    "int.list_length" => self.expr(&Ty::list(element), d),
                    _ => {
                        let key = self.key();
                        self.expr(&Ty::map(key, element), d)
                    }
                };
                Gen::new(format!("{call}({})", collection.text), SIZE, &[&collection])
            }
            12 => {
                self.form("int.pos");
                let other = self.element(0);
                let first = self.rng.chance(1, 2);
                let ty = if first {
                    Ty::pair(Ty::Int, other)
                } else {
                    Ty::pair(other, Ty::Int)
                };
                let pair = self.expr(&ty, d);
                let position = if first { 0 } else { 1 };
                Gen::new(format!("({}).{position}", pair.text), pair.bound, &[&pair])
            }
            13 => {
                self.form("int.field");
                let rec = self.expr(&Ty::Rec, d);
                Gen::new(format!("({}).b", rec.text), rec.bound, &[&rec])
            }
            14 => self.index(&Ty::Int, d, "int.index"),
            15 => self.lookup(&Ty::Int, d, "int.lookup"),
            16 => self.pick_from(&Ty::Int, d, "int.pick"),
            17 => {
                self.form("int.pick_filter");
                let set = self.expr(&Ty::set(Ty::Int), d);
                let name = self.fresh();
                self.env.push((name.clone(), Ty::Int, set.bound));
                let predicate = self.expr(&Ty::Bool, d);
                self.env.pop();
                Gen::new(
                    format!("(pick {{{name} in {} | ({})}})", set.text, predicate.text),
                    set.bound,
                    &[&set, &predicate],
                )
            }
            18 | 19 => self.extreme(&Ty::Int, d, "int"),
            20 | 21 => self.conditional(&Ty::Int, d, "int.if"),
            22 => {
                self.form("int.case");
                let color = self.expr(&Ty::Color, d);
                let arms = (0..3).map(|_| self.expr(&Ty::Int, d)).collect::<Vec<_>>();
                let bound = arms.iter().map(|arm| arm.bound).max().unwrap();
                Gen::new(
                    format!(
                        "case {} {{\n    Zed -> ({})\n    Alpha -> ({})\n    _ -> ({})\n  }}",
                        color.text, arms[0].text, arms[1].text, arms[2].text
                    ),
                    bound,
                    &[&color, &arms[0], &arms[1], &arms[2]],
                )
            }
            23 => {
                self.form("int.case_shape");
                let shape = self.expr(&Ty::Shape, d);
                let name = self.fresh();
                self.env.push((name.clone(), Ty::Int, shape.bound));
                let pin = self.expr(&Ty::Int, d);
                self.env.pop();
                let mark = self.expr(&Ty::Int, d);
                Gen::new(
                    format!(
                        "case {} {{\n    Pin(w: {name}) -> ({})\n    Mark -> ({})\n  }}",
                        shape.text, pin.text, mark.text
                    ),
                    pin.bound.max(mark.bound),
                    &[&shape, &pin, &mark],
                )
            }
            24 => {
                self.form("int.call");
                let (a, b) = (self.expr(&Ty::Int, d), self.expr(&Ty::Int, d));
                Gen::new(
                    format!("add({}, {})", a.text, b.text),
                    a.bound + b.bound,
                    &[&a, &b],
                )
            }
            25 => {
                self.form("int.sum_on");
                let key = self.key();
                let map = self.expr(&Ty::map(key, Ty::Int), d);
                Gen::new(
                    format!("map.sum_on({0}, map.keys({0}))", map.text),
                    map.bound.saturating_mul(SIZE),
                    &[&map],
                )
            }
            _ => self.literal(&Ty::Int),
        }
    }

    pub(super) fn boolean(&mut self, depth: usize) -> Gen {
        let d = depth - 1;
        let pair = |g: &mut Self, operator: &str, form: &'static str, ty: &Ty| {
            g.form(form);
            let (a, b) = (g.expr(ty, d), g.expr(ty, d));
            Gen::new(format!("({} {operator} {})", a.text, b.text), 0, &[&a, &b])
        };
        match self.rng.below(28) {
            0 => {
                self.form("bool.not");
                let a = self.expr(&Ty::Bool, d);
                Gen::new(format!("(!{})", a.text), 0, &[&a])
            }
            1..=4 => {
                let (operator, form) = *self.rng.pick(&[
                    ("&&", "bool.and"),
                    ("||", "bool.or"),
                    ("=>", "bool.implies"),
                    ("<=>", "bool.iff"),
                ]);
                pair(self, operator, form, &Ty::Bool)
            }
            5..=7 => {
                let ty = self.any_type();
                let (operator, form) = *self.rng.pick(&[("==", "bool.eq"), ("!=", "bool.ne")]);
                pair(self, operator, form, &ty)
            }
            8..=10 => self.twin_equality(),
            11 | 12 => {
                let (operator, form) = *self.rng.pick(&[
                    ("<", "bool.lt"),
                    ("<=", "bool.le"),
                    (">", "bool.gt"),
                    (">=", "bool.ge"),
                ]);
                pair(self, operator, form, &Ty::Int)
            }
            13 | 14 => {
                let element = self.element(1);
                let (operator, form) =
                    *self.rng.pick(&[("in", "bool.in"), ("notin", "bool.notin")]);
                self.form(form);
                let item = self.expr(&element, d);
                let set = self.expr(&Ty::set(element), d);
                Gen::new(
                    format!("({} {operator} {})", item.text, set.text),
                    0,
                    &[&item, &set],
                )
            }
            15 => {
                self.form("bool.in_list");
                let element = self.element(0);
                let item = self.expr(&element, d);
                let list = self.expr(&Ty::list(element), d);
                Gen::new(
                    format!("({} in {})", item.text, list.text),
                    0,
                    &[&item, &list],
                )
            }
            16 => {
                self.form("bool.in_map");
                let key = self.key();
                let value = self.element(0);
                let item = self.expr(&key, d);
                let map = self.expr(&Ty::map(key, value), d);
                Gen::new(
                    format!("({} in {})", item.text, map.text),
                    0,
                    &[&item, &map],
                )
            }
            17 => {
                let element = self.element(1);
                pair(self, "subseteq", "bool.subseteq", &Ty::set(element))
            }
            18 | 19 => {
                let (word, form, list) = *self.rng.pick(&[
                    ("all", "bool.all", false),
                    ("any", "bool.any", false),
                    ("all", "bool.all_list", true),
                ]);
                self.form(form);
                let element = self.element(1);
                let domain = if list {
                    self.expr(&Ty::list(element.clone()), d)
                } else {
                    self.expr(&Ty::set(element.clone()), d)
                };
                let name = self.fresh();
                self.env.push((name.clone(), element, domain.bound));
                let body = self.expr(&Ty::Bool, d);
                self.env.pop();
                Gen::new(
                    format!("{word} {name} in {} {{ ({}) }}", domain.text, body.text),
                    0,
                    &[&domain, &body],
                )
            }
            20 => {
                self.form("bool.is_empty");
                let element = self.element(1);
                let set = self.expr(&Ty::set(element), d);
                Gen::new(format!("set.is_empty({})", set.text), 0, &[&set])
            }
            21 => {
                self.form("bool.list_contains");
                let element = self.element(0);
                let list = self.expr(&Ty::list(element.clone()), d);
                let item = self.expr(&element, d);
                Gen::new(
                    format!("list.contains({}, {})", list.text, item.text),
                    0,
                    &[&list, &item],
                )
            }
            22 => {
                self.form("bool.is_prefix");
                let element = self.element(0);
                let (a, b) = (
                    self.expr(&Ty::list(element.clone()), d),
                    self.expr(&Ty::list(element), d),
                );
                Gen::new(
                    format!("list.is_prefix({}, {})", a.text, b.text),
                    0,
                    &[&a, &b],
                )
            }
            23 => self.conditional(&Ty::Bool, d, "bool.if"),
            24..=27 if !self.env.is_empty() => {
                let (name, ty, bound) = self.env[self.rng.below(self.env.len())].clone();
                self.form(var_form(&ty));
                self.form("bool.eq");
                let other = self.expr(&ty, d);
                let var = Gen::new(name, bound, &[]);
                Gen::new(
                    format!("({} == {})", var.text, other.text),
                    0,
                    &[&var, &other],
                )
            }
            _ => self.literal(&Ty::Bool),
        }
    }

    pub(super) fn other(&mut self, ty: &Ty, depth: usize) -> Gen {
        let d = depth - 1;
        let prefix = match ty {
            Ty::Str => "str",
            Ty::Color => "color",
            Ty::Rec => "rec",
            Ty::Shape => "shape",
            _ => "pair",
        };
        match self.rng.below(10) {
            0 | 1 => self.conditional(ty, d, form_name(prefix, "if")),
            2 => self.index(ty, d, form_name(prefix, "index")),
            3 => self.lookup(ty, d, form_name(prefix, "lookup")),
            4 if *ty != Ty::Color || self.enum_picks => {
                self.pick_from(ty, d, form_name(prefix, "pick"))
            }
            5 | 9 if ty.ordered() => self.extreme(ty, d, prefix),
            6 if *ty == Ty::Color => {
                self.form("color.field");
                let rec = self.expr(&Ty::Rec, d);
                Gen::new(format!("({}).a", rec.text), 0, &[&rec])
            }
            6 | 7 if *ty == Ty::Rec => {
                let rec = self.expr(&Ty::Rec, d);
                if self.rng.chance(1, 2) {
                    self.form("rec.copy");
                    let b = self.expr(&Ty::Int, d);
                    Gen::new(
                        format!("Rec(..{}, b: {})", rec.text, b.text),
                        b.bound.max(rec.bound),
                        &[&rec, &b],
                    )
                } else {
                    self.form("rec.make");
                    let b = self.expr(&Ty::Int, d);
                    let a = self.expr(&Ty::Color, d);
                    let swap = self.rng.chance(1, 2);
                    record(&b, &a, swap)
                }
            }
            6 | 7 if *ty == Ty::Shape => {
                self.form("shape.make");
                let w = self.expr(&Ty::Int, d);
                Gen::new(format!("Pin(w: {})", w.text), w.bound, &[&w])
            }
            6 | 7 if matches!(ty, Ty::Pair(..)) => {
                let Ty::Pair(left, right) = ty else {
                    unreachable!()
                };
                self.form("pair.make");
                let left = self.expr(left, d);
                let right = self.expr(right, d);
                tuple(&left, &right)
            }
            8 if matches!(ty, Ty::Str | Ty::Color) => {
                self.form(form_name(prefix, "pos"));
                let other = Ty::Int;
                let pair = self.expr(&Ty::pair(ty.clone(), other), d);
                Gen::new(format!("({}).0", pair.text), pair.bound, &[&pair])
            }
            _ => self.literal(ty),
        }
    }

    pub(super) fn any_type(&mut self) -> Ty {
        match self.rng.below(8) {
            0..=3 => self.scalar(),
            4 => self.pair(),
            5 => Ty::set(self.element(1)),
            6 => Ty::list(self.element(0)),
            _ => {
                let key = self.key();
                Ty::map(key, self.element(0))
            }
        }
    }
}

pub fn form_name(prefix: &str, suffix: &str) -> &'static str {
    let name = format!("{prefix}.{suffix}");
    super::FORMS
        .iter()
        .find(|form| **form == name)
        .copied()
        .unwrap_or_else(|| panic!("unknown form {name}"))
}
