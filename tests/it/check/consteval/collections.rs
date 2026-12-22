use super::generate::{Gen, Generator, int_literal, join, max_bound};
use super::scalars::form_name;
use super::types::Ty;

impl Generator {
    pub(super) fn set(&mut self, element: &Ty, depth: usize) -> Gen {
        let d = depth - 1;
        let set_ty = Ty::set(element.clone());
        match self.rng.below(20) {
            0..=2 => {
                let (operator, form) = *self.rng.pick(&[
                    ("union", "set.union"),
                    ("intersect", "set.intersect"),
                    ("-", "set.diff"),
                ]);
                self.form(form);
                let (a, b) = (self.expr(&set_ty, d), self.expr(&set_ty, d));
                let bound = a.bound.max(b.bound);
                Gen::new(
                    format!("({} {operator} {})", a.text, b.text),
                    bound,
                    &[&a, &b],
                )
            }
            3 | 4 => {
                let (call, form) = *self
                    .rng
                    .pick(&[("set.insert", "set.insert"), ("set.remove", "set.remove")]);
                self.form(form);
                let set = self.expr(&set_ty, d);
                let item = self.expr(element, d);
                Gen::new(
                    format!("{call}({}, {})", set.text, item.text),
                    set.bound.max(item.bound),
                    &[&set, &item],
                )
            }
            5 | 6 => {
                let set = self.expr(&set_ty, d);
                if let Ty::Pair(left, right) = element
                    && self.rng.chance(1, 2)
                {
                    self.form("set.filter_pattern");
                    let (a, b) = (self.fresh(), self.fresh());
                    self.env.push((a.clone(), (**left).clone(), set.bound));
                    self.env.push((b.clone(), (**right).clone(), set.bound));
                    let predicate = self.expr(&Ty::Bool, d);
                    self.env.truncate(self.env.len() - 2);
                    return Gen::new(
                        format!("{{({a}, {b}) in {} | ({})}}", set.text, predicate.text),
                        set.bound,
                        &[&set, &predicate],
                    );
                }
                self.form("set.filter");
                let name = self.fresh();
                self.env.push((name.clone(), element.clone(), set.bound));
                let predicate = self.expr(&Ty::Bool, d);
                self.env.pop();
                Gen::new(
                    format!("{{{name} in {} | ({})}}", set.text, predicate.text),
                    set.bound,
                    &[&set, &predicate],
                )
            }
            7..=9 => {
                let filtered = self.rng.chance(1, 3);
                self.form(if filtered {
                    "set.image_filter"
                } else {
                    "set.image"
                });
                let source = self.element(1);
                let domain = self.expr(&Ty::set(source.clone()), d);
                let name = self.fresh();
                self.env.push((name.clone(), source, domain.bound));
                let value = self.expr(element, d);
                let predicate = filtered.then(|| self.expr(&Ty::Bool, d));
                self.env.pop();
                let tail = predicate
                    .as_ref()
                    .map(|predicate| format!(" | ({})", predicate.text))
                    .unwrap_or_default();
                let mut parts = vec![&domain, &value];
                parts.extend(predicate.as_ref());
                Gen::new(
                    format!("{{{} for {name} in {}{tail}}}", value.text, domain.text),
                    value.bound,
                    &parts,
                )
            }
            10 | 11 if *element == Ty::Int => {
                let call = self.rng.chance(1, 2);
                self.form(if call { "set.range_call" } else { "set.range" });
                let low = self.small_int(d, 12);
                let high = self.small_int(d, 12);
                let text = if call {
                    format!("set.range({}, {})", low.text, high.text)
                } else {
                    format!("({} .. {})", low.text, high.text)
                };
                Gen::new(text, low.bound.max(high.bound), &[&low, &high])
            }
            10 | 11 if *element == Ty::Color => {
                self.form("set.enum");
                Gen::new("Color", 0, &[])
            }
            12 if matches!(element, Ty::Int | Ty::Str | Ty::Color | Ty::Bool) => {
                self.form("set.keys");
                let value = self.element(0);
                let map = self.expr(&Ty::map(element.clone(), value), d);
                Gen::new(format!("map.keys({})", map.text), map.bound, &[&map])
            }
            13 => {
                self.form("set.to_set");
                let list = self.expr(&Ty::list(element.clone()), d);
                Gen::new(format!("list.to_set({})", list.text), list.bound, &[&list])
            }
            14 | 15 if matches!(element, Ty::Set(_)) => {
                let Ty::Set(inner) = element else {
                    unreachable!()
                };
                self.form("set.subsets");
                let items = self.items(inner, 0, 3);
                let refs = items.iter().collect::<Vec<_>>();
                let source = Gen::new(format!("{{{}}}", join(&items)), max_bound(&items), &refs);
                Gen::new(
                    format!("set.subsets({})", source.text),
                    source.bound,
                    &[&source],
                )
            }
            14 | 15 if matches!(element, Ty::Pair(..)) => {
                let Ty::Pair(left, right) = element else {
                    unreachable!()
                };
                self.form("set.product");
                let a_set = self.expr(&Ty::set((**left).clone()), d);
                let b_set = self.expr(&Ty::set((**right).clone()), d);
                let (a, b) = (self.fresh(), self.fresh());
                self.env.push((a.clone(), (**left).clone(), a_set.bound));
                self.env.push((b.clone(), (**right).clone(), b_set.bound));
                let predicate = self.expr(&Ty::Bool, d);
                self.env.truncate(self.env.len() - 2);
                Gen::new(
                    format!(
                        "{{{a} in {}, {b} in {} | ({})}}",
                        a_set.text, b_set.text, predicate.text
                    ),
                    a_set.bound.max(b_set.bound),
                    &[&a_set, &b_set, &predicate],
                )
            }
            16 => {
                self.form("set.empty");
                Gen::new("set.empty()", 0, &[])
            }
            _ => self.literal(&set_ty),
        }
    }

    pub(super) fn list(&mut self, element: &Ty, depth: usize) -> Gen {
        let d = depth - 1;
        let list_ty = Ty::list(element.clone());
        match self.rng.below(16) {
            0 | 1 => {
                self.form("list.concat");
                let (a, b) = (self.expr(&list_ty, d), self.expr(&list_ty, d));
                Gen::new(
                    format!("({} + {})", a.text, b.text),
                    a.bound.max(b.bound),
                    &[&a, &b],
                )
            }
            2 | 3 => {
                let rest = self.rng.chance(1, 3);
                self.form(if rest { "list.rest" } else { "list.append" });
                let list = self.expr(&list_ty, d);
                let item = self.expr(element, d);
                let appended = format!("list.append({}, {})", list.text, item.text);
                let text = if rest {
                    format!("list.rest({appended})")
                } else {
                    appended
                };
                Gen::new(text, list.bound.max(item.bound), &[&list, &item])
            }
            4 | 5 => {
                self.form("list.slice");
                let list = self.expr(&list_ty, d);
                let bound = |g: &mut Self| {
                    if g.rng.chance(3, 4) {
                        int_literal(g.rng.below(9) as i128 - 4).text
                    } else {
                        Default::default()
                    }
                };
                let (low, high) = (bound(self), bound(self));
                Gen::new(
                    format!("({})[{low}:{high}]", list.text),
                    list.bound,
                    &[&list],
                )
            }
            6 | 7 => {
                let list = self.expr(&list_ty, d);
                let name = self.fresh();
                self.form("list.filter");
                self.env.push((name.clone(), element.clone(), list.bound));
                let predicate = self.expr(&Ty::Bool, d);
                self.env.pop();
                Gen::new(
                    format!("[{name} in {} | ({})]", list.text, predicate.text),
                    list.bound,
                    &[&list, &predicate],
                )
            }
            8 | 9 => {
                self.form("list.image");
                let source = self.element(0);
                let domain = self.expr(&Ty::list(source.clone()), d);
                let name = self.fresh();
                self.env.push((name.clone(), source, domain.bound));
                let value = self.expr(element, d);
                self.env.pop();
                Gen::new(
                    format!("[{} for {name} in {}]", value.text, domain.text),
                    value.bound,
                    &[&domain, &value],
                )
            }
            10 if element.ordered() => {
                self.form("list.to_list");
                let set = self.expr(&Ty::set(element.clone()), d);
                Gen::new(format!("set.to_list({})", set.text), set.bound, &[&set])
            }
            11 => {
                self.form("list.remove_at");
                let items = self.items(element, 3, 3);
                let at = self.rng.below(3);
                let refs = items.iter().collect::<Vec<_>>();
                Gen::new(
                    format!("list.remove_at([{}], {at})", join(&items)),
                    max_bound(&items),
                    &refs,
                )
            }
            12 => {
                self.form("list.empty");
                Gen::new("list.empty()", 0, &[])
            }
            _ => self.literal(&list_ty),
        }
    }

    pub(super) fn map(&mut self, key: &Ty, value: &Ty, depth: usize) -> Gen {
        let d = depth - 1;
        let map_ty = Ty::map(key.clone(), value.clone());
        match self.rng.below(10) {
            0..=2 => self.map_literal(key, value, d),
            3 | 4 => {
                self.form("map.update");
                let map = self.expr(&map_ty, d);
                let (k, v) = (self.expr(key, d), self.expr(value, d));
                Gen::new(
                    format!("{{..{}, {}: {}}}", map.text, k.text, v.text),
                    map.bound.max(k.bound).max(v.bound),
                    &[&map, &k, &v],
                )
            }
            5 | 6 => {
                self.form("map.from_keys");
                let keys = self.expr(&Ty::set(key.clone()), d);
                let name = self.fresh();
                self.env.push((name.clone(), key.clone(), keys.bound));
                let v = self.expr(value, d);
                self.env.pop();
                Gen::new(
                    format!("{{{name} in {} |-> ({})}}", keys.text, v.text),
                    keys.bound.max(v.bound),
                    &[&keys, &v],
                )
            }
            7 => {
                self.form("map.insert");
                let map = self.expr(&map_ty, d);
                let (k, v) = (self.expr(key, d), self.expr(value, d));
                Gen::new(
                    format!("map.insert({}, {}, {})", map.text, k.text, v.text),
                    map.bound.max(k.bound).max(v.bound),
                    &[&map, &k, &v],
                )
            }
            _ => self.literal(&map_ty),
        }
    }

    pub(super) fn map_literal(&mut self, key: &Ty, value: &Ty, depth: usize) -> Gen {
        self.form("map.lit");
        let mut keys = Vec::new();
        for _ in 0..self.rng.below(4) {
            let candidate = self.literal(key);
            if keys.iter().all(|k: &Gen| k.text != candidate.text) {
                keys.push(candidate);
            }
        }
        let mut entries = keys
            .into_iter()
            .map(|k| {
                let v = self.expr(value, depth);
                (k, v)
            })
            .collect::<Vec<_>>();
        if self.repeated_keys && !entries.is_empty() && self.rng.chance(1, 4) {
            let k = entries[self.rng.below(entries.len())].0.clone();
            let k = if self.rng.chance(1, 2) {
                self.form("map.lit_dup_computed");
                Gen::new(format!("list.first([{}])", k.text), k.bound, &[&k])
            } else {
                self.form("map.lit_dup");
                k
            };
            let v = self.expr(value, depth);
            let at = self.rng.below(entries.len() + 1);
            entries.insert(at, (k, v));
        }
        if entries.is_empty() {
            return Gen::new("{:}", 0, &[]);
        }
        let text = entries
            .iter()
            .map(|(k, v)| format!("{}: {}", k.text, v.text))
            .collect::<Vec<_>>()
            .join(", ");
        let parts = entries.iter().flat_map(|(k, v)| [k, v]).collect::<Vec<_>>();
        let bound = parts.iter().map(|part| part.bound).max().unwrap_or(0);
        Gen::new(format!("{{{text}}}"), bound, &parts)
    }

    pub(super) fn conditional(&mut self, ty: &Ty, d: usize, form: &'static str) -> Gen {
        self.form(form);
        let condition = self.expr(&Ty::Bool, d);
        let (yes, no) = (self.expr(ty, d), self.expr(ty, d));
        Gen::new(
            format!(
                "if {} {{ ({}) }} else {{ ({}) }}",
                condition.text, yes.text, no.text
            ),
            yes.bound.max(no.bound),
            &[&condition, &yes, &no],
        )
    }

    pub(super) fn index(&mut self, ty: &Ty, d: usize, form: &'static str) -> Gen {
        self.form(form);
        if self.rng.chance(1, 8) {
            let list = self.expr(&Ty::list(ty.clone()), d);
            return Gen::new(format!("({})[0]", list.text), list.bound, &[&list]);
        }
        let items = (0..1 + self.rng.below(3))
            .map(|_| self.expr(ty, d))
            .collect::<Vec<_>>();
        let at = self.rng.below(items.len());
        let refs = items.iter().collect::<Vec<_>>();
        Gen::new(
            format!("[{}][{at}]", join(&items)),
            max_bound(&items),
            &refs,
        )
    }

    pub(super) fn lookup(&mut self, ty: &Ty, d: usize, form: &'static str) -> Gen {
        self.form(form);
        let key = self.key();
        let map = self.expr(&Ty::map(key.clone(), ty.clone()), d);
        let k = self.literal(&key);
        let v = self.expr(ty, d);
        Gen::new(
            format!("({{..{}, {}: {}}})[{}]", map.text, k.text, v.text, k.text),
            map.bound.max(v.bound),
            &[&map, &k, &v],
        )
    }

    pub(super) fn pick_from(&mut self, ty: &Ty, d: usize, form: &'static str) -> Gen {
        self.form(form);
        let set = self.expr(&Ty::set(ty.clone()), d);
        let item = self.expr(ty, d);
        Gen::new(
            format!("(pick set.insert({}, {}))", set.text, item.text),
            set.bound.max(item.bound),
            &[&set, &item],
        )
    }

    pub(super) fn extreme(&mut self, ty: &Ty, d: usize, prefix: &str) -> Gen {
        let (call, suffix, list) = *self.rng.pick(&[
            ("set.max", "set_max", false),
            ("set.min", "set_min", false),
            ("list.max", "list_max", true),
            ("list.min", "list_min", true),
        ]);
        self.form(form_name(prefix, suffix));
        let item = self.expr(ty, d);
        let (source, add) = if list {
            (self.expr(&Ty::list(ty.clone()), d), "list.append")
        } else {
            (self.expr(&Ty::set(ty.clone()), d), "set.insert")
        };
        Gen::new(
            format!("{call}({add}({}, {}))", source.text, item.text),
            item.bound.max(source.bound),
            &[&item, &source],
        )
    }
}
