use std::collections::BTreeMap;

use crate::{
    nest::{EntryInvariant, Helper, Kind, Level, NestSpec, Pos},
    nest_types::Ty,
};

fn mirror(instance: &str, path: &str) -> String {
    format!("{instance}_{}", path.replace('.', "_"))
}

struct Tower<'a> {
    spec: &'a NestSpec,
    files: Vec<(String, String)>,
    bumps: BTreeMap<usize, Vec<String>>,
}

pub fn state_count(spec: &NestSpec) -> u64 {
    let tower = Tower::new(spec);
    tower.paths(0).iter().fold(1u64, |total, (_, ty)| {
        total.saturating_mul(ty.size(spec.bound()))
    })
}

pub fn render(spec: &NestSpec) -> Vec<(String, String)> {
    let mut tower = Tower::new(spec);
    let depth = spec.depth();
    tower.leaf();
    for j in (0..depth).rev() {
        tower.wrapper(j);
    }
    tower.files.reverse();
    tower.files
}

impl<'a> Tower<'a> {
    fn new(spec: &'a NestSpec) -> Self {
        Tower {
            spec,
            files: Vec::new(),
            bumps: BTreeMap::new(),
        }
    }

    fn type_bound(&self) -> i64 {
        if self.spec.int_states() {
            0
        } else {
            self.spec.bound()
        }
    }

    fn module(&self, depth: usize) -> String {
        if depth == self.spec.depth() {
            "cell".into()
        } else if depth == 0 {
            "main".into()
        } else {
            format!("m{depth}")
        }
    }

    fn instances(&self, depth: usize) -> Vec<String> {
        let level = &self.spec.levels[depth];
        let mut base = String::from(if level.kind.indexed() { "cs" } else { "c" });
        if self.spec.distinct_names() {
            base.push_str(["_a", "_b", "_d", "_e", "_g"][depth]);
        }
        if level.two_instances {
            vec![base.clone(), format!("{base}2")]
        } else {
            vec![base]
        }
    }

    fn paths(&self, depth: usize) -> Vec<(String, Ty)> {
        if depth == self.spec.depth() {
            let mut paths = vec![("n".to_string(), Ty::Int)];
            if self.spec.leaf.second_state {
                paths.push(("f".to_string(), Ty::Bool));
            }
            return paths;
        }
        let level = &self.spec.levels[depth];
        let mut paths = vec![("y".to_string(), Ty::Int)];
        let child = self.paths(depth + 1);
        let mapped = self.mapped_paths(depth);
        for c in self.instances(depth) {
            for (p, t) in if level.kind.mapped() { &mapped } else { &child } {
                let ty = if level.kind.indexed() {
                    Ty::Map(level.idx, Box::new(t.clone()))
                } else {
                    t.clone()
                };
                let path = if level.kind.mapped() {
                    mirror(&c, p)
                } else {
                    format!("{c}.{p}")
                };
                paths.push((path, ty));
            }
        }
        paths
    }

    fn mapped_paths(&self, depth: usize) -> Vec<(String, Ty)> {
        self.paths(depth + 1)
            .into_iter()
            .filter(|(p, _)| p.matches('.').count() <= 1)
            .collect()
    }

    fn leaf(&mut self) {
        let leaf = &self.spec.leaf;
        let bound = self.spec.bound();
        let mut out: Vec<String> = Vec::new();
        if leaf.param_id {
            out.push("param id: Int\n".into());
        }
        out.push(format!("pub state n: {}", Ty::Int.text(self.type_bound())));
        if leaf.second_state {
            out.push("pub state f: Bool".into());
        }
        out.push(String::new());
        let second = if leaf.second_state {
            "  f = False\n"
        } else {
            ""
        };
        out.push(format!("init {{\n  n = 0\n{second}}}\n"));
        let condition = |k: &str| {
            let text = leaf.assert_cond.text("n", k, bound);
            if leaf.param_id {
                format!("({text}) || id > 5")
            } else {
                text
            }
        };
        let assert_line = format!("assert ok {{ {} }}", condition("k"));
        let helper_call = match leaf.helper {
            Helper::None => None,
            Helper::Literal => Some("bump(1)".to_string()),
            Helper::Binder => Some("bump(k)".to_string()),
            Helper::Expression => Some("bump(n % 2 + k - n % 2)".to_string()),
        };
        let mut body: Vec<String> = Vec::new();
        if leaf.assert_pos == Pos::Before && helper_call.is_none() {
            body.push(assert_line.clone());
        }
        body.push(format!(
            "require n < {bound} && k in {}",
            leaf.guard_domain.text()
        ));
        if leaf.assert_pos == Pos::After && helper_call.is_none() {
            body.push(assert_line);
        }
        if leaf.require_after {
            body.push("require k != 2 || n == 0".into());
        }
        if let Some(call) = &helper_call {
            body.push(call.clone());
        } else if leaf.inner_choose {
            body.push(format!(
                "choose j in {{0, 1}} {{\n    require j <= {bound}\n    next {{\n      n' = n + 1\n    }}\n  }}"
            ));
        } else if leaf.when_else {
            body.push(format!(
                "when k == 1 {{\n    next {{ n' = n + 1 }}\n  }} else {{\n    next {{ n' = {bound} }}\n  }}"
            ));
        } else {
            let flip = if leaf.second_state {
                "\n    f' = !f"
            } else {
                ""
            };
            body.push(format!("next {{\n    n' = n + 1{flip}\n  }}"));
        }
        out.push(format!(
            "pub action go(k: Int) {{\n  {}\n}}\n",
            body.join("\n  ")
        ));
        if helper_call.is_some() {
            let mut helper: Vec<String> = Vec::new();
            if leaf.assert_pos != Pos::None {
                helper.push(format!("assert ok {{ {} }}", condition("j")));
            }
            helper.push("next {\n    n' = n + 1\n  }".into());
            out.push(format!(
                "action bump(j: Int) {{\n  {}\n}}\n",
                helper.join("\n  ")
            ));
        }
        out.push(format!(
            "pub action tick {{\n  require n < {bound}\n  next {{ n' = {bound} }}\n}}\n"
        ));
        if leaf.never_called {
            out.push(
                "action unused {\n  assert never_ok { n < 0 }\n  next { n' = 0 }\n}\n".to_string(),
            );
        }
        if !leaf.no_step {
            let domain = leaf.step_domain.text(leaf.guard_domain, "n");
            let mut items = vec![format!("choose k in {domain} {{ go(k) }}"), "tick".into()];
            if leaf.stutter {
                items.push("next {}".into());
            }
            out.push(step_block(&items));
        }
        out.push(format!("invariant bounded {{ n <= {bound} }}"));
        out.push("invariant grows { n' >= n }".into());
        if leaf.low_invariant {
            out.push(format!("invariant low {{ n < {bound} }}"));
        }
        out.push("\nspec behavior {\n  allow Deadlock\n}\n".into());
        self.files.push(("cell.tal".into(), out.join("\n")));
    }

    fn wrapper(&mut self, depth: usize) {
        let spec = self.spec;
        let level = spec.levels[depth];
        let bound = spec.bound();
        let child = self.module(depth + 1);
        let child_paths = self.mapped_paths(depth);
        let child_has_id = depth + 1 == spec.depth() && spec.leaf.param_id;
        let idx = level.idx.text();
        let instances = self.instances(depth);
        let mut out = vec![
            format!("use {child}\n"),
            format!("state y: {}", Ty::Int.text(self.type_bound())),
        ];
        let mut mirrors: Vec<(String, Ty)> = Vec::new();
        if level.kind.mapped() {
            for c in &instances {
                for (p, t) in &child_paths {
                    let ty = if level.kind.indexed() {
                        Ty::Map(level.idx, Box::new(t.clone()))
                    } else {
                        t.clone()
                    };
                    mirrors.push((mirror(c, p), ty));
                }
            }
        }
        for (name, ty) in &mirrors {
            out.push(format!("state {name}: {}", ty.text(self.type_bound())));
        }
        out.push(String::new());
        let argument = match (child_has_id, level.kind.indexed()) {
            (false, _) => "",
            (true, false) => "id = 1",
            (true, true) => "id = i",
        };
        for c in &instances {
            let head = if level.kind.indexed() {
                format!("inst {c}[i in {idx}] = {child}({argument})")
            } else {
                format!("inst {c} = {child}({argument})")
            };
            if level.kind.mapped() {
                let at = if level.kind.indexed() { "[i]" } else { "" };
                let lines: Vec<String> = child_paths
                    .iter()
                    .map(|(p, t)| {
                        let from = format!("{}{at}", mirror(c, p));
                        format!("  {p} = {}", t.mapped(&from, level.function_map))
                    })
                    .collect();
                out.push(format!("{head} maps {{\n{}\n}}", lines.join("\n")));
            } else {
                out.push(head);
            }
        }
        out.push(String::new());
        let mut inits = vec!["  y = 0\n".to_string()];
        inits.extend(
            mirrors
                .iter()
                .map(|(m, t)| format!("  {m} = {}\n", t.init())),
        );
        out.push(format!("init {{\n{}}}\n", inits.concat()));
        out.push(self.go_action(depth, &level, &instances, &mirrors));
        out.push(format!(
            "pub action tick {{\n  require y < {bound}\n  next {{ y' = y + 1 }}\n}}\n"
        ));
        let mut bumps = Vec::new();
        for (n, (name, ty)) in mirrors.iter().enumerate() {
            bumps.push(format!("bump{n}"));
            out.push(bump_action(&format!("bump{n}"), name, ty, bound));
        }
        if !level.no_step {
            let domain = level.step_domain.text(level.guard_domain, "y");
            let mut items = vec![format!("choose k in {domain} {{ go(k) }}")];
            if !level.no_tick {
                items.push("tick".into());
            }
            items.extend(bumps.iter().cloned());
            if !level.kind.mapped() {
                let mut actions = vec!["tick".to_string()];
                actions.extend(self.bumps.get(&(depth + 1)).cloned().unwrap_or_default());
                for c in &instances {
                    for a in &actions {
                        items.push(if level.kind.indexed() {
                            format!("choose i in {idx} {{ {c}[i].{a} }}")
                        } else {
                            format!("{c}.{a}")
                        });
                    }
                    if c != &instances[0] {
                        items.push(if level.kind.indexed() {
                            format!("choose i in {idx} {{ choose k in 1..2 {{ {c}[i].go(k) }} }}")
                        } else {
                            format!("choose k in 1..2 {{ {c}.go(k) }}")
                        });
                    }
                }
            }
            if level.stutter {
                items.push("next {}".into());
            }
            out.push(step_block(&items));
        }
        self.bumps.insert(depth, bumps);
        if depth == 0 {
            out.extend(self.entry_tail(&level, &instances));
        } else {
            out.push(format!("invariant w{depth}_bounded {{ y <= {bound} }}"));
            out.push("\nspec behavior {\n  allow Deadlock\n}\n".into());
        }
        self.files
            .push((format!("{}.tal", self.module(depth)), out.join("\n")));
    }

    fn go_action(
        &self,
        depth: usize,
        level: &Level,
        instances: &[String],
        mirrors: &[(String, Ty)],
    ) -> String {
        let bound = self.spec.bound();
        let idx = level.idx.text();
        let assert_line = format!(
            "assert w{depth}_ok {{ {} }}",
            level.assert_cond.text("y", "k", bound)
        );
        let mut body: Vec<String> = Vec::new();
        if level.assert_pos == Pos::Before {
            body.push(assert_line.clone());
        }
        let after = level.assert_pos == Pos::After;
        let c = &instances[0];
        match level.kind {
            Kind::Plain | Kind::IndexedPlain => {
                if level.own_guard {
                    body.push(format!("require y < {bound}"));
                }
                if after {
                    body.push(assert_line);
                }
                body.push(if level.kind == Kind::Plain {
                    format!("{c}.go(k)")
                } else {
                    format!("choose i in {idx} {{ {c}[i].go(k) }}")
                });
            }
            Kind::Mapped => {
                let first = &mirrors[0].0;
                let domain = level.guard_domain.text();
                body.push(format!("require {first} < {bound} && k in {domain}"));
                if after {
                    body.push(assert_line);
                }
                body.push(format!("next {{\n    {first}' = {first} + 1\n  }}"));
            }
            Kind::IndexedMapped => {
                let first = &mirrors[0].0;
                let domain = level.guard_domain.text();
                let mut inner = vec![format!("require {first}[i] < {bound} && k in {domain}")];
                if after {
                    inner.push(assert_line);
                }
                inner.push(format!("next {{ {first}'[i] = {first}[i] + 1 }}"));
                body.push(format!(
                    "choose i in {idx} {{\n    {}\n  }}",
                    inner.join("\n    ")
                ));
            }
        }
        format!("pub action go(k: Int) {{\n  {}\n}}\n", body.join("\n  "))
    }

    fn entry_tail(&self, level: &Level, instances: &[String]) -> Vec<String> {
        let entry = &self.spec.entry;
        let bound = self.spec.bound();
        let c = &instances[0];
        let mut out = Vec::new();
        match entry.invariant {
            EntryInvariant::None => {}
            EntryInvariant::Holds => out.push(format!("invariant e_inv {{ y <= {bound} }}")),
            EntryInvariant::Fails => out.push(format!("invariant e_inv {{ y < {bound} }}")),
        }
        if entry.reads_instance {
            let path = &self.paths(1)[0].0;
            out.push(if level.kind.indexed() {
                let first = level.idx.members()[0];
                format!("invariant e_read {{ {c}[{first}].{path} <= {bound} }}")
            } else {
                format!("invariant e_read {{ {c}.{path} <= {bound} }}")
            });
        }
        if entry.temporal {
            out.push(format!(
                "temporal e_live {{ eventually {{ y == {bound} }} }}"
            ));
        }
        let mut spec = vec!["allow Deadlock".to_string()];
        if entry.fair {
            spec.push("fair tick".into());
        }
        if level.refines && level.kind == Kind::Mapped {
            spec.push(format!("refines {c}"));
        }
        if level.kind == Kind::Mapped && entry.expect_step {
            let name = if self.spec.depth() == 1 {
                "grows".to_string()
            } else {
                "w1_bounded".to_string()
            };
            spec.push(format!("expect Holds for {c}.{name}"));
        }
        let lines: Vec<String> = spec.iter().map(|s| format!("  {s}\n")).collect();
        out.push(format!("\nspec main {{\n{}}}\n", lines.concat()));
        out
    }
}

fn step_block(items: &[String]) -> String {
    let lines: String = items.iter().map(|x| format!("    {x}\n")).collect();
    format!("step {{\n  choose {{\n{lines}  }}\n}}\n")
}

fn bump_action(action: &str, name: &str, ty: &Ty, bound: i64) -> String {
    let mut sets = Vec::new();
    let mut scalar = ty;
    while let Ty::Map(idx, inner) = scalar {
        sets.push(idx.text());
        scalar = inner;
    }
    let at: String = (0..sets.len()).map(|n| format!("[i{n}]")).collect();
    let here = format!("{name}{at}");
    let mut core = match scalar {
        Ty::Int => format!("require {here} < {bound}\n  next {{ {name}'{at} = {here} + 1 }}"),
        _ => format!("next {{ {name}'{at} = !{here} }}"),
    };
    for (n, set) in sets.iter().enumerate().rev() {
        core = format!("choose i{n} in {set} {{\n  {core}\n  }}");
    }
    format!("pub action {action} {{\n  {core}\n}}\n")
}
