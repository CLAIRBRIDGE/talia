use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strength {
    Weak,
    Strong,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Domain {
    None,
    Equal,
    Larger,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Frame {
    All,
    OnChanged,
    OnOneBranch,
    OnKept,
    NoChangeBranch,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Guard {
    Inner,
    Inline,
    Path,
    NestedOuter,
    NestedInner,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Second {
    None,
    SameEffect,
    OtherValue,
    GuardedOff,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    Plain,
    Refines,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Run {
    Takes,
    NeverEnabled,
    KeepsEnabled,
    Toggles,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Case {
    pub strength: Strength,
    pub domain: Domain,
    pub frame: Frame,
    pub guard: Guard,
    pub second: Second,
    pub shape: Shape,
    pub run: Run,
}

pub fn all_cases() -> Vec<Case> {
    let mut cases = Vec::new();
    for strength in [Strength::Weak, Strength::Strong] {
        for domain in [Domain::None, Domain::Equal, Domain::Larger] {
            for frame in [
                Frame::All,
                Frame::OnChanged,
                Frame::OnOneBranch,
                Frame::OnKept,
                Frame::NoChangeBranch,
            ] {
                for guard in [
                    Guard::Inner,
                    Guard::Inline,
                    Guard::Path,
                    Guard::NestedOuter,
                    Guard::NestedInner,
                ] {
                    for second in [
                        Second::None,
                        Second::SameEffect,
                        Second::OtherValue,
                        Second::GuardedOff,
                    ] {
                        for shape in [Shape::Plain, Shape::Refines] {
                            for run in [
                                Run::Takes,
                                Run::NeverEnabled,
                                Run::KeepsEnabled,
                                Run::Toggles,
                            ] {
                                cases.push(Case {
                                    strength,
                                    domain,
                                    frame,
                                    guard,
                                    second,
                                    shape,
                                    run,
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    cases
}

impl Case {
    pub fn is_fast(&self) -> bool {
        let away = [
            self.domain != Domain::None,
            self.frame != Frame::All,
            self.guard != Guard::Path,
            self.second != Second::None,
        ];
        away.iter().filter(|away| **away).count() <= 1
            && self.frame != Frame::OnChanged
            && self.guard != Guard::NestedOuter
    }

    pub fn name(&self) -> String {
        format!(
            "{:?}-dom{:?}-frame{:?}-guard{:?}-second{:?}-{:?}-{:?}",
            self.strength, self.domain, self.frame, self.guard, self.second, self.shape, self.run
        )
    }

    fn parameter(&self) -> (&'static str, &'static str) {
        if self.domain == Domain::None {
            ("", "")
        } else {
            ("(k: Int)", "(k)")
        }
    }

    fn at(&self, name: &str) -> String {
        if self.domain == Domain::None {
            name.to_string()
        } else {
            format!("{name}[k]")
        }
    }

    fn known(&self) -> u32 {
        if self.domain == Domain::Larger { 3 } else { 2 }
    }

    fn starts_enabled(&self) -> bool {
        matches!(self.run, Run::Takes | Run::KeepsEnabled)
    }

    fn body(&self) -> String {
        let (v, v_next) = (self.at("v"), format!("{}'{}", "v", self.index()));
        match self.frame {
            Frame::All | Frame::OnChanged => format!("  next {{ {v_next} = 1 - {v} }}\n"),
            Frame::OnOneBranch => format!(
                "  choose {{\n    next {{ {v_next} = 1 - {v} }}\n    next {{\n      {v_next} = 1 - {v}\n      z' = 1 - z\n    }}\n  }}\n"
            ),
            Frame::OnKept => format!("  next {{\n    {v_next} = 1 - {v}\n    z' = z\n  }}\n"),
            Frame::NoChangeBranch => format!(
                "  choose {{\n    next {{ {v_next} = {v} }}\n    next {{ {v_next} = 1 - {v} }}\n  }}\n"
            ),
        }
    }

    fn index(&self) -> &'static str {
        if self.domain == Domain::None {
            ""
        } else {
            "[k]"
        }
    }

    fn path(&self, public: &str) -> (String, String) {
        let (mut actions, selection) = self.path_to_target(public);
        let (declared, passed) = self.parameter();
        let (v, v_next) = (self.at("v"), format!("v'{}", self.index()));
        let write = match self.second {
            Second::None => return (actions, selection),
            Second::SameEffect | Second::GuardedOff => format!("{v_next} = 1 - {v}"),
            Second::OtherValue => format!("{v_next} = 0"),
        };
        let _ = write!(
            actions,
            "{public}action second{declared} {{\n  require s\n  next {{ {write} }}\n}}\n"
        );
        (
            actions,
            format!("choose {{\n      {selection}\n      second{passed}\n    }}"),
        )
    }

    fn path_to_target(&self, public: &str) -> (String, String) {
        let (declared, passed) = self.parameter();
        let target = format!(
            "{public}action t{declared} {{\n{}{}}}\n",
            if self.guard == Guard::Inner {
                "  require g\n"
            } else {
                ""
            },
            self.body()
        );
        let wrap = |name: &str, guard: &str, inner: &str| {
            format!(
                "{public}action {name}{declared} {{\n  require {guard}\n  {inner}{passed}\n}}\n"
            )
        };
        match self.guard {
            Guard::Inner => (target, format!("t{passed}")),
            Guard::Inline => (
                target,
                format!("action {{\n      require g\n      t{passed}\n    }}"),
            ),
            Guard::Path => (target + &wrap("gated", "g", "t"), format!("gated{passed}")),
            Guard::NestedOuter => (
                target + &wrap("mid", "h", "t") + &wrap("outer", "g", "mid"),
                format!("outer{passed}"),
            ),
            Guard::NestedInner => (
                target + &wrap("mid", "g", "t") + &wrap("outer", "h", "mid"),
                format!("outer{passed}"),
            ),
        }
    }

    fn state_block(&self, prefix: &str, param: Option<&str>) -> String {
        let v = if self.domain == Domain::None {
            format!("state {prefix}v: Int\n")
        } else {
            match param {
                Some(name) => format!("state {prefix}v[1..{name}]: Int\n"),
                None => format!("state {prefix}v[1..{}]: Int\n", self.known()),
            }
        };
        let s = if self.second == Second::None {
            String::new()
        } else {
            format!("state {prefix}s: Bool\n")
        };
        format!("{v}state {prefix}z: Int\nstate {prefix}g: Bool\nstate {prefix}h: Bool\n{s}")
    }

    fn init_block(&self, prefix: &str, param: Option<&str>) -> String {
        let v = if self.domain == Domain::None {
            format!("  {prefix}v = 0\n")
        } else {
            let last = param.map_or(self.known().to_string(), str::to_string);
            format!("  {prefix}v = {{k in 1..{last} |-> 0}}\n")
        };
        let g = if self.starts_enabled() {
            "True"
        } else {
            "False"
        };
        let s = match self.second {
            Second::None => String::new(),
            Second::GuardedOff => format!("  {prefix}s = False\n"),
            Second::SameEffect | Second::OtherValue => format!("  {prefix}s = True\n"),
        };
        format!("{v}  {prefix}z = 0\n  {prefix}g = {g}\n  {prefix}h = True\n{s}")
    }

    fn fair_clauses(&self) -> String {
        let word = if self.strength == Strength::Strong {
            "strong fair"
        } else {
            "fair"
        };
        let on = match self.frame {
            Frame::All | Frame::NoChangeBranch => "",
            Frame::OnChanged => " on (v)",
            Frame::OnOneBranch | Frame::OnKept => " on (z)",
        };
        format!("  {word} t{on}\n")
    }

    fn selection(&self, selection: &str) -> String {
        match self.domain {
            Domain::None => selection.to_string(),
            Domain::Equal => format!("choose k in 1..2 {{ {selection} }}"),
            Domain::Larger if self.shape == Shape::Plain => {
                format!("choose k in 1..3 {{\n      require k < 3\n      {selection}\n    }}")
            }
            Domain::Larger => format!("choose k in 1..2 {{ {selection} }}"),
        }
    }

    pub fn sources(&self) -> Vec<(&'static str, String)> {
        match self.shape {
            Shape::Plain => vec![("model.tal", self.plain_model())],
            Shape::Refines => vec![
                ("abs.tal", self.abstract_module()),
                ("model.tal", self.concrete_model()),
            ],
        }
    }

    fn plain_model(&self) -> String {
        let (actions, selection) = self.path("");
        let selection = self.selection(&selection);
        let mut text = self.state_block("", None);
        let _ = writeln!(text, "state c: Int\n");
        let _ = write!(
            text,
            "init {{\n{}  c = 0\n}}\n\n",
            self.init_block("", None)
        );
        text += &actions;
        let (other, step) = match self.run {
            Run::Takes => (None, format!("step {{ {selection} }}\n")),
            Run::NeverEnabled | Run::KeepsEnabled => (
                Some(("spin", "c' = 1 - c")),
                format!("step {{\n  choose {{\n    {selection}\n    spin\n  }}\n}}\n"),
            ),
            Run::Toggles => (
                Some(("flip", "g' = !g")),
                format!("step {{\n  choose {{\n    {selection}\n    flip\n  }}\n}}\n"),
            ),
        };
        let mut other_fair = String::new();
        if let Some((name, write)) = other {
            let _ = writeln!(text, "action {name} {{ next {{ {write} }} }}\n");
            let _ = writeln!(other_fair, "  fair {name}");
        }
        text += &step;
        let target = if self.domain == Domain::None {
            "v"
        } else {
            "v[1]"
        };
        let _ = write!(
            text,
            "\ntemporal reaches {{ eventually {{ {target} == 1 }} }}\n\nspec main {{\n{}{other_fair}}}\n",
            self.fair_clauses()
        );
        text
    }

    fn abstract_module(&self) -> String {
        let (actions, selection) = self.path("pub ");
        let selection = self.selection_abstract(&selection);
        let param = (self.domain != Domain::None).then_some("n");
        let mut text = String::new();
        if param.is_some() {
            text += "param n: Int\n\n";
        }
        text += &self.state_block("", param);
        let _ = write!(text, "\ninit {{\n{}}}\n\n", self.init_block("", param));
        text += &actions;
        text += "pub action flip { next { g' = !g } }\n\n";
        let _ = write!(
            text,
            "step {{\n  choose {{\n    {selection}\n    flip\n  }}\n}}\n\nspec main {{\n{}}}\n",
            self.fair_clauses()
        );
        text
    }

    fn selection_abstract(&self, selection: &str) -> String {
        if self.domain == Domain::None {
            selection.to_string()
        } else {
            format!("choose k in 1..n {{ {selection} }}")
        }
    }

    fn concrete_model(&self) -> String {
        let param = (self.domain != Domain::None).then_some("n");
        let mut text = String::from("use abs\n\n");
        if param.is_some() {
            text += "param n: Int\n\n";
        }
        text += &self.state_block("a_", param);
        text += "state c: Int\n\n";
        let _ = write!(
            text,
            "inst a = abs({}) maps {{\n  v = a_v\n  z = a_z\n  g = a_g\n  h = a_h\n{}}}\n\n",
            if param.is_some() { "n = n" } else { "" },
            if self.second == Second::None {
                ""
            } else {
                "  s = a_s\n"
            }
        );
        let _ = write!(
            text,
            "init {{\n{}  c = 0\n}}\n\n",
            self.init_block("a_", param)
        );
        let (declared, passed) = self.parameter();
        let (action, selection, fair) = match self.run {
            Run::Takes => (
                format!(
                    "action move{declared} {{ next {{ a_v'{i} = 1 - a_v{i} }} }}\n",
                    i = self.index()
                ),
                self.selection(&format!("move{passed}")),
                "move",
            ),
            Run::NeverEnabled | Run::KeepsEnabled => (
                "action spin { next { c' = 1 - c } }\n".to_string(),
                "spin".to_string(),
                "spin",
            ),
            Run::Toggles => (
                "action flip_g { next { a_g' = !a_g } }\n".to_string(),
                "flip_g".to_string(),
                "flip_g",
            ),
        };
        let _ = write!(text, "{action}\nstep {{ {selection} }}\n\n");
        let scenario = if param.is_some() {
            let _ = writeln!(text, "scenario s {{ n = {} }}\n", self.known());
            "  run s\n"
        } else {
            ""
        };
        let _ = write!(
            text,
            "spec main {{\n  fair {fair}\n  refines a\n{scenario}}}\n"
        );
        text
    }
}

pub struct Model {
    pub name: String,
    pub sources: Vec<(&'static str, String)>,
    pub expected: &'static str,
}

mod listed;
mod symmetry;
mod tool_tlc;
