use arbitrary::Arbitrary;

use crate::cover::Features;

choice! {
    Place {
        Number,
        MapValue,
        MapKey,
        NestedMapValue,
        RecordField,
    }
}

choice! {
    Outer {
        None,
        Plain,
        Mapped,
    }
}

choice! {
    WriteForm {
        Insert,
        Update,
        Index,
    }
}

#[derive(Arbitrary, Clone, Debug)]
pub struct NarrowSpec {
    pub place: Place,
    pub same_range: bool,
    pub stays: bool,
    pub indexed: bool,
    pub outer: Outer,
    pub function_map: bool,
    pub form: WriteForm,
    pub no_refines: bool,
}

struct Texts {
    narrow: &'static str,
    wide: &'static str,
    init: &'static str,
}

impl NarrowSpec {
    pub fn normalize(&mut self) {
        if self.place == Place::RecordField {
            self.place = Place::MapValue;
        }
        if !self.no_refines {
            self.indexed = false;
            self.outer = Outer::None;
        }
    }

    fn narrow(&self) -> bool {
        !self.same_range
    }

    fn leaves(&self) -> bool {
        !self.stays
    }

    fn function(&self) -> bool {
        self.function_map && self.place == Place::Number && !self.indexed
    }

    fn texts(&self) -> Texts {
        match self.place {
            Place::Number => Texts {
                narrow: "0..3",
                wide: "0..9",
                init: "2",
            },
            Place::MapValue => Texts {
                narrow: "Map(1..2, 0..3)",
                wide: "Map(1..2, 0..9)",
                init: "{1: 2}",
            },
            Place::MapKey => Texts {
                narrow: "Map(1..2, 0..3)",
                wide: "Map(1..9, 0..3)",
                init: "{1: 2}",
            },
            Place::NestedMapValue => Texts {
                narrow: "Map(1..2, Map(1..2, 0..3))",
                wide: "Map(1..2, Map(1..2, 0..9))",
                init: "{1: {1: 2}}",
            },
            Place::RecordField => Texts {
                narrow: "Rec",
                wide: "Wide",
                init: "(a: 2, b: True)",
            },
        }
    }

    fn write(&self, state: &str) -> (String, String) {
        let top = if self.leaves() { 5 } else { 3 };
        let insert = |key: &str, value: &str| match self.form {
            WriteForm::Insert | WriteForm::Index => {
                format!("{state}' = map.insert({state}, {key}, {value})")
            }
            WriteForm::Update => format!("{state}' = {{..{state}, {key}: {value}}}"),
        };
        match self.place {
            Place::Number => (
                format!("{state} < {top}"),
                format!("{state}' = {state} + 1"),
            ),
            Place::MapValue => {
                let next = match self.form {
                    WriteForm::Index => format!("{state}'[1] = {state}[1] + 1"),
                    _ => insert("1", &format!("{state}[1] + 1")),
                };
                (format!("{state}[1] < {top}"), next)
            }
            Place::MapKey => {
                let key = if self.leaves() { "3" } else { "2" };
                (format!("{key} notin {state}"), insert(key, "0"))
            }
            Place::NestedMapValue => (
                format!("{state}[1][1] < {top}"),
                insert("1", &format!("{{1: {state}[1][1] + 1}}")),
            ),
            Place::RecordField => (
                format!("{state}.a < {top}"),
                format!(
                    "{state}' = {}(..{state}, a: {state}.a + 1)",
                    self.record_name(state)
                ),
            ),
        }
    }

    fn record_name(&self, state: &str) -> &'static str {
        if state == "v" { "Rec" } else { "Wide" }
    }

    fn mapping(&self, from: &str) -> String {
        if self.place == Place::RecordField {
            format!("Rec(a: {from}.a, b: {from}.b)")
        } else {
            from.to_string()
        }
    }

    fn at(&self, state: &str) -> String {
        if self.indexed {
            format!("{state}[1]")
        } else {
            state.to_string()
        }
    }

    fn module(&self) -> String {
        let texts = self.texts();
        let ty = if self.narrow() {
            texts.narrow
        } else {
            texts.wide
        };
        let (ty, init) = if self.place == Place::RecordField {
            ("Rec", "Rec(a: 2, b: True)".to_string())
        } else {
            (ty, texts.init.to_string())
        };
        let record = if self.place == Place::RecordField {
            let field = if self.narrow() { "0..3" } else { "0..9" };
            format!("pub type Rec {{\n  Rec(a: {field}, b: Bool)\n}}\n\n")
        } else {
            String::new()
        };
        let (guard, next) = self.write("v");
        format!(
            "{record}pub state v: {ty}\n\ninit {{\n  v = {init}\n}}\n\npub action up {{\n  require {guard}\n  next {{\n    {next}\n  }}\n}}\n\nstep {{ up }}\n\ninvariant cell_ok {{ True }}\n\nspec behavior {{\n  allow Deadlock\n}}\n"
        )
    }

    fn holder(&self, entry: bool) -> String {
        let texts = self.texts();
        let record = self.place == Place::RecordField;
        let (wide, init) = if record {
            ("Wide".to_string(), "Wide(a: 2, b: True)".to_string())
        } else {
            (texts.wide.to_string(), texts.init.to_string())
        };
        let shift = self.function() as i64;
        let (state_ty, init, instance) = if self.indexed {
            (
                format!("Map(1..2, {wide})"),
                format!("{{1: {init}, 2: {init}}}"),
                format!(
                    "inst cs[i in 1..2] = cell() maps {{\n  v = {}\n}}",
                    self.mapping("c_v[i]")
                ),
            )
        } else if shift == 1 {
            (
                "1..10".to_string(),
                "3".to_string(),
                "inst c = cell() maps {\n  v = c_v - 1\n}".to_string(),
            )
        } else {
            (
                wide,
                init,
                format!("inst c = cell() maps {{\n  v = {}\n}}", self.mapping("c_v")),
            )
        };
        let (guard, next) = self.write(&self.at("c_v"));
        let (guard, next) = if shift == 1 {
            let top = if self.leaves() { 6 } else { 4 };
            (format!("c_v < {top}"), "c_v' = c_v + 1".to_string())
        } else if self.indexed {
            let (inner_guard, _) = self.write("c_v[1]");
            let value = match self.place {
                Place::Number => "c_v[1] + 1".to_string(),
                Place::MapValue => "{..c_v[1], 1: c_v[1][1] + 1}".to_string(),
                Place::MapKey => format!(
                    "map.insert(c_v[1], {}, 0)",
                    if self.leaves() { 3 } else { 2 }
                ),
                Place::NestedMapValue => "{..c_v[1], 1: {1: c_v[1][1][1] + 1}}".to_string(),
                Place::RecordField => "Wide(..c_v[1], a: c_v[1].a + 1)".to_string(),
            };
            (inner_guard, format!("c_v'[1] = {value}"))
        } else {
            (guard, next)
        };
        let visibility = if entry { "" } else { "pub " };
        let wide_type = if record {
            "type Wide {\n  Wide(a: 0..9, b: Bool)\n}\n\n"
        } else {
            ""
        };
        let spec = if entry { "main" } else { "behavior" };
        let refines = if self.refines() { "\n  refines c" } else { "" };
        format!(
            "use cell\n\n{wide_type}{visibility}state c_v: {state_ty}\n\n{instance}\n\ninit {{\n  c_v = {init}\n}}\n\n{visibility}action up {{\n  require {guard}\n  next {{\n    {next}\n  }}\n}}\n\nstep {{ up }}\n\ninvariant holder_ok {{ True }}\n\nspec {spec} {{\n  allow Deadlock{refines}\n}}\n"
        )
    }

    pub fn render(&self) -> Vec<(String, String)> {
        let cell = ("cell.tal".to_string(), self.module());
        match self.outer {
            Outer::None => vec![("main.tal".into(), self.holder(true)), cell],
            Outer::Plain => {
                let main = "use m1\n\ninst w = m1()\n\nstep { w.up }\n\ninvariant main_ok { True }\n\nspec main {\n  allow Deadlock\n}\n";
                vec![
                    ("main.tal".into(), main.into()),
                    ("m1.tal".into(), self.holder(false)),
                    cell,
                ]
            }
            Outer::Mapped => {
                let holder = self.holder(false);
                let state_line = holder
                    .lines()
                    .find(|l| l.starts_with("pub state c_v"))
                    .unwrap_or("");
                let ty = state_line.trim_start_matches("pub state c_v: ");
                let init_line = holder
                    .lines()
                    .find(|l| l.starts_with("  c_v = "))
                    .unwrap_or("");
                let init = init_line.trim_start_matches("  c_v = ");
                let action: String = holder
                    .split("pub action up {")
                    .nth(1)
                    .and_then(|rest| rest.split("\n}\n").next())
                    .unwrap_or("")
                    .replace("c_v", "w_c_v");
                let uses = if self.place == Place::RecordField {
                    "use m1\n\ntype Wide {\n  Wide(a: 0..9, b: Bool)\n}\n"
                } else {
                    "use m1\n"
                };
                let main = format!(
                    "{uses}\nstate w_c_v: {ty}\n\ninst w = m1() maps {{\n  c_v = w_c_v\n}}\n\ninit {{\n  w_c_v = {init}\n}}\n\naction up {{{action}\n}}\n\nstep {{ up }}\n\ninvariant main_ok {{ True }}\n\nspec main {{\n  allow Deadlock\n}}\n"
                );
                vec![("main.tal".into(), main), ("m1.tal".into(), holder), cell]
            }
        }
    }

    fn refines(&self) -> bool {
        !self.no_refines && !self.indexed && self.outer == Outer::None
    }

    pub fn expected_range_error(&self) -> Option<bool> {
        self.refines().then(|| self.narrow() && self.leaves())
    }

    pub fn shape(&self) -> String {
        format!(
            "narrow {:?} | module range {} | step {} | {}{}{} | outer {:?}",
            self.place,
            if self.narrow() {
                "narrower"
            } else {
                "the same"
            },
            if self.leaves() {
                "leaves it"
            } else {
                "stays in it"
            },
            if self.indexed {
                "indexed mapped"
            } else {
                "mapped"
            },
            if self.function() { " by function" } else { "" },
            if self.place == Place::Number {
                String::new()
            } else {
                format!(" {:?}", self.form)
            },
            self.outer
        )
    }

    pub fn features(&self, out: &mut Features) {
        out.add("narrow place", format!("{:?}", self.place).to_lowercase());
        out.add(
            "narrow module range",
            if self.narrow() {
                "narrower"
            } else {
                "the same"
            }
            .to_string(),
        );
        out.add(
            "narrow step",
            if self.leaves() {
                "leaves the range"
            } else {
                "stays in the range"
            }
            .to_string(),
        );
        out.add(
            "narrow instance",
            if self.indexed {
                "indexed mapped"
            } else {
                "mapped"
            }
            .to_string(),
        );
        out.add(
            "narrow mapping",
            if self.function() {
                "function"
            } else {
                "identity"
            }
            .to_string(),
        );
        out.add(
            "narrow outer level",
            format!("{:?}", self.outer).to_lowercase(),
        );
        out.add("narrow refines", self.refines().to_string());
        let expected = match self.expected_range_error() {
            Some(true) => "range error",
            Some(false) => "no range error",
            None => "engine agreement only",
        };
        out.add("narrow expected", expected.to_string());
    }
}
