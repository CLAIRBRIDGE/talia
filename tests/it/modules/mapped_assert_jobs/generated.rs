use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Level {
    Plain,
    Mapped,
    IndexedPlain,
    IndexedMapped,
}

const LEVELS: [Level; 4] = [
    Level::Plain,
    Level::Mapped,
    Level::IndexedPlain,
    Level::IndexedMapped,
];
const INSTANCES: [&str; 3] = ["a", "b", "s"];
const MODULES: [&str; 3] = ["la", "lb", "sub"];
const STATES: [&str; 3] = ["va", "vb", "v"];
const ACTIONS: [&str; 3] = ["go_a", "go_b", "go"];
const REFUSED: [&str; 8] = [
    "m_p_p", "m_p_ip", "m_ip_p", "m_ip_ip", "im_p_p", "im_p_ip", "im_ip_p", "im_ip_ip",
];

impl Level {
    fn mapped(self) -> bool {
        matches!(self, Level::Mapped | Level::IndexedMapped)
    }

    fn indexed(self) -> bool {
        matches!(self, Level::IndexedPlain | Level::IndexedMapped)
    }

    fn short(self) -> &'static str {
        match self {
            Level::Plain => "p",
            Level::Mapped => "m",
            Level::IndexedPlain => "ip",
            Level::IndexedMapped => "im",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Shape {
    levels: [Level; 3],
    calls: u8,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Rule {
    Refused,
    Job {
        property: String,
        actual: &'static str,
        fits: Option<String>,
    },
}

pub(super) fn shapes() -> Vec<Shape> {
    let mut shapes = Vec::new();
    for first in LEVELS {
        for second in LEVELS {
            for third in LEVELS {
                for calls in [1, 2] {
                    shapes.push(Shape {
                        levels: [first, second, third],
                        calls,
                    });
                }
            }
        }
    }
    shapes
}

impl Shape {
    pub(super) fn name(&self) -> String {
        format!("{}_k{}", self.levels_name(), self.calls)
    }

    fn has_mapped(&self) -> bool {
        self.levels.iter().any(|level| level.mapped())
    }

    fn level(&self, level: usize) -> Level {
        self.levels[level]
    }

    fn has_go(&self, level: usize) -> bool {
        level == 2 || (!self.level(level + 1).mapped() && self.has_go(level + 1))
    }

    fn levels_name(&self) -> String {
        self.levels.map(Level::short).join("_")
    }

    fn refused(&self) -> bool {
        REFUSED.contains(&self.levels_name().as_str())
    }

    fn writes(&self, level: usize) -> bool {
        level < 2 && !self.level(level).mapped() && self.level(level + 1).mapped()
    }

    fn forwards(&self) -> bool {
        !self.level(0).mapped() && self.writes(1)
    }

    fn path(&self, upto: usize, failing: bool) -> String {
        (0..=upto)
            .map(|level| {
                let index = if failing && self.level(level).indexed() {
                    "[1]"
                } else {
                    ""
                };
                format!("{}{index}", INSTANCES[level])
            })
            .collect::<Vec<_>>()
            .join(".")
    }

    pub(super) fn rule(&self) -> Rule {
        if self.refused() {
            return Rule::Refused;
        }
        let driver = (0..3).rev().find(|level| self.level(*level).mapped());
        let fails = self.calls == 2;
        let property = if fails {
            format!("{}.not_two", self.path(2, true))
        } else {
            format!("{}.not_two", self.path(2, false))
        };
        let fits = match driver {
            Some(driver) if fails => {
                let mut text = format!("{}.{}(2)", self.path(driver, true), ACTIONS[driver]);
                if driver < 2 && self.level(driver + 1).indexed() {
                    text.push_str(", j = 1");
                }
                Some(text)
            }
            _ => None,
        };
        Rule::Job {
            property,
            actual: if fails { "Counterexample" } else { "Holds" },
            fits,
        }
    }

    fn instance(&self, level: usize, hot: &str, source: &str) -> String {
        let own = self.level(level);
        let (name, module) = (INSTANCES[level], MODULES[level]);
        let mut text = if own.indexed() {
            format!("inst {name}[i in 0..1] = {module}(hot = {hot} && i == 1)")
        } else {
            format!("inst {name} = {module}(hot = {hot})")
        };
        if own.mapped() {
            if level < 2 && !self.level(level + 1).mapped() {
                let child = INSTANCES[level + 1];
                let value = if self.level(level + 1).indexed() {
                    format!("{{0: 0, 1: {source}}}")
                } else {
                    source.to_string()
                };
                let (own, inner) = (STATES[level], STATES[level + 1]);
                text.push_str(&format!(
                    " maps {{\n  {own} = 0\n  {child}.{inner} = {value}\n}}"
                ));
            } else {
                let own = STATES[level];
                text.push_str(&format!(" maps {{ {own} = {source} }}"));
            }
        }
        text
    }

    fn call(&self, level: usize) -> String {
        let (name, action) = (INSTANCES[level], ACTIONS[level]);
        if self.level(level).indexed() {
            format!("choose j in 0..1 {{ {name}[j].{action}(k) }}")
        } else {
            format!("{name}.{action}(k)")
        }
    }

    fn module(&self, level: usize) -> String {
        let mut text = String::new();
        if level < 2 {
            text.push_str(&format!("use {}\n\n", MODULES[level + 1]));
        }
        let (state, action) = (STATES[level], ACTIONS[level]);
        text.push_str(&format!(
            "param hot: Bool\n\npub state {state}: Int\n\ninit {{ {state} = 0 }}\n\n"
        ));
        if level < 2 {
            text.push_str(&self.instance(level + 1, "hot", state));
            text.push_str("\n\n");
        }
        let calls = self.calls;
        if self.writes(level) {
            text.push_str(&format!(
                "pub action write_{state} {{\n  require {state} == 0\n  next {{ {state}' = 1 }}\n}}\n\n"
            ));
        }
        if level == 0 && self.forwards() {
            let call = if self.level(1).indexed() {
                "choose j in 0..1 { b[j].write_vb }"
            } else {
                "b.write_vb"
            };
            text.push_str(&format!("pub action write_fwd {{\n  {call}\n}}\n\n"));
        }
        if level == 2 {
            text.push_str(
                "pub action go(k: Int) {\n  require v == 0 && k in 1..2\n  assert not_two { k != 2 || !hot }\n  next { v' = 1 }\n}\n\n",
            );
        } else if self.has_go(level) {
            let call = self.call(level + 1);
            text.push_str(&format!("pub action {action}(k: Int) {{\n  {call}\n}}\n\n"));
        }
        let own = if self.has_go(level) {
            format!("    choose k in 1..{calls} {{ {action}(k) }}\n")
        } else {
            String::new()
        };
        text.push_str(&format!(
            "step {{\n  choose {{\n{own}    next {{}}\n  }}\n}}\n"
        ));
        text
    }

    fn main(&self) -> String {
        let calls = self.calls;
        let mut text = String::new();
        text.push_str("use la\n\n");
        text.push_str("state x: Int\n\ninit { x = 0 }\n\naction up {\n  require x == 0\n  next { x' = 1 }\n}\n\n");
        text.push_str(&self.instance(0, "True", "x"));
        text.push_str("\n\n");
        let write = if self.writes(0) {
            Some("write_va")
        } else if self.forwards() {
            Some("write_fwd")
        } else {
            None
        };
        let written = write.map_or(String::new(), |action| {
            if self.level(0).indexed() {
                format!("    choose i in 0..1 {{ a[i].{action} }}\n")
            } else {
                format!("    a.{action}\n")
            }
        });
        let drive = !self.level(0).mapped() && self.has_go(0);
        let own = if drive {
            let call = if self.level(0).indexed() {
                format!("choose i in 0..1 {{ choose k in 1..{calls} {{ a[i].go_a(k) }} }}")
            } else {
                format!("choose k in 1..{calls} {{ a.go_a(k) }}")
            };
            format!("    {call}\n")
        } else {
            String::new()
        };
        text.push_str(&format!(
            "step {{\n  choose {{\n    up\n{written}{own}    next {{}}\n  }}\n}}\n\n"
        ));
        text.push_str("spec main {}\n");
        text
    }

    pub(super) fn write(&self, root: &std::path::Path) -> PathBuf {
        let folder = root.join(self.name());
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join("main.tal"), self.main()).unwrap();
        for (level, module) in MODULES.iter().enumerate() {
            std::fs::write(folder.join(format!("{module}.tal")), self.module(level)).unwrap();
        }
        std::fs::write(folder.join("rule.txt"), format!("{:?}\n", self.rule())).unwrap();
        folder
    }
}

pub(super) const APALACHE_SHORT: [&str; 4] = ["--engine", "apalache", "--length", "2"];

pub(super) const APALACHE_SAMPLE: [&str; 4] = ["p_ip_m", "m_im_p", "ip_p_im", "im_m_ip"];

pub(super) fn every_shape(_: &Shape) -> bool {
    true
}

pub(super) fn apalache_sample(shape: &Shape) -> bool {
    APALACHE_SAMPLE.contains(&shape.levels_name().as_str())
}

pub(super) fn generated_differences(engine: &[&str], select: fn(&Shape) -> bool) -> Vec<String> {
    let engine_name = engine[1];
    let bounded = matches!(engine_name, "apalache" | "symbolic");
    let root = crate::support::test_folder("mapped_assert_generated").join(engine_name);
    let shapes = shapes().into_iter().filter(select).collect::<Vec<_>>();
    let threads = if engine_name == "apalache" { 2 } else { 4 };
    let results = std::sync::Mutex::new(Vec::new());
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    let Some(shape) = shapes.get(index) else {
                        break;
                    };
                    let folder = shape.write(&root);
                    let mut arguments = engine.to_vec();
                    let timeout = if engine_name == "apalache" {
                        "120"
                    } else {
                        "60"
                    };
                    arguments.extend_from_slice(&["--memory-limit", "2048", "--timeout", timeout]);
                    let run = run_in(&folder, &arguments);
                    results.lock().unwrap().push((*shape, run));
                }
            });
        }
    });
    let mut differences = Vec::new();
    for (shape, run) in results.into_inner().unwrap() {
        let mut differ = |text: String| {
            differences.push(format!("{} on {engine_name}: {text}", shape.name()));
        };
        if run.stderr.contains("Talia fault") {
            differ(format!("a Talia fault: {}", run.stderr));
            continue;
        }
        match shape.rule() {
            Rule::Refused => {
                if run.exit != 2 || !run.jobs.is_empty() {
                    differ(format!(
                        "exit {}, expected a refusal: {}",
                        run.exit, run.stderr
                    ));
                }
            }
            Rule::Job {
                property,
                actual,
                fits,
            } => {
                let warned = !run.asserts_not_checked.is_empty();
                let no_verdict = engine_name == "apalache"
                    && matches!(run.structural.as_deref(), Some("Timeout" | "ToolError"));
                let unindexed = property.replace("[1]", "");
                let plain_assert_unindexed_on_apalache =
                    engine_name == "apalache" && !shape.has_mapped();
                let found = run.jobs.get(&property).or_else(|| {
                    (no_verdict || plain_assert_unindexed_on_apalache)
                        .then(|| run.jobs.get(&unindexed))
                        .flatten()
                });
                let Some((shown, _, shown_fits)) = found else {
                    differ(format!(
                        "jobs {:?} (warned {warned}), expected {property}: {}",
                        run.jobs.keys().collect::<Vec<_>>(),
                        run.stderr
                    ));
                    continue;
                };
                let beyond_the_tool = engine_name == "apalache"
                    && matches!(shown.as_str(), "Timeout" | "ToolError")
                    && run.structural.as_deref() == Some(shown.as_str());
                let same = shown == actual
                    || (bounded && actual == "Holds" && shown == "BoundedHolds")
                    || beyond_the_tool;
                if !same || run.jobs.len() != 1 || warned {
                    differ(format!(
                        "{property} is {shown}, expected {actual}; jobs {:?}",
                        run.jobs.keys().collect::<Vec<_>>()
                    ));
                }
                if fits.is_some() && shown_fits != &fits && !beyond_the_tool {
                    differ(format!(
                        "{property}: fits {shown_fits:?}, expected {fits:?}"
                    ));
                }
            }
        }
    }
    differences.sort();
    differences
}

#[test]
fn every_mix_of_three_levels_on_native() {
    let differences = generated_differences(&NATIVE, every_shape);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
