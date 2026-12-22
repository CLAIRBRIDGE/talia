use arbitrary::Arbitrary;

use crate::cover::Features;

pub const MAX_DEPTH: usize = 5;
const STATE_CAP: u64 = 20_000;

choice! {
    Kind {
        Plain,
        Mapped,
        IndexedPlain,
        IndexedMapped,
    }
}

impl Kind {
    pub fn mapped(self) -> bool {
        matches!(self, Kind::Mapped | Kind::IndexedMapped)
    }
    pub fn indexed(self) -> bool {
        matches!(self, Kind::IndexedPlain | Kind::IndexedMapped)
    }
    fn label(self) -> &'static str {
        match self {
            Kind::Plain => "plain",
            Kind::Mapped => "mapped",
            Kind::IndexedPlain => "indexed plain",
            Kind::IndexedMapped => "indexed mapped",
        }
    }
}

choice! {
    Depth {
        D1,
        D2,
        D3,
        D4,
        D5,
    }
}

choice! {
    Idx {
        Zero,
        ZeroOne,
        OneTwo,
    }
}

impl Idx {
    pub fn text(self) -> &'static str {
        match self {
            Idx::Zero => "0..0",
            Idx::ZeroOne => "0..1",
            Idx::OneTwo => "1..2",
        }
    }
    pub fn members(self) -> Vec<i64> {
        match self {
            Idx::Zero => vec![0],
            Idx::ZeroOne => vec![0, 1],
            Idx::OneTwo => vec![1, 2],
        }
    }
}

choice! {
    Pos {
        None,
        Before,
        After,
    }
}

impl Pos {
    fn label(self) -> &'static str {
        match self {
            Pos::None => "none",
            Pos::Before => "before",
            Pos::After => "after",
        }
    }
}

choice! {
    Cond {
        ArgNotTwo,
        SumInBound,
        OneOrFirst,
        ArgSmall,
        BelowBound,
        ZeroOrNotOne,
    }
}

impl Cond {
    pub fn text(self, s: &str, k: &str, bound: i64) -> String {
        match self {
            Cond::ArgNotTwo => format!("{k} != 2"),
            Cond::SumInBound => format!("{s} + {k} <= {bound}"),
            Cond::OneOrFirst => format!("{s} != 1 || {k} == 1"),
            Cond::ArgSmall => format!("{k} < 3"),
            Cond::BelowBound => format!("{s} < {bound}"),
            Cond::ZeroOrNotOne => format!("{s} == 0 || {k} != 1"),
        }
    }
}

choice! {
    StepDomain {
        Range,
        Literal,
        One,
        FromState,
        AsGuard,
    }
}

impl StepDomain {
    pub fn text(self, guard: GuardDomain, s: &str) -> String {
        match self {
            StepDomain::Range => "1..2".into(),
            StepDomain::Literal => "{1, 2}".into(),
            StepDomain::One => "{1}".into(),
            StepDomain::FromState => format!("{{1, 1 + {s} % 2}}"),
            StepDomain::AsGuard => guard.text().into(),
        }
    }
    fn label(self) -> &'static str {
        match self {
            StepDomain::Range => "range",
            StepDomain::Literal => "set literal",
            StepDomain::One => "one value",
            StepDomain::FromState => "from state",
            StepDomain::AsGuard => "as the guard",
        }
    }
}

choice! {
    GuardDomain {
        OneTwo,
        SetOneTwo,
        OneThree,
    }
}

impl GuardDomain {
    pub fn text(self) -> &'static str {
        match self {
            GuardDomain::OneTwo => "1..2",
            GuardDomain::SetOneTwo => "{1, 2}",
            GuardDomain::OneThree => "1..3",
        }
    }
}

choice! {
    Helper {
        None,
        Literal,
        Binder,
        Expression,
    }
}

impl Helper {
    fn label(self) -> &'static str {
        match self {
            Helper::None => "none",
            Helper::Literal => "literal argument",
            Helper::Binder => "binder argument",
            Helper::Expression => "expression argument",
        }
    }
}

choice! {
    EntryInvariant {
        None,
        Holds,
        Fails,
    }
}

choice! {
    Steer {
        Free,
        AvoidA,
        AvoidB,
        AvoidC,
    }
}

#[derive(Arbitrary, Clone, Copy, Debug)]
pub struct Level {
    pub kind: Kind,
    pub function_map: bool,
    pub idx: Idx,
    pub two_instances: bool,
    pub assert_pos: Pos,
    pub assert_cond: Cond,
    pub no_step: bool,
    pub no_tick: bool,
    pub stutter: bool,
    pub step_domain: StepDomain,
    pub guard_domain: GuardDomain,
    pub own_guard: bool,
    pub refines: bool,
}

#[derive(Arbitrary, Clone, Copy, Debug)]
pub struct Leaf {
    pub assert_pos: Pos,
    pub assert_cond: Cond,
    pub require_after: bool,
    pub helper: Helper,
    pub inner_choose: bool,
    pub when_else: bool,
    pub never_called: bool,
    pub no_step: bool,
    pub step_domain: StepDomain,
    pub guard_domain: GuardDomain,
    pub stutter: bool,
    pub second_state: bool,
    pub low_invariant: bool,
    pub param_id: bool,
}

#[derive(Arbitrary, Clone, Copy, Debug)]
pub struct Entry {
    pub invariant: EntryInvariant,
    pub reads_instance: bool,
    pub temporal: bool,
    pub fair: bool,
    pub expect_step: bool,
}

#[derive(Arbitrary, Clone, Debug)]
pub struct NestSpec {
    pub depth: Depth,
    pub bound_three: bool,
    pub steer: Steer,
    pub levels: [Level; MAX_DEPTH],
    pub leaf: Leaf,
    pub entry: Entry,
}

impl NestSpec {
    pub fn depth(&self) -> usize {
        self.depth as usize + 1
    }
    pub fn bound(&self) -> i64 {
        if self.bound_three { 3 } else { 2 }
    }
    pub fn levels(&self) -> &[Level] {
        &self.levels[..self.depth()]
    }
    pub fn steered(&self) -> bool {
        self.steer != Steer::Free
    }

    pub fn normalize(&mut self) {
        if self.steered() {
            self.steer_levels();
        }
        for j in 0..MAX_DEPTH - 2 {
            let second_plain =
                !self.levels[j + 1].kind.mapped() && !self.levels[j + 2].kind.mapped();
            if self.levels[j].kind.mapped() && second_plain {
                self.levels[j + 2].kind = match self.levels[j + 2].kind {
                    Kind::IndexedPlain => Kind::IndexedMapped,
                    _ => Kind::Mapped,
                };
            }
        }
        loop {
            let depth = self.depth();
            for j in 0..depth {
                if self.levels[j].kind.mapped() {
                    if j + 1 < depth {
                        self.levels[j + 1].no_step = false;
                    } else {
                        self.leaf.no_step = false;
                    }
                }
                self.levels[j].refines &= j == 0 && self.levels[j].kind == Kind::Mapped;
            }
            self.levels[0].no_step = false;
            if crate::nest_render::state_count(self) <= STATE_CAP || !self.make_smaller() {
                break;
            }
        }
    }

    fn steer_levels(&mut self) {
        let (mut below_mapped, mut plain_above) = (false, 0);
        for level in &mut self.levels {
            if below_mapped {
                level.kind = match level.kind {
                    Kind::Plain => Kind::Mapped,
                    Kind::IndexedPlain => Kind::IndexedMapped,
                    other => other,
                };
            }
            if level.kind == Kind::IndexedMapped && plain_above >= 2 {
                level.kind = Kind::Mapped;
            }
            if level.kind.mapped() {
                below_mapped = true;
            } else {
                plain_above += 1;
            }
        }
        if let Some(deep) = (2..MAX_DEPTH).find(|j| self.levels[*j].kind.mapped()) {
            for level in &mut self.levels[deep + 1..] {
                level.kind = Kind::Mapped;
            }
        }
    }

    pub fn distinct_names(&self) -> bool {
        self.steered()
    }

    pub fn int_states(&self) -> bool {
        self.steered()
    }

    fn make_smaller(&mut self) -> bool {
        let depth = self.depth();
        if let Some(level) = self.levels[..depth].iter_mut().find(|l| l.two_instances) {
            level.two_instances = false;
        } else if let Some(level) = self.levels[..depth]
            .iter_mut()
            .find(|l| l.kind.indexed() && l.idx != Idx::Zero)
        {
            level.idx = Idx::Zero;
        } else if self.leaf.second_state {
            self.leaf.second_state = false;
        } else if self.bound_three {
            self.bound_three = false;
        } else if depth > 1 {
            self.depth = [Depth::D1, Depth::D2, Depth::D3, Depth::D4][depth - 2];
        } else {
            return false;
        }
        true
    }

    pub fn shape(&self) -> String {
        let levels: Vec<String> = self
            .levels()
            .iter()
            .map(|level| {
                format!(
                    "{}{}{}{}",
                    level.kind.label(),
                    if level.kind.mapped() && level.function_map {
                        " fn"
                    } else {
                        ""
                    },
                    if level.two_instances { " x2" } else { "" },
                    if level.no_step { " nostep" } else { "" }
                )
            })
            .collect();
        format!(
            "nest {} | leaf assert {} helper {}{} | {}",
            levels.join(" / "),
            self.leaf.assert_pos.label(),
            self.leaf.helper.label(),
            if self.leaf.no_step { " nostep" } else { "" },
            if self.steered() { "steered" } else { "free" }
        )
    }

    pub fn features(&self, out: &mut Features) {
        let leaf = &self.leaf;
        out.add("nest depth", self.depth().to_string());
        out.add("nest steered", self.steered().to_string());
        for (j, level) in self.levels().iter().enumerate() {
            let function = level.kind.mapped() && level.function_map;
            let kind = format!(
                "{}{}",
                level.kind.label(),
                if function { " by function" } else { "" }
            );
            out.add("nest level kind", kind);
            if j == 0 {
                out.add("nest top kind", level.kind.label().to_string());
            }
            out.add("nest two instances", level.two_instances.to_string());
            out.add("nest wrapper assert", level.assert_pos.label().to_string());
            out.add("nest refines", level.refines.to_string());
            if level.kind.indexed() {
                out.add("nest index set", level.idx.text().to_string());
            }
        }
        out.add("leaf assert", leaf.assert_pos.label().to_string());
        out.add("leaf helper", leaf.helper.label().to_string());
        out.add("leaf inner choose", leaf.inner_choose.to_string());
        out.add("leaf when/else", leaf.when_else.to_string());
        out.add("leaf require after", leaf.require_after.to_string());
        out.add("leaf step choose", leaf.step_domain.label().to_string());
        out.add("leaf has step", (!leaf.no_step).to_string());
        out.add("leaf param", leaf.param_id.to_string());
        out.add("entry temporal", self.entry.temporal.to_string());
        out.add("entry fair", self.entry.fair.to_string());
        out.add("entry expect", self.entry.expect_step.to_string());
    }
}
