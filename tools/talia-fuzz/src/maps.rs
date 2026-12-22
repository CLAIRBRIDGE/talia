use std::collections::{BTreeMap, BTreeSet};

use arbitrary::Arbitrary;

use crate::{
    cover::Features,
    maps_value::{KeyTy, Ty, Val, ValTy, enum_declaration},
};

choice! {
    Form {
        Insert,
        Update,
        Index,
    }
}

choice! {
    Guard {
        None,
        NotEmpty,
        Tautology,
        Member,
    }
}

choice! {
    Rare {
        No,
        Never,
        Not,
        Yes,
    }
}

impl Stage {
    fn choose(&self) -> bool {
        self.choose_roll == Rare::Yes
    }
}

choice! {
    Count {
        Two,
        Three,
        Four,
    }
}

#[derive(Arbitrary, Clone, Copy, Debug)]
pub struct MapDecl {
    pub key: KeyTy,
    pub value: ValTy,
    pub fixed: bool,
    pub filled_init: bool,
    pub init_pick: u8,
}

#[derive(Arbitrary, Clone, Copy, Debug)]
pub struct Write {
    pub second_map: bool,
    pub key_pick: u8,
    pub value_pick: u8,
    pub form: Form,
}

#[derive(Arbitrary, Clone, Copy, Debug)]
pub struct Stage {
    pub first: Write,
    pub second: Write,
    pub two_writes: bool,
    pub choose_roll: Rare,
    pub guard: Guard,
}

#[derive(Arbitrary, Clone, Copy, Debug)]
pub struct Invariant {
    pub stage_pick: u8,
    pub second_map: bool,
    pub not_equal: bool,
    pub changed: bool,
    pub change_pick: u8,
    pub with_binder: bool,
    pub negated: bool,
}

#[derive(Arbitrary, Clone, Debug)]
pub struct MapsSpec {
    pub two_maps: bool,
    pub maps: [MapDecl; 2],
    pub stage_count: Count,
    pub stages: [Stage; 4],
    pub invariant_count: Count,
    pub invariants: [Invariant; 4],
    pub lookup: bool,
    pub size: bool,
}

type Entries = BTreeMap<Val, Val>;

impl MapsSpec {
    fn map_count(&self) -> usize {
        1 + self.two_maps as usize
    }

    fn key(&self, map: usize) -> Ty {
        self.maps[map].key.ty()
    }

    fn value(&self, map: usize) -> Ty {
        self.maps[map].value.ty()
    }

    fn fixed(&self, map: usize) -> bool {
        self.maps[map].fixed && self.key(map).count() <= 6
    }

    fn stages(&self) -> &[Stage] {
        let count = self.stage_count as usize + 2;
        let stages = &self.stages[..count];
        match stages.iter().position(|s| s.choose()) {
            Some(at) => &stages[..=at],
            None => stages,
        }
    }

    fn writes(&self, stage: &Stage) -> Vec<(usize, Val, Val, Form)> {
        let mut writes = vec![stage.first];
        if stage.two_writes {
            writes.push(stage.second);
        }
        writes
            .into_iter()
            .map(|w| {
                let map = (w.second_map && self.two_maps) as usize;
                let key = self.key(map).member(w.key_pick as usize);
                (
                    map,
                    key,
                    self.value(map).value(w.value_pick as usize),
                    w.form,
                )
            })
            .collect()
    }

    fn init(&self, map: usize) -> Entries {
        let (key, value) = (self.key(map), self.value(map));
        let decl = &self.maps[map];
        let pick = decl.init_pick as usize;
        if self.fixed(map) {
            (0..key.count())
                .map(|i| (key.member(i), value.value(pick + i)))
                .collect()
        } else if decl.filled_init {
            (0..1 + pick % 3)
                .map(|i| (key.member(pick + i * 5), value.value(pick / 2 + i)))
                .collect()
        } else {
            Entries::new()
        }
    }

    fn track(&self) -> Vec<Vec<Option<Entries>>> {
        let mut now: Vec<Option<Entries>> =
            (0..self.map_count()).map(|m| Some(self.init(m))).collect();
        let mut track = vec![now.clone()];
        for stage in self.stages() {
            for (map, key, value, _) in self.writes(stage) {
                if let Some(entries) = &mut now[map] {
                    entries.insert(key, value);
                }
            }
            if stage.choose() {
                now[0] = None;
            }
            track.push(now.clone());
        }
        track
    }

    pub fn shape(&self) -> String {
        let maps: Vec<String> = (0..self.map_count())
            .map(|m| format!("Map({}, {})", self.key(m).text(), self.value(m).text()))
            .collect();
        format!(
            "maps {} | {} stages",
            maps.join(" and "),
            self.stages().len()
        )
    }

    pub fn features(&self, out: &mut Features) {
        for map in 0..self.map_count() {
            out.add(
                "map key type",
                format!("{:?}", self.maps[map].key).to_lowercase(),
            );
            out.add("map value type", self.maps[map].value.label().to_string());
            out.add("map has every key", self.fixed(map).to_string());
        }
        out.add("map states", self.map_count().to_string());
        out.add("map stages", self.stages().len().to_string());
        for stage in self.stages() {
            out.add("map stage choose", stage.choose().to_string());
            for (_, _, _, form) in self.writes(stage) {
                out.add("map write form", format!("{form:?}").to_lowercase());
            }
        }
        for invariant in &self.invariants[..self.invariant_count as usize + 2] {
            let op = if invariant.not_equal { "!=" } else { "==" };
            let literal = if invariant.changed {
                "another map"
            } else {
                "the exact map"
            };
            out.add("map compare", format!("{op} {literal}"));
        }
    }

    pub fn render(&self) -> Vec<(String, String)> {
        let stages = self.stages();
        let last = stages.len();
        let mut enums = BTreeSet::new();
        let mut record = false;
        for map in 0..self.map_count() {
            self.key(map).enums(&mut enums, &mut record);
            self.value(map).enums(&mut enums, &mut record);
        }
        let mut out: Vec<String> = enums.iter().map(|n| enum_declaration(*n)).collect();
        if record {
            out.push("type Rec {\n  Rec(a: 0..2, b: Bool)\n}\n".into());
        }
        for map in 0..self.map_count() {
            out.push(format!(
                "state m{map}: Map({}, {})",
                self.key(map).text(),
                self.value(map).text()
            ));
        }
        out.push(format!("state t: 0..{last}\n"));
        let inits: String = (0..self.map_count())
            .map(|m| format!("  m{m} = {}\n", Val::Map(self.init(m)).text()))
            .collect();
        out.push(format!("init {{\n{inits}  t = 0\n}}\n"));
        for (j, stage) in stages.iter().enumerate() {
            out.push(self.stage_action(j, stage));
        }
        let names: String = (0..last).map(|j| format!("    s{j}\n")).collect();
        out.push(format!("step {{\n  choose {{\n{names}  }}\n}}\n"));
        let track = self.track();
        for (n, invariant) in self.invariants[..self.invariant_count as usize + 2]
            .iter()
            .enumerate()
        {
            let stage = invariant.stage_pick as usize % (last + 1);
            let map = (invariant.second_map && self.two_maps) as usize;
            let Some(now) = &track[stage][map] else {
                continue;
            };
            let mut target = now.clone();
            if invariant.changed {
                let key = self.key(map).member(invariant.change_pick as usize);
                if target.remove(&key).is_none() {
                    target.insert(
                        key,
                        self.value(map).value(invariant.change_pick as usize / 3),
                    );
                }
            }
            let literal = Val::Map(target).text();
            let compare = match (invariant.negated, invariant.not_equal) {
                (false, false) => format!("m{map} == {literal}"),
                (false, true) => format!("m{map} != {literal}"),
                (true, false) => format!("!(m{map} != {literal})"),
                (true, true) => format!("!(m{map} == {literal})"),
            };
            let key = self.key(map);
            let small_key = !matches!(key, Ty::Tuple(_)) && key.count() <= 6;
            out.push(if invariant.with_binder && small_key {
                let keys: Vec<String> = (0..key.count()).map(|i| key.member(i).text()).collect();
                format!(
                    "invariant eq{n} {{ t != {stage} || any z in {{{}}} {{ z == z && {compare} }} }}",
                    keys.join(", ")
                )
            } else {
                format!("invariant eq{n} {{ t != {stage} || {compare} }}")
            });
        }
        let first = self.key(0).member(0).text();
        if self.lookup {
            out.push(format!(
                "invariant look {{ {first} notin m0 || m0[{first}] == m0[{first}] }}"
            ));
        }
        if self.size {
            out.push(format!(
                "invariant sized {{ m0.size <= {} }}",
                self.key(0).count()
            ));
        }
        out.push(format!("invariant stage_ok {{ t <= {last} }}"));
        out.push("\nspec main {\n  allow Deadlock\n}\n".into());
        vec![("main.tal".into(), out.join("\n"))]
    }

    fn stage_action(&self, j: usize, stage: &Stage) -> String {
        let empty = "{:}";
        let first = self.key(0).member(0).text();
        let guard = match stage.guard {
            Guard::NotEmpty if j > 0 => format!("t == {j} && m0 != {empty}"),
            Guard::Tautology => format!("t == {j} && (m0 == {empty} || m0 != {empty})"),
            Guard::Member => format!("t == {j} && ({first} in m0 || {first} notin m0)"),
            _ => format!("t == {j}"),
        };
        let mut lines: Vec<String> = Vec::new();
        for map in 0..self.map_count() {
            if stage.choose() && map == 0 {
                continue;
            }
            let mut expr = format!("m{map}");
            let mut by_index: Vec<(String, String)> = Vec::new();
            for (_, key, value, form) in self.writes(stage).into_iter().filter(|w| w.0 == map) {
                let (key, value) = (key.text(), value.text());
                match form {
                    Form::Insert => expr = format!("map.insert({expr}, {key}, {value})"),
                    Form::Update => expr = format!("{{..{expr}, {key}: {value}}}"),
                    Form::Index => by_index.push((key, value)),
                }
            }
            let distinct = by_index.len() < 2 || by_index[0].0 != by_index[1].0;
            if expr == format!("m{map}") && self.fixed(map) && distinct {
                lines.extend(
                    by_index
                        .iter()
                        .map(|(key, value)| format!("m{map}'[{key}] = {value}")),
                );
                continue;
            }
            for (key, value) in &by_index {
                expr = format!("map.insert({expr}, {key}, {value})");
            }
            if expr != format!("m{map}") {
                lines.push(format!("m{map}' = {expr}"));
            }
        }
        lines.push(format!("t' = {}", j + 1));
        if stage.choose() {
            let key = self.key(0);
            let keys = [
                key.member(stage.first.key_pick as usize),
                key.member(stage.second.key_pick as usize),
            ];
            let keys: BTreeSet<String> = keys.iter().map(Val::text).collect();
            let keys: Vec<String> = keys.into_iter().collect();
            let value = self.value(0).value(stage.first.value_pick as usize).text();
            lines.push(format!("m0' = map.insert(m0, x, {value})"));
            let body: String = lines.iter().map(|l| format!("      {l}\n")).collect();
            return format!(
                "action s{j} {{\n  require {guard}\n  choose x in {{{}}} {{\n    next {{\n{body}    }}\n  }}\n}}\n",
                keys.join(", ")
            );
        }
        let body: String = lines.iter().map(|l| format!("    {l}\n")).collect();
        format!("action s{j} {{\n  require {guard}\n  next {{\n{body}  }}\n}}\n")
    }
}
