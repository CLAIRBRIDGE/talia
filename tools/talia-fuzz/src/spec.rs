use arbitrary::{Arbitrary, Unstructured};

use crate::{
    cover::Features, generated::rng::Rng, maps::MapsSpec, narrow::NarrowSpec, nest::NestSpec,
    nest_render, records::RecordSpec,
};

pub const SEED_BYTES: usize = 512;

#[derive(Clone, Debug)]
pub enum Family {
    Nest(NestSpec),
    Records(RecordSpec),
    Maps(MapsSpec),
    Narrow(NarrowSpec),
}

choice! {
    FamilyPick {
        Nest,
        Nest2,
        Nest3,
        Narrow,
        Maps,
        Maps2,
        Maps3,
        Records,
    }
}

#[derive(Clone, Debug)]
pub struct ModelSpec {
    pub family: Family,
}

impl<'a> Arbitrary<'a> for ModelSpec {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        let family = match FamilyPick::arbitrary(u)? {
            FamilyPick::Records => {
                let mut records = RecordSpec::arbitrary(u)?;
                records.normalize();
                Family::Records(records)
            }
            FamilyPick::Narrow => {
                let mut narrow = NarrowSpec::arbitrary(u)?;
                narrow.normalize();
                Family::Narrow(narrow)
            }
            FamilyPick::Maps | FamilyPick::Maps2 | FamilyPick::Maps3 => {
                Family::Maps(MapsSpec::arbitrary(u)?)
            }
            _ => {
                let mut nest = NestSpec::arbitrary(u)?;
                nest.normalize();
                Family::Nest(nest)
            }
        };
        Ok(ModelSpec { family })
    }
}

impl ModelSpec {
    pub fn from_bytes(bytes: &[u8]) -> ModelSpec {
        Self::read(bytes).0
    }

    pub fn read(bytes: &[u8]) -> (ModelSpec, usize) {
        let mut padded = bytes.to_vec();
        padded.resize(bytes.len().max(SEED_BYTES), 0);
        let mut input = Unstructured::new(&padded);
        let spec = ModelSpec::arbitrary(&mut input).expect("a spec reads fixed-size fields only");
        (spec, padded.len() - input.len())
    }

    pub fn files(&self) -> Vec<(String, String)> {
        match &self.family {
            Family::Nest(nest) => nest_render::render(nest),
            Family::Records(records) => records.render(),
            Family::Maps(maps) => maps.render(),
            Family::Narrow(narrow) => narrow.render(),
        }
    }

    pub fn features(&self) -> Features {
        let mut out = Features::default();
        match &self.family {
            Family::Nest(nest) => {
                out.add("family", "nested instances".into());
                nest.features(&mut out);
            }
            Family::Records(records) => {
                out.add("family", "records that contain themselves".into());
                records.features(&mut out);
            }
            Family::Maps(maps) => {
                out.add("family", "maps as state".into());
                maps.features(&mut out);
            }
            Family::Narrow(narrow) => {
                out.add("family", "module range under maps".into());
                narrow.features(&mut out);
            }
        }
        out
    }

    pub fn family_name(&self) -> &'static str {
        match &self.family {
            Family::Nest(_) => "nest",
            Family::Records(_) => "records",
            Family::Maps(_) => "maps",
            Family::Narrow(_) => "narrow",
        }
    }

    pub fn expected_range_error(&self) -> Option<bool> {
        match &self.family {
            Family::Narrow(narrow) => narrow.expected_range_error(),
            _ => None,
        }
    }

    pub fn shape(&self) -> String {
        match &self.family {
            Family::Nest(nest) => nest.shape(),
            Family::Records(records) => records.shape(),
            Family::Maps(maps) => maps.shape(),
            Family::Narrow(narrow) => narrow.shape(),
        }
    }

    pub fn length(&self) -> usize {
        match &self.family {
            Family::Nest(_) => 5,
            Family::Records(_) => 3,
            Family::Maps(_) => 5,
            Family::Narrow(_) => 6,
        }
    }
}

pub const FAMILIES: [(&str, u8); 4] = [("nest", 0), ("narrow", 3), ("maps", 4), ("records", 7)];

pub fn seeded_family_bytes(seed: u64, family: Option<u8>) -> Vec<u8> {
    let mut bytes = seeded_bytes(seed);
    if let Some(first) = family {
        bytes[0] = first;
    }
    bytes
}

pub fn seeded_bytes(seed: u64) -> Vec<u8> {
    let mut rng = Rng::new(seed);
    let mut bytes = Vec::with_capacity(SEED_BYTES);
    while bytes.len() < SEED_BYTES {
        bytes.extend(rng.next_u64().to_le_bytes());
    }
    bytes
}
