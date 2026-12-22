use std::cell::Cell;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Tag {
    Other = 0,
    Seen,
    Recent,
    Level,
    Candidates,
    Memo,
    Graph,
    Frontier,
    Worker,
    Decode,
    Sampler,
    Filter,
    Storage,
    Model,
    InitialIds,
    ActionCache,
    Renumber,
    RenumberView,
    RenumberCut,
    RenumberLabel,
    RenumberKeys,
    PendingStates,
    RenumberRest,
    EdgePush,
    EdgeFair,
    EdgeRows,
}

pub const TAGS: usize = 26;
pub const NAMES: [&str; TAGS] = [
    "other",
    "seen_table",
    "recent_table",
    "level_buffers",
    "candidates",
    "memo_validation",
    "graph_rows",
    "frontier",
    "worker_scratch",
    "decode",
    "ledger_sampler",
    "seen_filter",
    "storage_io_buffers",
    "model_and_checker",
    "initial_ids",
    "action_caches",
    "renumber_join",
    "renumber_view",
    "renumber_cut",
    "renumber_label",
    "renumber_keys",
    "pending_states",
    "renumber_rest",
    "edge_push",
    "edge_fair",
    "edge_rows",
];

impl Tag {
    pub fn from_u8(value: u8) -> Tag {
        match value {
            1 => Tag::Seen,
            2 => Tag::Recent,
            3 => Tag::Level,
            4 => Tag::Candidates,
            5 => Tag::Memo,
            6 => Tag::Graph,
            7 => Tag::Frontier,
            8 => Tag::Worker,
            9 => Tag::Decode,
            10 => Tag::Sampler,
            11 => Tag::Filter,
            12 => Tag::Storage,
            13 => Tag::Model,
            14 => Tag::InitialIds,
            15 => Tag::ActionCache,
            16 => Tag::Renumber,
            17 => Tag::RenumberView,
            18 => Tag::RenumberCut,
            19 => Tag::RenumberLabel,
            20 => Tag::RenumberKeys,
            21 => Tag::PendingStates,
            22 => Tag::RenumberRest,
            23 => Tag::EdgePush,
            24 => Tag::EdgeFair,
            25 => Tag::EdgeRows,
            _ => Tag::Other,
        }
    }
}

thread_local! {
    static TAG: Cell<u8> = const { Cell::new(0) };
    pub(super) static ROLE: Cell<u8> = const { Cell::new(0) };
}

pub struct Scope {
    previous: u8,
}

impl Scope {
    pub fn new(tag: Tag) -> Scope {
        Scope {
            previous: TAG.with(|cell| cell.replace(tag as u8)),
        }
    }
}

impl Scope {
    pub fn role(tag: Tag) -> Scope {
        ROLE.with(|cell| cell.set(tag as u8));
        Scope::new(tag)
    }
}

impl Drop for Scope {
    fn drop(&mut self) {
        TAG.with(|cell| cell.set(self.previous));
    }
}

pub(super) fn current() -> u8 {
    TAG.try_with(|cell| cell.get()).unwrap_or(0)
}
