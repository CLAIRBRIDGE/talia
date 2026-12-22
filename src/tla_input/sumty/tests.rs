use super::{Order, Solved, solve};
use std::{fs, path::PathBuf};

pub struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("talia-sumty-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub const ORDERS: [Order; 7] = [
    Order::Normal,
    Order::Reversed,
    Order::Shuffled(1),
    Order::Shuffled(2),
    Order::Shuffled(3),
    Order::Shuffled(4),
    Order::Shuffled(5),
];

pub fn load_model(
    name: &str,
    tla: &str,
    cfg: &str,
    types: &str,
) -> (Folder, crate::tla_input::load::Model) {
    let folder = Folder::new(name);
    let path = folder.0.join(format!("{name}.tla"));
    fs::write(&path, format!("---- MODULE {name} ----\n{tla}\n====\n")).unwrap();
    fs::write(folder.0.join(format!("{name}.cfg")), cfg).unwrap();
    if !types.is_empty() {
        fs::write(folder.0.join(format!("{name}.types")), types).unwrap();
    }
    let model = crate::tla_input::load::load(&path, &path.with_extension("cfg"))
        .unwrap_or_else(|refusal| panic!("{name} does not load: {refusal}"));
    (folder, model)
}

pub fn run(name: &str, tla: &str, cfg: &str, types: &str) -> Result<Solved, String> {
    let folder = Folder::new(name);
    let path = folder.0.join(format!("{name}.tla"));
    fs::write(&path, format!("---- MODULE {name} ----\n{tla}\n====\n")).unwrap();
    fs::write(folder.0.join(format!("{name}.cfg")), cfg).unwrap();
    if !types.is_empty() {
        fs::write(folder.0.join(format!("{name}.types")), types).unwrap();
    }
    let model = crate::tla_input::load::load(&path, &path.with_extension("cfg"))
        .unwrap_or_else(|refusal| panic!("{name} does not load: {refusal}"));
    let shown = |result: Result<Solved, crate::tla_input::Refusal>| {
        result.map_err(|refusal| {
            let file = refusal
                .place
                .file
                .rsplit('/')
                .next()
                .unwrap_or_default()
                .to_string();
            format!(
                "{file}:{}:{}: {}",
                refusal.place.line, refusal.place.col, refusal.message
            )
        })
    };
    let first = shown(solve(&model, ORDERS[0]));
    for order in &ORDERS[1..] {
        assert_eq!(
            shown(solve(&model, *order)),
            first,
            "{name}: the order {order:?} gives another result"
        );
    }
    first
}

pub fn line(tla: &str, needle: &str) -> usize {
    tla.lines()
        .position(|text| text.contains(needle))
        .unwrap_or_else(|| panic!("no line with {needle}"))
        + 2
}

pub fn conv(solved: &Solved, tla: &str, needle: &str, label: &str) -> Option<String> {
    find(&solved.convs, tla, needle, label)
}

pub fn read(solved: &Solved, tla: &str, needle: &str, label: &str) -> Option<String> {
    find(&solved.reads, tla, needle, label)
}

fn find(
    map: &std::collections::BTreeMap<String, String>,
    tla: &str,
    needle: &str,
    label: &str,
) -> Option<String> {
    let at = line(tla, needle);
    let found: Vec<&String> = map
        .iter()
        .filter(|(key, _)| {
            let (place, own) = key.split_once(' ').unwrap_or_default();
            own == label && place.split(':').nth(1).and_then(|l| l.parse().ok()) == Some(at)
        })
        .map(|(_, conv)| conv)
        .collect();
    assert!(
        found.len() <= 1,
        "two nodes {label} on line {at}: {found:?}"
    );
    found.first().map(|conv| conv.to_string())
}

const MEM: &str = r#"CONSTANTS Proc, Adr, Val, NoVal, InitMemInt
VARIABLES memInt, buf, ctl, mem
MReq == [op : {"Rd"}, adr : Adr] \cup [op : {"Wr"}, adr : Adr, val : Val]
MCInitMemInt == {<<CHOOSE p \in Proc : TRUE, NoVal>>}
MCSend(p, d, oldMemInt, newMemInt) == newMemInt = <<p, d>>
TypeInvariant == buf \in [Proc -> MReq \cup Val \cup {NoVal}]
IInit == /\ mem \in [Adr -> Val]
         /\ ctl = [p \in Proc |-> "rdy"]
         /\ buf = [p \in Proc |-> NoVal]
         /\ memInt \in InitMemInt
Req(p) == /\ ctl[p] = "rdy"
          /\ \E req \in MReq : /\ MCSend(p, req, memInt, memInt')
                               /\ buf' = [buf EXCEPT ![p] = req]
          /\ ctl' = [ctl EXCEPT ![p] = "busy"]
          /\ UNCHANGED mem
Do(p) == /\ ctl[p] = "busy"
         /\ mem' = IF buf[p].op = "Wr" THEN [mem EXCEPT ![buf[p].adr] = buf[p].val] ELSE mem
         /\ buf' = [buf EXCEPT ![p] = IF buf[p].op = "Wr" THEN NoVal ELSE mem[buf[p].adr]]
         /\ ctl' = [ctl EXCEPT ![p] = "done"]
         /\ UNCHANGED memInt
INext == \E p \in Proc : Req(p) \/ Do(p)"#;

const MEM_CFG: &str = "CONSTANTS\n  Proc = {p1}\n  Adr = {a1}\n  Val = {v1}\n  NoVal = NoVal\n  InitMemInt <- MCInitMemInt\nINIT IInit\nNEXT INext\nINVARIANT TypeInvariant\n";

const MEM_TYPES: &str = r#"type Req = Rd(adr: Adr) as "Rd" | Wr(adr: Adr, val: Val) as "Wr" by tag op
type Buf = Request(Req) | Value(Val) by kind
memInt: (Proc, Buf)
buf: Map(Proc, Buf)
MCSend(p: Proc, d: Req, oldMemInt: (Proc, Buf), newMemInt: (Proc, Buf)) -> Bool
"#;

#[test]
fn memory_fragment_is_typed_in_every_order() {
    let solved = run("Mem", MEM, MEM_CFG, MEM_TYPES).unwrap_or_else(|refusal| panic!("{refusal}"));
    let ty = |key: &str| solved.types.get(key).cloned().unwrap_or_default();
    assert_eq!(ty("var memInt"), "(Proc, Buf)");
    assert_eq!(ty("var buf"), "Map(Proc, Buf)");
    assert_eq!(ty("var mem"), "Map(Adr, Val)");
    assert_eq!(ty("var ctl"), "Map(Proc, String)");
    assert_eq!(ty("def MReq"), "Set(Req)");
    assert_eq!(
        ty("def MCInitMemInt"),
        "Set((Proc, Val))",
        "NoVal joins Val after the fixpoint"
    );
    assert!(
        solved.enums.contains(&"Val = {v1, NoVal}".to_string()),
        "{:?}",
        solved.enums
    );
    let c = |needle: &str, label: &str| conv(&solved, MEM, needle, label);
    assert_eq!(
        c("memInt \\in InitMemInt", "InitMemInt").as_deref(),
        Some("image((., Buf.Value(.)))")
    );
    assert_eq!(
        c("TypeInvariant ==", "MReq").as_deref(),
        Some("copy MReq as Set(Buf)")
    );
    assert_eq!(
        c("TypeInvariant ==", "Val").as_deref(),
        Some("image(Buf.Value(.))")
    );
    assert_eq!(c("TypeInvariant ==", "{}").as_deref(), Some("in place"));
    assert_eq!(
        c("TypeInvariant ==", "NoVal").as_deref(),
        Some("Buf.Value(.)")
    );
    let copy: Vec<&String> = solved
        .copies
        .iter()
        .filter(|(key, _)| key.starts_with("copy MReq as Set(Buf) @"))
        .map(|(_, v)| v)
        .collect();
    assert!(
        copy.contains(&&"image(Buf.Request(Req.Rd(.)))".to_string()),
        "{:?}",
        solved.copies
    );
    assert!(
        copy.contains(&&"image(Buf.Request(Req.Wr(.)))".to_string()),
        "{:?}",
        solved.copies
    );
    assert_eq!(c("MCSend(p, req, memInt, memInt')", "req"), None);
    assert_eq!(
        c("newMemInt = <<p, d>>", "<<>>").as_deref(),
        Some("in place")
    );
    assert_eq!(
        c("newMemInt = <<p, d>>", "d").as_deref(),
        Some("Buf.Request(.)")
    );
    assert_eq!(
        c("buf' = [buf EXCEPT ![p] = req]", "req").as_deref(),
        Some("Buf.Request(.)")
    );
    assert_eq!(
        c("buf = [p \\in Proc |-> NoVal]", "NoVal").as_deref(),
        Some("Buf.Value(.)")
    );
    assert_eq!(c("THEN NoVal ELSE", "IF").as_deref(), Some("in place"));
    assert_eq!(
        c("THEN NoVal ELSE", "NoVal").as_deref(),
        Some("Buf.Value(.)")
    );
    assert_eq!(
        c("THEN NoVal ELSE", "apply").as_deref(),
        Some("Buf.Value(.)")
    );
    for text in [
        "chk Buf.Request(field op of Req)",
        "chk Buf.Request(field adr of Req)",
        "chk Buf.Request(field val of Req, missing)",
    ] {
        assert!(
            solved.reads.values().any(|v| v == text),
            "{text}: {:?}",
            solved.reads
        );
    }
    assert_eq!(read(&solved, MEM, "/\\ ctl[p] = \"busy\"", "ctl"), None);
}

const DIJ: &str = r#"CONSTANTS Proc, defaultInitValue
VARIABLES b, temp
Init == /\ b = [i \in Proc |-> FALSE]
        /\ temp = [i \in Proc |-> defaultInitValue]
Li3a(self) == /\ \E k \in Proc : temp' = [temp EXCEPT ![self] = k]
              /\ UNCHANGED b
Li4a(self) == /\ temp' = [temp EXCEPT ![self] = Proc \ {self}]
              /\ UNCHANGED b
Li4b(self) == /\ b' = [b EXCEPT ![self] = b[temp[self]]]
              /\ UNCHANGED temp
Next == \E self \in Proc : Li3a(self) \/ Li4a(self) \/ Li4b(self)"#;

#[test]
fn dijkstra_key_is_a_checked_read_and_proc_keeps_its_type() {
    let cfg = "CONSTANTS\n  Proc = {p1, p2}\n  defaultInitValue = defaultInitValue\nINIT Init\nNEXT Next\n";
    let types = "type Temp = Unset as defaultInitValue | One(Proc) | Many(Set(Proc)) by kind\ntemp: Map(Proc, Temp)\n";
    let solved = run("Dij", DIJ, cfg, types).unwrap_or_else(|refusal| panic!("{refusal}"));
    assert_eq!(solved.types["var b"], "Map(Proc, Bool)");
    assert_eq!(solved.types["var temp"], "Map(Proc, Temp)");
    let c = |needle: &str, label: &str| conv(&solved, DIJ, needle, label);
    assert_eq!(
        c("b[temp[self]]", "apply").as_deref(),
        Some("chk Temp.One(.)")
    );
    assert_eq!(c("Proc \\ {self}", "\\").as_deref(), Some("Temp.Many(.)"));
    assert_eq!(c("Proc \\ {self}", "Proc"), None, "Proc keeps Set(Proc)");
    assert_eq!(c("![self] = k]", "k").as_deref(), Some("Temp.One(.)"));
    assert_eq!(
        c("|-> defaultInitValue]", "defaultInitValue").as_deref(),
        Some("Temp.Unset")
    );
}

pub const ELEV: &str = r#"EXTENDS Integers
CONSTANTS Person, Elevator, FloorCount
VARIABLES PersonState, ActiveElevatorCalls, ElevatorState
Floor == 1 .. FloorCount
Direction == {"Up", "Down"}
ElevatorCall == [floor : Floor, direction : Direction]
GetDirection[current, destination \in Floor] == IF destination > current THEN "Up" ELSE "Down"
CanServiceCall[e \in Elevator, c \in ElevatorCall] ==
    LET eState == ElevatorState[e] IN
    /\ c.floor = eState.floor
    /\ c.direction = eState.direction
CallElevator(p) ==
    LET
      pState == PersonState[p]
      call == [floor |-> pState.location, direction |-> GetDirection[pState.location, pState.destination]]
    IN
    /\ ~pState.waiting
    /\ pState.location # pState.destination
    /\ ActiveElevatorCalls' =
        IF \E e \in Elevator : CanServiceCall[e, call] /\ ElevatorState[e].doorsOpen
        THEN ActiveElevatorCalls
        ELSE ActiveElevatorCalls \cup {call}
    /\ PersonState' = [PersonState EXCEPT ![p] = [@ EXCEPT !.waiting = TRUE]]
    /\ UNCHANGED <<ElevatorState>>
Enter(e) == /\ PersonState' = [p \in Person |-> [PersonState[p] EXCEPT !.location = e]]
            /\ UNCHANGED <<ActiveElevatorCalls, ElevatorState>>
OpenDoors(e) == /\ ActiveElevatorCalls' = ActiveElevatorCalls \ {[floor |-> ElevatorState[e].floor, direction |-> "Up"]}
                /\ UNCHANGED <<PersonState, ElevatorState>>
DispatchElevator(c) ==
    /\ c \in ActiveElevatorCalls
    /\ ElevatorState' = [ElevatorState EXCEPT ![CHOOSE e \in Elevator : TRUE] = [@ EXCEPT !.floor = c.floor]]
    /\ UNCHANGED <<PersonState, ActiveElevatorCalls>>
Init ==
    /\ PersonState \in [Person -> [location : Floor, destination : Floor, waiting : {FALSE}]]
    /\ ActiveElevatorCalls = {}
    /\ ElevatorState \in [Elevator -> [floor : Floor, direction : {"Stationary"}, doorsOpen : {FALSE}]]
Next == \/ \E p \in Person : CallElevator(p)
        \/ \E e \in Elevator : Enter(e) \/ OpenDoors(e)
        \/ \E c \in ElevatorCall : DispatchElevator(c)"#;

pub const ELEV_CFG: &str =
    "CONSTANTS\n  Person = {q1}\n  Elevator = {e1}\n  FloorCount = 2\nINIT Init\nNEXT Next\n";

const ELEV_TYPES: &str = "type Location = AtFloor(Int) | InCar(Elevator) by kind\nPersonState: Map(Person, [location: Location, destination: Int, waiting: Bool])\n";

#[test]
fn elevator_fragment_narrows_at_keys_and_rebuilds_c() {
    let types =
        format!("{ELEV_TYPES}ActiveElevatorCalls: Set([floor: Location, direction: String])\n");
    let solved = run("Elev", ELEV, ELEV_CFG, &types).unwrap_or_else(|refusal| panic!("{refusal}"));
    let let_call = solved
        .types
        .iter()
        .find(|(key, _)| key.starts_with("let call "))
        .map(|(_, ty)| ty.as_str());
    assert_eq!(let_call, Some("[direction: String, floor: Location]"));
    assert_eq!(
        solved.types["var ElevatorState"],
        "Map(Elevator, [direction: String, doorsOpen: Bool, floor: Int])"
    );
    let c = |needle: &str, label: &str| conv(&solved, ELEV, needle, label);
    assert_eq!(
        c("CanServiceCall[e, call]", "call").as_deref(),
        Some("[direction: ., floor: chk Location.AtFloor(.)]")
    );
    assert_eq!(
        c("ELSE ActiveElevatorCalls \\cup {call}", "call"),
        None,
        ":99: call is the slot's type"
    );
    assert_eq!(c("call == [floor |->", "apply"), None);
    assert!(
        solved
            .convs
            .values()
            .any(|v| v == "chk Location.AtFloor(.)"),
        "the key pState.location of GetDirection: {:?}",
        solved.convs
    );
    assert_eq!(
        c("c \\in ActiveElevatorCalls", "c").as_deref(),
        Some("[direction: ., floor: Location.AtFloor(.)]")
    );
    assert_eq!(
        c("!.location = e]", "e").as_deref(),
        Some("Location.InCar(.)")
    );
    assert_eq!(
        c("ActiveElevatorCalls \\ {[floor", "record").as_deref(),
        Some("in place")
    );
    assert_eq!(
        c("ActiveElevatorCalls \\ {[floor", ".floor").as_deref(),
        Some("Location.AtFloor(.)")
    );
}

#[test]
fn elevator_without_the_annotation_of_the_calls_is_refused() {
    let refusal = run("ElevQ1", ELEV, ELEV_CFG, ELEV_TYPES).expect_err("the annotation rule");
    let expected = format!(
        "ElevQ1.tla:{}:9: the variable ActiveElevatorCalls has no annotation and holds values of two kinds; the import types such a value only by an annotation: write `ActiveElevatorCalls: Set([direction: String, floor: Location])` in the .types file of its module",
        line(ELEV, "IF \\E e \\in Elevator")
    );
    assert_eq!(refusal, expected);
}
