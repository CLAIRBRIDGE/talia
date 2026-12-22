# FlashProtocol port notes

Everything is in `model.tal`. The module split of the upstream directory
(`FlashWithMutex`, `MCFlashWithMutex`, `MCFlashWithMutexLive`,
`APFlashWithMutex`) is not four files loaded with `use`: the wrappers are scenarios and specs
at the end of `model.tal` (see below).

## An enum-typed `fn` parameter in a `use`d module

A `fn` with an enum-typed (or `Set` of enum) parameter checks when its file is loaded with `use`.
`talia validate main.tal` with these two files gives "Validated 7 declarations and 2 checking jobs", and
`talia check main.tal` gives `t holds`. The port keeps its single `model.tal`:

```
// base.tal
type Color {
  Red
  Blue
}
fn g(v: Color) -> Bool { v == Red }
state x: Color
init { x = Red }
invariant t { g(x) }

// main.tal
use base *
step { next {} }
```

## Deliberate differences

| Upstream | Port | Why |
| --- | --- | --- |
| `Undefined` constant (`Undefined = Undefined` in every cfg) | `None` of `Node?`, `Data?`, `UniCmd?` | Option is the sentinel mechanism, and `Undefined \notin NODE, DATA` holds by type. The state space is the same (one-to-one). |
| `NODE`, `DATA` model values | enums `Node {N1, N2}`, `Data {D1, D2}`, params `nodes`, `data_values` | `Store(src, data)` binds `data`, so the param is renamed to avoid the clash. |
| `Dir.ShrSet`, `Dir.InvSet` as sets of nodes | `Set(Node?)` | `NI_ShWb` adds `ShWbMsg.Proc` (a `NodeU`) to `ShrSet`. `type_ok` checks that the sets are inside `Some(node)`. |
| `MemData`, `CurrData`, `PrevData` in `DATA` | `Data?` | Values copy from `CacheData`/message data, which are `DataU`. `type_ok` checks that they are defined, as `TypeOK` does. |
| `Next` | `step` plus two extra alternatives for `handle_uni(n)` and `handle_inv(n)` | `fair handle_uni` needs the step to choose the group so it can infer the node domain. The alternatives only repeat transitions of the actions already listed. |
| `INVARIANT` / `PROPERTIES` per cfg | a `check` list on each spec | `ap_spec` and `mc_spec` check the nine invariants. `fair_spec` checks the eight progress properties. |
| `APFlashWithMutex.cfg` (Apalache, bounded length 5) | exhaustive scenario `ap_flash_with_mutex`, no symmetry | Talia has no per-job bound. The unsymmetrized, unbounded space is a superset of the Apalache run. |
| `ReqSuccess` | not ported | No cfg names it, and the module states that it does not hold (lines 664-671 of `FlashWithMutex.tla`). |
| `FlashWithMutexCMP.tla` | not ported | No cfg uses it. |
| `THEOREM` lines | not ported | They are proof obligations. |
| `pendVars`, `fwdVars` groups and `UNCHANGED` | none | `next` keeps each state variable that the action does not write. |
| Fragment operators such as `PI_Local_GetX_PutX_Inv` | inline `action { ... }` alternatives under `choose`, with their upstream names in comments | An action path ends in one `next`, so shared writes are repeated or bound with `let`. |
