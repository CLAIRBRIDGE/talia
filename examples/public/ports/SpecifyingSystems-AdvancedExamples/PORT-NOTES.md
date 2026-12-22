# SpecifyingSystems-AdvancedExamples port notes

The port has two entries, because Talia allows one `init` and one `step` per loaded model:
`model.tal` (MCInnerSequential.cfg, over InnerSequential.tla) and
`mc_inner_serial.tal` (MCInnerSerial.cfg, over InnerSerial.tla). Validate each
separately. BNFGrammars, DifferentialEquations, Graphs and SerialMemory are
not ported, because no checked module EXTENDs them.

## Deliberate differences

- **RegisterInterface.tla is inlined in both entries**, not loaded with `use`.
  A function can compare a type imported from another file with its own constructors: with `lib.tal`
  holding `type Reg { R1 Done }`, `use lib *` and `fn is_done(reg: Reg) -> Bool { reg == Done }`
  `talia check` holds the invariant. The port keeps RegisterInterface inlined.
- **CONSTRAINT `Len(opQ[p]) <= MaxQLen`** (both .cfg files; MCInnerSequential.tla
  line 5, MCInnerSerial.tla line 31) is `derived constraint_ok`, named by `constraint` in each
  spec. As in TLC, a state with an over-long queue is checked but not expanded.
- **Model values**: `Reg = {r1}` is `regs = {R1}`, with `Done` a constructor of
  the same enum `Reg` that is not in `regs` (`Done == CHOOSE v : v \notin Reg`).
  In Serial `InitWr` is a constructor of `Source`, and a missing `source` field
  of an opVal record is `NoSource`. `RdRequest`, `WrRequest`, `FreeRegValue`,
  `Request` and `RegValue` are one record `RegValue` with `op` in `Rd, Wr, Free`.
  `request_ok` and the invariants restrict `op` where the TLA+ sets do.
  The model values have no `symmetric` clause because the .cfg has no SYMMETRY.
- **Indices**: sequences are lists, so `opQ[p][i]` is `op_q[proc][i - 1]`. Serial's
  operation identifiers `[proc, idx]` keep the one-based `idx` as a pair
  `(proc, idx)` so that `MCNat == 0 .. MaxQLen` is unchanged (`nat`).
- **Initial states**: `regFile \in [Proc -> [Reg -> FreeRegValue]]` and
  `mem \in [Adr -> Val]` are `choose` over the functions built by the recursive
  `proc_maps`, `reg_maps` and `adr_maps`. They are three copies of one function
  because the port keeps three concrete copies (a generic version checks, see below).
- **CHOOSE**: `CHOOSE i \in DOMAIN opQ[proc] : opQ[proc][i].reg = reg` is `pick`
  over the zero-based positions. `MCInitMem` is `{adr in adrs |-> pick vals}`.
- **Fairness**: `WF(RespondToRd \/ RespondToWr)` per (proc, reg) is the group
  `respond` under `fair respond`. `WF(RemoveOp(proc))` is `fair remove_op`. The
  step runs it only through `internal(proc)`, which adds the Rd guard, as
  `Internal` does. The Serial fairness over pairs `oi # oj` in
  `[proc : Proc, idx : Nat]` is `fair order_pair`, an action that is
  `Internal` restricted to orders containing the pair. The step also offers it,
  which adds no behavior, because `internal` already allows those orders.
- **Serial `goodSource`** is `{InitWr}` plus the write ids `good_source_writes`.
  In `Serializable` the quantifier over `goodSource(oi)` ranges only over the write
  ids because `<<InitWr, oi>> \in R` is false for the model value `InitWr`.
  `(source # InitWr) => <<source, oj>> \in R` is
  `all FromOp(id: src) in {entry.source} { (src, oj) in total }`.
- **`THEOREM`, `SerialMemory` and the `Spec` formulas** are not ported. The
  spec's `fair` clauses replace the fairness part of `Spec`.
- The manifest records 3528 distinct states for MCInnerSequential and none for
  MCInnerSerial. The native run of `model.tal` gives 3,528 states, as the manifest does, and the native run of `mc_inner_serial.tal` gives 195 states.

## Shapes that check

1. An imported enum in a function signature (above) checks.
2. A generic function that updates a map validates and checks:

   ```
   fn all_maps(keys: Set(k), values: Set(v)) -> Set(Map(k, v))
     decreases set.size(keys)
   {
     if keys == {} { {{:}} } else {
       let key  = pick keys
       let rest = all_maps(keys - {key}, values)
       {{..partial, key: value} for partial in rest, value in values}
     }
   }
   const maps = all_maps({1, 2}, {True, False})
   ```

   `talia validate` gives "Validated 7 declarations and 2 checking jobs", and `set.size(maps) == 4` holds.
