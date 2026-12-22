import Talia.Ref.Temporal
import Talia.TemporalRead

/-!
# The faulty walks of stage S2, and the proof that each differs from the reference

For each of the six faults of 2026-11-12 in the reading of a temporal property: the faulty
walk is `flattenWith true` with one switch dropped (two for fault 4), the reduced model of the fault
is a project value, and a theorem says that the faulty flat property and the property of the
reference differ on ONE BEHAVIOUR of the model.

The level. Each theorem here is on the READINGS of the property on a lasso, with the world
and the contexts given as values, as `bad5_holds_on_the_step` of `Bad.lean` does.
`TemporalCheck.lean` has each fault on the verdict of `check` (the kernel evaluates `check`
since `closure` is a structural recursion). Each model has two instances `a`
and `b` of one cell with one state `n`; the `step` block is `b.go`, which flips `b.n`; the
spec has `fair b.go`. The state of the model is `#[a.n, b.n]`. The lasso `cyc` is the
behaviour `(0,0) -> (0,1) -> (0,0) -> ...`: `b` moves at each step and `a` never moves.
`often` of `TemporalRead.lean` is `always { eventually { ... } }` on a behaviour, and
`often_cyc` reduces it on `cyc` to the two steps of the cycle. That `cyc` is a fair
behaviour of the model, and that the verdict follows, is not stated here: the facts of
`TemporalCheck.lean` on `check` include it.
-/

namespace Talia.Ref

/-! ## The models -/

/-- `n`. -/
def nS : Term := .ref [] "n" false

/-- `n'`. -/
def nP : Term := .ref [] "n" true

/-- `invariant up { n' > n }`. -/
def upP : Property := { name := "up", kind := .invariant, body := .bin .gt nP nS }

/-- A temporal property `always { eventually { body } }`. -/
def aeP (name : String) (body : Term) : Property :=
  { name := name, kind := .temporal .alwaysEventually, body := body }

/-- The cell of each model: `state n`, `init { n = 0 }`, `action go { next { n' = 1 - n } }`,
and the properties. `own` is true when the cell has its own `step { go }`. -/
def cellOf (own : Bool) (props : List Property) : File :=
  { name := "cell"
    states := [⟨"n", none, .int⟩]
    init := some [.next [("n", .int 0)]]
    actions := [⟨"go", [], [.next [("n", .bin .sub (.int 1) nS)]]⟩]
    step := if own then some [.call [] "go" []] else none
    props := props }

/-- `main.tal` of each model: `inst a = cell()`, `inst b = cell()`, `step { b.go }`,
`spec main { fair b.go }`. -/
def mainAB : File :=
  { name := "main"
    uses := [⟨"cell", .plain⟩]
    insts := [⟨"a", none, "cell", [], none⟩, ⟨"b", none, "cell", [], none⟩]
    step := some [.call [⟨"b", none⟩] "go" []]
    fairs := [⟨[⟨"b", none⟩], "go", none⟩]
    specs := 1 }

/-- The project of a cell. -/
def projAB (cell : File) : Project := { files := [mainAB, cell], entry := "main" }

/-- Fault 1, `a4_letread/cell.tal` (the properties `up`, `l1`, `l5`, `l6`): a `let`, a
quantifier domain and an `if` condition that read `n'`. -/
def cell1 : File :=
  cellOf false
    [upP,
     aeP "l1" (.letE "d" (.bin .sub nP nS)
       (.bin .or (.ref [] "up" false) (.bin .eq (.ref [] "d" false) (.int 0)))),
     aeP "l5" (.quant false "k" (.setCons (.bin .sub nP nS) .setNil)
       (.bin .eq (.ref [] "k" false) (.int 0))),
     aeP "l6" (.ite (.bin .eq nP nS) (.bool true) (.bool false))]

/-- Faults 2 and 9, `s2_own_d22/cell.tal`: the temporal half of `a4_star`, with the
properties declared in the module of the instance. -/
def cell2 : File :=
  cellOf false [upP, aeP "often" (.ref [] "up" false), aeP "idle" (.bin .eq nP nS)]

/-- Fault 3, `a5_actionread/cellmin.tal` (the property `k2`): `always { eventually { !go } }`. -/
def cell3 : File := cellOf true [aeP "k2" (.un .not (.ref [] "go" false))]

/-- Fault 4, `a6_boundname/cell.tal` (the property `s1`):
`always { eventually { any go in 0..0 { go == n } } }`. -/
def cell4 : File :=
  cellOf true [aeP "s1" (.quant false "go" (.range (.int 0) (.int 0))
    (.bin .eq (.ref [] "go" false) nS))]

/-- Fault 6, `a7_frame_capture/cell.tal` (the properties `mv`, `k1`, `k2`):
`always { eventually { any n in 0..0 { go } } }` and the same with the step invariant `mv`. -/
def cell6 : File :=
  cellOf true
    [{ name := "mv", kind := .invariant, body := .bin .ne nP nS },
     aeP "k1" (.quant false "n" (.range (.int 0) (.int 0)) (.ref [] "go" false)),
     aeP "k2" (.quant false "n" (.range (.int 0) (.int 0)) (.ref [] "mv" false))]

/-! ## The readings on the lasso -/

/-- The layout of the reference for each model: `a.n`, then `b.n`. -/
def layAB : Layout := [([("a", none)], "n"), ([("b", none)], "n")]

/-- The layout of the flat module: `a__n`, then `b__n`. -/
def layFlat : Layout := [([], "a__n"), ([], "b__n")]

/-- The context of a module alone. -/
def aloneCtx (fs : List File) : Ctx := .mk [] fs [] none [] none

/-- The context of the copy `a` or `b` of the cell. -/
def copyAB (cell : File) (a : String) : Ctx :=
  .mk [(a, none)] [cell] [] (some (aloneCtx [mainAB])) [] none

/-- THE READING OF THE REFERENCE: the property `x` of the copy `a` of the cell, in a mode, on
one step. `none`: no value. -/
def refRd (cell : File) (a x : String) (m : Mode) (s t : St) : Option Bool :=
  match findDecl [cell] x with
  | .prop pr =>
    (match (reading ⟨projAB cell, layAB⟩ deepFuel (copyAB cell a) [] pr.body).rd m s t with
     | .ok v => some v
     | .error _ => none)
  | _ => none

/-- THE READING OF A FLAT PROPERTY in the result of a rewrite: the meaning of the flat module
is the reference with the flat file as the entry. -/
def flatRd (r : Except Refusal Project) (x : String) (m : Mode) (s t : St) : Option Bool :=
  match r with
  | .ok q =>
    (match findDecl q.files x with
     | .prop pr =>
       (match (reading ⟨q, layFlat⟩ deepFuel (aloneCtx q.files) [] pr.body).rd m s t with
        | .ok v => some v
        | .error _ => none)
     | _ => none)
  | .error _ => none

/-- The lasso of each model: `b` flips at each step, `a` never moves. -/
def cyc (i : Nat) : St := if i % 2 = 0 then #[0, 0] else #[0, 1]

/-- A reading on the two steps of the cycle. -/
def onCyc (rd : St → St → Option Bool) : List (Option Bool) :=
  [rd #[0, 0] #[0, 1], rd #[0, 1] #[0, 0]]

/-- A reading is true on a step. -/
def holdsOn (rd : St → St → Option Bool) (s t : St) : Prop := rd s t = some true

/-- `always { eventually { ... } }` on the lasso is: true on one of the two steps of the
cycle. -/
theorem often_cyc (rd : St → St → Prop) :
    often rd cyc ↔ rd #[0, 0] #[0, 1] ∨ rd #[0, 1] #[0, 0] := by
  have e0 : ∀ i, i % 2 = 0 → cyc i = #[0, 0] := fun i h => by unfold cyc; rw [if_pos h]
  have e1 : ∀ i, i % 2 = 1 → cyc i = #[0, 1] := fun i h => by
    unfold cyc; rw [if_neg (by omega)]
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := h 0
    rcases Nat.mod_two_eq_zero_or_one i with he | ho
    · left
      have hi' : rd (cyc i) (cyc (i + 1)) := hi
      rw [e0 i he, e1 (i + 1) (by omega)] at hi'
      exact hi'
    · right
      have hi' : rd (cyc i) (cyc (i + 1)) := hi
      rw [e1 i ho, e0 (i + 1) (by omega)] at hi'
      exact hi'
  · intro h n
    rcases h with h | h
    · refine ⟨2 * n, by omega, ?_⟩
      show rd (cyc (2 * n)) (cyc (2 * n + 1))
      rw [e0 (2 * n) (by omega), e1 (2 * n + 1) (by omega)]
      exact h
    · refine ⟨2 * n + 1, by omega, ?_⟩
      show rd (cyc (2 * n + 1)) (cyc (2 * n + 1 + 1))
      rw [e1 (2 * n + 1) (by omega), e0 (2 * n + 1 + 1) (by omega)]
      exact h

/-- `always { eventually { ... } }` of a reading on the lasso, from its two values on the
cycle. -/
theorem often_onCyc (rd : St → St → Option Bool) :
    often (holdsOn rd) cyc ↔ some true ∈ onCyc rd := by
  rw [often_cyc]
  simp [onCyc, holdsOn, eq_comm]

/-- Two readings with other values on the cycle, one with no true step and one with a true
step: `always { eventually { ... } }` is false for the first and true for the second on the
lasso. -/
theorem differ_on_cyc {x y : St → St → Option Bool}
    (hx : onCyc x = [some false, some false]) (hy : some true ∈ onCyc y) :
    ¬ often (holdsOn x) cyc ∧ often (holdsOn y) cyc := by
  refine ⟨?_, (often_onCyc y).mpr hy⟩
  rw [often_onCyc, hx]
  simp

/-! ## Fault 1: a binder of a step value read raw -/

/-- The walk with no rule for a binder of a step value. -/
def bad1 : TSw := { binder := false }

/-- The reference: no step of the lasso is a step of `a.l1`, `a.l5`, `a.l6`: `a` never
changes. -/
theorem ref1 :
    onCyc (refRd cell1 "a" "l1" .angle) = [some false, some false] ∧
    onCyc (refRd cell1 "a" "l5" .angle) = [some false, some false] ∧
    onCyc (refRd cell1 "a" "l6" .angle) = [some false, some false] := by decide +kernel

/-- The faulty walk: each step of `b` is a step of `a.l1`, `a.l5`, `a.l6` (the bound value
`n' - n` of `a` is 0 and the frame is the whole model). -/
theorem bad1_reads :
    onCyc (flatRd (flattenWith true bad1 (projAB cell1)) "a__l1" .angle) = [some true, some true] ∧
    onCyc (flatRd (flattenWith true bad1 (projAB cell1)) "a__l5" .angle) = [some true, some true] ∧
    onCyc (flatRd (flattenWith true bad1 (projAB cell1)) "a__l6" .angle) = [some true, some true] := by
  decide +kernel

/-- The walk of the checker gives the readings of the reference. -/
theorem good1 :
    onCyc (flatRd (flatten (projAB cell1)) "a__l1" .angle) = onCyc (refRd cell1 "a" "l1" .angle) ∧
    onCyc (flatRd (flatten (projAB cell1)) "a__l5" .angle) = onCyc (refRd cell1 "a" "l5" .angle) ∧
    onCyc (flatRd (flatten (projAB cell1)) "a__l6" .angle) = onCyc (refRd cell1 "a" "l6" .angle) := by
  decide +kernel

/-- FAULT 1 IS REFUTED: on the lasso, `a.l5` of the reference is false (Counterexample) and
the flat `a.l5` of the faulty walk is true (the false Holds). -/
theorem fault1_refuted :
    ¬ often (holdsOn (refRd cell1 "a" "l5" .angle)) cyc ∧
    often (holdsOn (flatRd (flattenWith true bad1 (projAB cell1)) "a__l5" .angle)) cyc :=
  differ_on_cyc ref1.2.1 (by rw [bad1_reads.2.1]; simp)

/-! ## Fault 2: a temporal property of the instance with no reading -/

/-- The walk that takes no temporal property as a property of the instance (the filter `own`
of `read_own_step_invariants` answers no). -/
def bad2 : TSw := { own := false }

/-- The reference: `a.idle` (`n' == n` under `eventually`) has no step on the lasso. -/
theorem ref2 : onCyc (refRd cell2 "a" "idle" .angle) = [some false, some false] := by
  decide +kernel

/-- The faulty walk: each step of `b` is a step of `a.idle`. -/
theorem bad2_reads :
    onCyc (flatRd (flattenWith true bad2 (projAB cell2)) "a__idle" .angle) = [some true, some true] := by
  decide +kernel

/-- The walk of the checker gives the reading of the reference. -/
theorem good2 :
    onCyc (flatRd (flatten (projAB cell2)) "a__idle" .angle) =
      onCyc (refRd cell2 "a" "idle" .angle) := by decide +kernel

/-- FAULT 2 IS REFUTED (its temporal half): on the lasso `a.idle` of the reference is false
and the flat `a.idle` of the faulty walk is true. -/
theorem fault2_refuted :
    ¬ often (holdsOn (refRd cell2 "a" "idle" .angle)) cyc ∧
    often (holdsOn (flatRd (flattenWith true bad2 (projAB cell2)) "a__idle" .angle)) cyc :=
  differ_on_cyc ref2 (by rw [bad2_reads]; simp)

/-! ## Fault 3: a test of an action read over the whole model -/

/-- The walk that does not know that a test of an action is a step formula. -/
def bad3 : TSw := { acts := false }

/-- The reference: `a.k2` (`!go` under `eventually`) has no step on the lasso: `a` does not
change. -/
theorem ref3 : onCyc (refRd cell3 "a" "k2" .angle) = [some false, some false] := by
  decide +kernel

/-- The faulty walk: each step of `b` is a step that is no `a.go`, read over the whole
model. -/
theorem bad3_reads :
    onCyc (flatRd (flattenWith true bad3 (projAB cell3)) "a__k2" .angle) = [some true, some true] := by
  decide +kernel

/-- The walk of the checker gives the reading of the reference. -/
theorem good3 :
    onCyc (flatRd (flatten (projAB cell3)) "a__k2" .angle) =
      onCyc (refRd cell3 "a" "k2" .angle) := by decide +kernel

/-- FAULT 3 IS REFUTED: on the lasso `a.k2` of the reference is false and the flat `a.k2` of
the faulty walk is true. -/
theorem fault3_refuted :
    ¬ often (holdsOn (refRd cell3 "a" "k2" .angle)) cyc ∧
    often (holdsOn (flatRd (flattenWith true bad3 (projAB cell3)) "a__k2" .angle)) cyc :=
  differ_on_cyc ref3 (by rw [bad3_reads]; simp)

/-! ## Fault 4: a bound name that equals an action, framed as a test -/

/-- The walk whose test of an action does not know the bound names, with no binder pass.
The fault needs BOTH changes today. -/
def bad4 : TSw := { scope := false, binders := false }

/-- The reference: `a.s1` is a state formula, true in each state (`0 == a.n`). -/
theorem ref4 : onCyc (refRd cell4 "a" "s1" .angle) = [some true, some true] := by
  decide +kernel

/-- The faulty walk: the state formula got the frame of `a`, and `a` never changes. -/
theorem bad4_reads :
    onCyc (flatRd (flattenWith true bad4 (projAB cell4)) "a__s1" .angle) = [some false, some false] := by
  decide +kernel

/-- Each single fix of the day stops the fault: the walk that knows the bound names (audit
6), and the binder pass. The walk of the checker has both. -/
theorem good4 :
    onCyc (flatRd (flattenWith true { binders := false } (projAB cell4)) "a__s1" .angle) =
      onCyc (refRd cell4 "a" "s1" .angle) ∧
    onCyc (flatRd (flattenWith true { scope := false } (projAB cell4)) "a__s1" .angle) =
      onCyc (refRd cell4 "a" "s1" .angle) ∧
    onCyc (flatRd (flatten (projAB cell4)) "a__s1" .angle) =
      onCyc (refRd cell4 "a" "s1" .angle) := by decide +kernel

/-- FAULT 4 IS REFUTED: on the lasso the flat `a.s1` of the faulty walk is false (the false
Counterexample) and `a.s1` of the reference is true. -/
theorem fault4_refuted :
    ¬ often (holdsOn (flatRd (flattenWith true bad4 (projAB cell4)) "a__s1" .angle)) cyc ∧
    often (holdsOn (refRd cell4 "a" "s1" .angle)) cyc :=
  differ_on_cyc bad4_reads (by rw [ref4]; simp)

/-! ## Fault 6: a binder named like a state captures the frame -/

/-- The walk with no binder pass before it. -/
def bad6 : TSw := { binders := false }

/-- The reference: `b.k1` and `b.k2` are true on each step of the lasso: `b` changes, by
`go`. -/
theorem ref6 :
    onCyc (refRd cell6 "b" "k1" .angle) = [some true, some true] ∧
    onCyc (refRd cell6 "b" "k2" .angle) = [some true, some true] := by decide +kernel

/-- The faulty walk: under the binder `n` the frame is `n == n`, so `b` never "changes". -/
theorem bad6_reads :
    onCyc (flatRd (flattenWith true bad6 (projAB cell6)) "b__k1" .angle) = [some false, some false] ∧
    onCyc (flatRd (flattenWith true bad6 (projAB cell6)) "b__k2" .angle) = [some false, some false] := by
  decide +kernel

/-- The walk of the checker gives the readings of the reference. -/
theorem good6 :
    onCyc (flatRd (flatten (projAB cell6)) "b__k1" .angle) = onCyc (refRd cell6 "b" "k1" .angle) ∧
    onCyc (flatRd (flatten (projAB cell6)) "b__k2" .angle) = onCyc (refRd cell6 "b" "k2" .angle) := by
  decide +kernel

/-- FAULT 6 IS REFUTED: on the lasso the flat `b.k1` of the faulty walk is false (the false
Counterexample) and `b.k1` of the reference is true. -/
theorem fault6_refuted :
    ¬ often (holdsOn (flatRd (flattenWith true bad6 (projAB cell6)) "b__k1" .angle)) cyc ∧
    often (holdsOn (refRd cell6 "b" "k1" .angle)) cyc :=
  differ_on_cyc bad6_reads.1 (by rw [ref6.1]; simp)

/-! ## Fault 9: the framed read under `eventually` -/

/-- The walk that leaves a read by name under `eventually` as its declaration, the framed
formula. -/
def bad9 : TSw := { angle := false }

/-- The reference: `a.often` (`up` under `eventually`) has no step on the lasso. -/
theorem ref9 : onCyc (refRd cell2 "a" "often" .angle) = [some false, some false] := by
  decide +kernel

/-- The faulty walk: each step of `b` leaves `a` unchanged, so it counts as a step of `up`
(`D22_framed_vacuous`). -/
theorem bad9_reads :
    onCyc (flatRd (flattenWith true bad9 (projAB cell2)) "a__often" .angle) = [some true, some true] := by
  decide +kernel

/-- The walk of the checker gives the reading of the reference. -/
theorem good9 :
    onCyc (flatRd (flatten (projAB cell2)) "a__often" .angle) =
      onCyc (refRd cell2 "a" "often" .angle) := by decide +kernel

/-- FAULT 9 IS REFUTED: on the lasso `a.often` of the reference is false and the flat
`a.often` of the faulty walk is true: the false Holds of the framed read under `eventually`. -/
theorem fault9_refuted :
    ¬ often (holdsOn (refRd cell2 "a" "often" .angle)) cyc ∧
    often (holdsOn (flatRd (flattenWith true bad9 (projAB cell2)) "a__often" .angle)) cyc :=
  differ_on_cyc ref9 (by rw [bad9_reads]; simp)

/-! ## The second fault of the reference: an invariant of the owner that reads `a.P` -/

/-- The frame of the copy `a` on the lasso: the value of `a.n`. -/
def frA (s : St) : Res Frame := pure [s[0]!]

/-- The frame of the owner (the entry): the whole model. -/
def frO (s : St) : Res Frame := pure s.toList

/-- `a.up`, the step invariant `n' > n` of the copy `a`, as its declaration. -/
def upA : RF := .atom frA (fun s t => pure (decide (t[0]! > s[0]!)))

/-- `invariant q { a.up }` of the owner as `declared` gave it before the repair: one step
formula with the frame of the owner. -/
def qOld : RF := .atom frO (fun s t => upA.rd .framed s t)

/-- `invariant q { a.up }` of the owner as `declared` gives it (`declared_formula`): "the
owner is unchanged", or the reading of the body. -/
def qNew : RF := .or (.atom frO (fun _ _ => pure false)) upA

/-- A reading on one step; `none`: no value. -/
def rdQ (r : RF) (m : Mode) (s t : St) : Option Bool :=
  match r.rd m s t with
  | .ok v => some v
  | .error _ => none

/-- THE TWO FORMS OF A FORMULA OF THE OWNER ON THE LASSO (`b` flips, `a` never moves). At an
angle place the old form is true on each step ("the model changed, and (`a` is unchanged, or
`up`)") and the new form is false on each step ("`a` changed, and `up`"). At a framed place
the two forms have one value. -/
theorem owner_forms :
    onCyc (rdQ qOld .angle) = [some true, some true] ∧
    onCyc (rdQ qNew .angle) = [some false, some false] ∧
    onCyc (rdQ qOld .framed) = onCyc (rdQ qNew .framed) := by decide +kernel

/-- `always { eventually { q } }` ON THE LASSO: a Counterexample with the form of the repair,
as the checker answers; the false Holds with the old form. -/
theorem owner_formula_fails :
    ¬ often (holdsOn (rdQ qNew .angle)) cyc ∧ often (holdsOn (rdQ qOld .angle)) cyc :=
  differ_on_cyc owner_forms.2.1 (by rw [owner_forms.1]; simp)

end Talia.Ref
