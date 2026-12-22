import Talia.Frame

/-!
# A temporal property that reads a step invariant by name

Code: `src/modules/instance_frames.rs`,
`src/modules/mapped/step_frames.rs` (each read of `a.P` is the framed formula).

`invariant grows { n' > n }` and `temporal often { always { eventually { grows } } }` in the
cell. A read of the step invariant `P` on one step `s -> t` of the instance has three
readings:

- framed (`framedStep`, on main today): the state of the instance did not change, or `P`.
  TLA+ `[P]_v`.
- angle (`angleStep`, the recommended reading under `eventually`): the state of the
  instance changed, and `P`. TLA+ `<<P>>_v`.
- raw: `P` on the step.

The results:

1. `always { eventually { P } }` with the framed reading holds on every behaviour where the
   instance is unchanged infinitely often, whatever `P` is (`D22_framed_vacuous`): a false
   Holds (`D22_other_instance`, `D22_cell_stutter`).
2. `always { P }` with the angle reading fails on every model that has an initial state
   (`D22_always_angle_job_fails`); with the framed reading it is the step invariant job
   (`D22_always_framed_iff`).
3. The polarity rule (a read under `always` is framed, a read under `eventually` is angle)
   is right for every formula of `TF`: its value does not change when steps of other
   instances are put between the steps of this instance (`D22_polarity`), and it is the
   cell's own formula on the cell's own steps (`D22_polarity_is_cell_meaning`). Each other
   reading breaks this (`D22_wrong_readings_break`).
4. The job of the instance follows from the job of the cell alone under R and
   `FairTransfers` (`D22_of_cell`); the converse needs `RunsLift` (`D22_to_cell`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Talia

open Classical

section Readings

variable {α β : Type}

/-- The framed reading of a step invariant `P` on a step `s -> t` of the instance: the state
of the instance did not change, or `P`. TLA+ `[P]_v`. It is `framed` of the core on the
observation. -/
abbrev framedStep (P : β → β → Prop) (s t : β) : Prop := t = s ∨ P s t

/-- The angle reading: the state of the instance changed,
and `P`. TLA+ `<<P>>_v`. -/
abbrev angleStep (P : β → β → Prop) (s t : β) : Prop := t ≠ s ∧ P s t

/-- `always { eventually { read } }` on the states `τ` of the instance along a behaviour.
`rd` is the reading: `framedStep P`, `angleStep P`, or `P` itself (raw). -/
def often (rd : β → β → Prop) (τ : Nat → β) : Prop := Inf (fun i => rd (τ i) (τ (i + 1)))

/-- `always { read }` on the states `τ` of the instance along a behaviour. -/
def everyStep (rd : β → β → Prop) (τ : Nat → β) : Prop := ∀ i, rd (τ i) (τ (i + 1))

/-- The three readings in order: angle implies raw, and raw implies framed. -/
theorem read_order (P : β → β → Prop) (s t : β) :
    (angleStep P s t → P s t) ∧ (P s t → framedStep P s t) :=
  ⟨fun h => h.2, fun h => Or.inr h⟩

/-- A negated read: "framed of not P" is "not (angle of P)", and "angle of not P" is "not
(framed of P)". So the rule frames the whole literal `!P`; it does not frame the name `P`
and then negate. -/
theorem neg_read (P : β → β → Prop) (s t : β) :
    (framedStep (fun a b => ¬ P a b) s t ↔ ¬ angleStep P s t) ∧
      (angleStep (fun a b => ¬ P a b) s t ↔ ¬ framedStep P s t) := by
  refine ⟨⟨fun h ha => ?_, fun h => ?_⟩, ⟨fun h hf => ?_, fun h => ?_⟩⟩
  · rcases h with e | np
    · exact ha.1 e
    · exact np ha.2
  · by_cases e : t = s
    · exact Or.inl e
    · exact Or.inr (fun hp => h ⟨e, hp⟩)
  · rcases hf with e | hp
    · exact h.1 e
    · exact h.2 hp
  · exact ⟨fun e => h (Or.inl e), fun hp => h (Or.inr hp)⟩

/-- The fault of the framed reading: when the state of the instance is unchanged on
infinitely many steps, `always { eventually { P } }` read framed holds, for every `P`, the
`P` that is never true included. -/
theorem D22_framed_vacuous (P : β → β → Prop) (τ : Nat → β)
    (h : Inf (fun i => τ (i + 1) = τ i)) : often (framedStep P) τ := by
  intro n
  obtain ⟨i, hni, he⟩ := h n
  exact ⟨i, hni, Or.inl he⟩

/-- The angle reading of `always { eventually { P } }` needs infinitely many steps that
change the instance. -/
theorem angle_needs_change (P : β → β → Prop) (τ : Nat → β)
    (h : often (angleStep P) τ) : Inf (fun i => τ (i + 1) ≠ τ i) := by
  intro n
  obtain ⟨i, hni, hc⟩ := h n
  exact ⟨i, hni, hc.1⟩

/-! ### Behaviours and reachable states -/

/-- Each state of a behaviour is reachable. -/
theorem run_reach {M : Sys α} {σ : Nat → α} (h : M.Run σ) : ∀ i, M.Reach (σ i) :=
  h.reach

/-- Under R, the states of the instance along a behaviour of the model are a behaviour of
the cell alone (with stutter steps where the model moves and the instance does not). -/
theorem run_obs {M : Sys α} {C : Sys β} {obs : α → β} (hR : RefinesObs M C obs)
    {σ : Nat → α} (h : M.Run σ) : C.Run (fun i => obs (σ i)) := by
  refine ⟨hR.1 _ h.1, fun i => ?_⟩
  rcases h.2 i with he | hs
  · exact Or.inl (congrArg obs he)
  · exact hR.2 _ _ (run_reach h i) hs

/-- The behaviour `σ` up to position `n`, then `y` for ever. -/
def ext (σ : Nat → α) (n : Nat) (y : α) : Nat → α := fun i => if i ≤ n then σ i else y

/-- `ext` up to `n`. -/
theorem ext_le {σ : Nat → α} {n : Nat} {y : α} {i : Nat} (h : i ≤ n) :
    ext σ n y i = σ i := if_pos h

/-- `ext` after `n`. -/
theorem ext_gt {σ : Nat → α} {n : Nat} {y : α} {i : Nat} (h : n < i) :
    ext σ n y i = y := if_neg (Nat.not_le.mpr h)

/-- A behaviour that is at `x` at position `n`, cut there and followed by a step to `y`, is
a behaviour. -/
theorem run_extend {M : Sys α} {σ : Nat → α} {n : Nat} {x y : α} (hσ : M.Run σ)
    (hn : σ n = x) (hs : M.step x y) : M.Run (ext σ n y) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [ext_le (Nat.zero_le n)]; exact hσ.1
  · by_cases h1 : i + 1 ≤ n
    · have h2 : i ≤ n := by omega
      rw [ext_le h1, ext_le h2]; exact hσ.2 i
    · by_cases h2 : i ≤ n
      · have e : i = n := by omega
        have h3 : n < i + 1 := by omega
        rw [ext_gt h3, ext_le h2, e, hn]; exact Or.inr hs
      · have h3 : n < i + 1 := by omega
        have h4 : n < i := by omega
        rw [ext_gt h3, ext_gt h4]; exact Or.inl rfl

/-- A reachable state is a state of some behaviour. -/
theorem run_through {M : Sys α} {x : α} (hx : M.Reach x) : ∃ σ n, M.Run σ ∧ σ n = x := by
  obtain ⟨x0, h0, hstar⟩ := hx
  induction hstar with
  | refl => exact ⟨fun _ => x0, 0, ⟨h0, fun _ => Or.inl rfl⟩, rfl⟩
  | @tail b c _ hs ih =>
    obtain ⟨σ, n, hσ, hn⟩ := ih
    exact ⟨ext σ n c, n + 1, run_extend hσ hn hs, ext_gt (Nat.lt_succ_self n)⟩

/-! ### The job of the instance and the job of the cell alone -/

/-- ASSUMPTION the fairness carries over: the states of the instance along each fair
behaviour of the model are a fair behaviour of the cell alone. It fails when the entry can
leave the instance stuck for ever while the cell alone has `fair inc`. -/
def FairTransfers (M : Sys α) (obs : α → β) (fairM : (Nat → α) → Prop)
    (fairC : (Nat → β) → Prop) : Prop :=
  ∀ σ, M.Run σ → fairM σ → fairC (fun i => obs (σ i))

/-- ASSUMPTION each fair behaviour of the cell alone is shown by a fair behaviour of the
model. -/
def RunsLift (M : Sys α) (C : Sys β) (obs : α → β) (fairM : (Nat → α) → Prop)
    (fairC : (Nat → β) → Prop) : Prop :=
  ∀ τ, C.Run τ → fairC τ → ∃ σ, M.Run σ ∧ fairM σ ∧ (fun i => obs (σ i)) = τ

/-- From the cell to the instance: under R and `FairTransfers`, a temporal property
that holds on the cell alone holds as the job of the instance, read on the states of the
instance. It holds for each reading (`T` is any property of the states of the instance):
with the angle reading, the angle job of the cell alone gives the angle job of the instance. -/
theorem D22_of_cell {M : Sys α} {C : Sys β} {obs : α → β} {fairM : (Nat → α) → Prop}
    {fairC : (Nat → β) → Prop} (hR : RefinesObs M C obs)
    (hF : FairTransfers M obs fairM fairC) (T : (Nat → β) → Prop)
    (h : TemporalJob C fairC T) : TemporalJob M fairM (fun σ => T (fun i => obs (σ i))) :=
  fun σ hσ hf => h _ (run_obs hR hσ) (hF σ hσ hf)

/-- From the instance to the cell: under `RunsLift`, the job of the instance gives the
property on the cell alone. -/
theorem D22_to_cell {M : Sys α} {C : Sys β} {obs : α → β} {fairM : (Nat → α) → Prop}
    {fairC : (Nat → β) → Prop} (hL : RunsLift M C obs fairM fairC) (T : (Nat → β) → Prop)
    (h : TemporalJob M fairM (fun σ => T (fun i => obs (σ i)))) : TemporalJob C fairC T := by
  intro τ hτ hf
  obtain ⟨σ, hσ, hfm, he⟩ := hL τ hτ hf
  subst he
  exact h σ hσ hfm

/-! ### The two models -/

/-- Two instances `a` and `b` of the counter; the entry calls only `b.inc`. So `a` never
moves and `b` moves. -/
def aIdle : Sys (Nat × Nat) where
  init x := x.1 = 0 ∧ x.2 = 0
  step x y := y.1 = x.1 ∧ y.2 = x.2 + 1

/-- `a` never changes on a behaviour of `aIdle`. -/
theorem aIdle_still {σ : Nat → Nat × Nat} (h : aIdle.Run σ) (i : Nat) :
    (σ (i + 1)).1 = (σ i).1 := by
  rcases h.2 i with he | hs
  · rw [he]
  · exact hs.1

/-- The behaviour of `aIdle` where `b` moves on each step. -/
theorem aIdle_run : aIdle.Run (fun n => (0, n)) :=
  ⟨⟨rfl, rfl⟩, fun _ => Or.inr ⟨rfl, rfl⟩⟩

/-- The false Holds of the framed reading with a second instance: in `aIdle` the
instance `b` moves for ever and `a` never moves. `a.often` read framed HOLDS on every
behaviour (each step of `b` counts as a `grows` step of `a`). Read angle it FAILS on every
behaviour. -/
theorem D22_other_instance :
    aIdle.Run (fun n => (0, n)) ∧
      (∀ i : Nat, aIdle.step (0, i) (0, i + 1)) ∧
      TemporalJob aIdle (fun _ => True) (fun σ => often (framedStep grows) (fun i => (σ i).1)) ∧
      (∀ σ, aIdle.Run σ → ¬ often (angleStep grows) (fun i => (σ i).1)) ∧
      ¬ TemporalJob aIdle (fun _ => True)
        (fun σ => often (angleStep grows) (fun i => (σ i).1)) := by
  have hang : ∀ σ, aIdle.Run σ → ¬ often (angleStep grows) (fun i => (σ i).1) := by
    intro σ hσ h
    obtain ⟨i, _, hc⟩ := h 0
    exact hc.1 (aIdle_still hσ i)
  refine ⟨aIdle_run, fun _ => ⟨rfl, rfl⟩, fun σ hσ _ => ?_, hang, fun h => ?_⟩
  · exact D22_framed_vacuous grows _ (fun n => ⟨n, Nat.le_refl n, aIdle_still hσ n⟩)
  · exact hang _ aIdle_run (h _ aIdle_run trivial)

/-- The cell alone with stutter steps: on the behaviour of the counter that stutters
for ever, `often` read framed HOLDS, and read angle or raw it FAILS. So the framed reading is
not the meaning of `often` in the cell. -/
theorem D22_cell_stutter :
    counter.Run (fun _ => 0) ∧
      often (framedStep grows) (fun _ : Nat => (0 : Nat)) ∧
      ¬ often (angleStep grows) (fun _ : Nat => (0 : Nat)) ∧
      ¬ often grows (fun _ : Nat => (0 : Nat)) := by
  refine ⟨⟨rfl, fun _ => Or.inl rfl⟩, fun n => ⟨n, Nat.le_refl n, Or.inl rfl⟩,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, _, hc⟩ := h 0
    exact hc.1 rfl
  · obtain ⟨i, _, hc⟩ := h 0
    exact Nat.lt_irrefl 0 hc

/-- Under weak fairness of `inc`, the counter alone meets `often` read angle. -/
theorem counter_fair_often :
    TemporalJob counter (WF (fun _ => True) counter.step) (often (angleStep grows)) := by
  intro τ _ hw n
  obtain ⟨i, hni, hs⟩ := hw ⟨0, fun _ _ => trivial⟩ n
  have hs' : τ (i + 1) = τ i + 1 := hs
  refine ⟨i, hni, ?_, ?_⟩
  · show τ (i + 1) ≠ τ i
    omega
  · show τ i < τ (i + 1)
    omega

/-- `FairTransfers` is needed: `aIdle` meets R for the counter, the counter alone with
`fair inc` meets `often` (angle), and `a.often` (angle) fails in `aIdle`: the entry never
calls `a.inc`, so the fairness of the cell alone does not carry over. This failure is
right: `a` never grows. -/
theorem D22_needs_fair :
    RefinesObs aIdle counter Prod.fst ∧
      TemporalJob counter (WF (fun _ => True) counter.step) (often (angleStep grows)) ∧
      ¬ TemporalJob aIdle (fun _ => True)
        (fun σ => often (angleStep grows) (fun i => (σ i).1)) :=
  ⟨⟨fun _ hx => hx.1, fun _ _ _ hs => Or.inl hs.1⟩, counter_fair_often,
    D22_other_instance.2.2.2.2⟩

/-- `RunsLift` is needed: the model is the counter itself with `fair inc`, and the
cell alone has no fairness. The job of the instance holds, and the cell alone fails on the
behaviour that stutters for ever. -/
theorem D22_needs_lift :
    RefinesObs counter counter id ∧
      TemporalJob counter (WF (fun _ => True) counter.step)
        (fun σ => often (angleStep grows) (fun i => id (σ i))) ∧
      ¬ TemporalJob counter (fun _ => True) (often (angleStep grows)) := by
  refine ⟨⟨fun _ hx => hx, fun _ _ _ hs => Or.inr hs⟩, counter_fair_often, fun h => ?_⟩
  exact D22_cell_stutter.2.2.1 (h _ D22_cell_stutter.1 trivial)

/-! ### A safety read: `always { P }` -/

/-- A safety read with the angle reading fails on each behaviour with a step that
leaves the instance unchanged. -/
theorem D22_always_angle_fails (P : β → β → Prop) (τ : Nat → β) (i : Nat)
    (h : τ (i + 1) = τ i) : ¬ everyStep (angleStep P) τ :=
  fun ha => (ha i).1 h

/-- So `always { P }` read angle fails as a job on every model that has an initial
state: the behaviour that stutters there is a behaviour. -/
theorem D22_always_angle_job_fails (M : Sys α) (obs : α → β) (P : β → β → Prop) (x0 : α)
    (h0 : M.init x0) :
    ¬ TemporalJob M (fun _ => True) (fun σ => everyStep (angleStep P) (fun i => obs (σ i))) :=
  fun h => (h (fun _ => x0) ⟨h0, fun _ => Or.inl rfl⟩ trivial 0).1 rfl

/-- A safety read with the framed reading is the step invariant job of the instance
(`StepJob` of the framed formula, as `a.P` is checked). -/
theorem D22_always_framed_iff (M : Sys α) (obs : α → β) (P : β → β → Prop) :
    TemporalJob M (fun _ => True) (fun σ => everyStep (framedStep P) (fun i => obs (σ i))) ↔
      StepJob M (framed obs P) := by
  constructor
  · intro h x y hx hs _
    obtain ⟨σ, n, hσ, hn⟩ := run_through hx
    have h1 : framed obs P (ext σ n y n) (ext σ n y (n + 1)) :=
      h _ (run_extend hσ hn hs) trivial n
    rw [ext_le (Nat.le_refl n), ext_gt (Nat.lt_succ_self n), hn] at h1
    exact h1
  · intro h σ hσ _ i
    show framed obs P (σ i) (σ (i + 1))
    rcases hσ.2 i with he | hs
    · exact Or.inl (congrArg obs he)
    · by_cases e : σ i = σ (i + 1)
      · exact Or.inl (congrArg obs e.symm)
      · exact h _ _ (run_reach hσ i) hs e

end Readings

/-! ## The polarity rule, for every formula -/

section Polarity

variable {β : Type}

/-- A temporal formula of the cell in positive form. `st q` is a state predicate (negated or
not). `act P` is a read of a step invariant by name; a negated read `!P` is `act` of the
step predicate "not P" (`neg_read`). A test of an action by name (`go`, `add(2)`, `c.go` in a
module around the cell) is `act P` too, with `P` the relation of the action on the state of
the instance: it is true or false of one step, as a step formula that the property writes
itself (`n' == 1 - n`). So `TF.pol`, `D22_polarity` and `D22_wrong_readings_break` (3) and
(4) cover it, and it needs no constructor of its own. (The code reads the relation of the
action over the whole model, "and each other state is unchanged". That is `P` on each step
that changes this instance alone.) `enabled go` reads one state: it is `st`. No `until`, no
`next`. -/
inductive TF (β : Type) : Type where
  | st (q : β → Prop) : TF β
  | act (P : β → β → Prop) : TF β
  | and (a b : TF β) : TF β
  | or (a b : TF β) : TF β
  | always (a : TF β) : TF β
  | eventually (a : TF β) : TF β

/-- The reading that the nearest enclosing operator gives. -/
inductive Mode : Type where
  | framed : Mode
  | angle : Mode

/-- A read of `P` in a mode. -/
def Mode.rd (m : Mode) (P : β → β → Prop) (s t : β) : Prop :=
  match m with
  | .framed => framedStep P s t
  | .angle => angleStep P s t

/-- THE POLARITY RULE: a read of a step invariant is framed when the nearest enclosing
operator is `always`, and angle when it is `eventually`. `m` is the mode of a read outside
every operator. -/
def TF.pol : TF β → Mode → (Nat → β) → Nat → Prop
  | .st q, _, τ, i => q (τ i)
  | .act P, m, τ, i => m.rd P (τ i) (τ (i + 1))
  | .and a b, m, τ, i => a.pol m τ i ∧ b.pol m τ i
  | .or a b, m, τ, i => a.pol m τ i ∨ b.pol m τ i
  | .always a, _, τ, i => ∀ j, i ≤ j → a.pol Mode.framed τ j
  | .eventually a, _, τ, i => ∃ j, i ≤ j ∧ a.pol Mode.angle τ j

/-- One reading `rd` for every read of the formula: `framedStep` (main today), `angleStep`,
or `fun P => P` (raw). -/
def TF.uni (rd : (β → β → Prop) → β → β → Prop) : TF β → (Nat → β) → Nat → Prop
  | .st q, τ, i => q (τ i)
  | .act P, τ, i => rd P (τ i) (τ (i + 1))
  | .and a b, τ, i => a.uni rd τ i ∧ b.uni rd τ i
  | .or a b, τ, i => a.uni rd τ i ∨ b.uni rd τ i
  | .always a, τ, i => ∀ j, i ≤ j → a.uni rd τ j
  | .eventually a, τ, i => ∃ j, i ≤ j ∧ a.uni rd τ j

/-- ASSUMPTION each read of a step invariant is under an `always` or an `eventually`. A read
outside every operator reads the first step of the behaviour alone. -/
def TF.closed : TF β → Prop
  | .st _ => True
  | .act _ => False
  | .and a b => a.closed ∧ b.closed
  | .or a b => a.closed ∧ b.closed
  | .always _ => True
  | .eventually _ => True

/-- ASSUMPTION `f` puts steps of other instances between the steps of this instance: the
behaviour `fun i => τ (f i)` shows each state of `τ` one time or more, a finite number of
times, in order. -/
structure Stretch (f : Nat → Nat) : Prop where
  zero : f 0 = 0
  step : ∀ j, f (j + 1) = f j ∨ f (j + 1) = f j + 1
  moves : ∀ j, ∃ n, f j < f (j + n)

/-- A stretch never goes back. -/
theorem Stretch.mono {f : Nat → Nat} (hf : Stretch f) (j : Nat) : ∀ n, f j ≤ f (j + n) := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    show f j ≤ f (j + n + 1)
    rcases hf.step (j + n) with h | h <;> omega

/-- A stretch never goes back, on two positions. -/
theorem Stretch.mono' {f : Nat → Nat} (hf : Stretch f) {j j' : Nat} (h : j ≤ j') :
    f j ≤ f j' := by
  have h1 := hf.mono j (j' - j)
  have e : j + (j' - j) = j' := by omega
  rw [e] at h1
  exact h1

/-- After `j`, the last position that shows the state of `j`. -/
theorem Stretch.next_inc {f : Nat → Nat} (hf : Stretch f) :
    ∀ n j, f j < f (j + n) → ∃ j', j ≤ j' ∧ f j' = f j ∧ f (j' + 1) = f j + 1 := by
  intro n
  induction n with
  | zero =>
    intro j h
    exact absurd h (Nat.lt_irrefl _)
  | succ n ih =>
    intro j h
    rcases hf.step j with e | e
    · have h' : f (j + 1) < f (j + 1 + n) := by
        have e2 : j + 1 + n = j + (n + 1) := by omega
        rw [e2, e]; exact h
      obtain ⟨j', hj, h1, h2⟩ := ih (j + 1) h'
      exact ⟨j', by omega, by omega, by omega⟩
    · exact ⟨j, Nat.le_refl j, rfl, e⟩

/-- After `j`, the last position that shows the state `d` states later. -/
theorem Stretch.reach_k {f : Nat → Nat} (hf : Stretch f) :
    ∀ d j, ∃ j', j ≤ j' ∧ f j' = f j + d ∧ f (j' + 1) = f j + d + 1 := by
  intro d
  induction d with
  | zero =>
    intro j
    obtain ⟨n, hn⟩ := hf.moves j
    obtain ⟨j', a, b, c⟩ := hf.next_inc n j hn
    exact ⟨j', a, by omega, by omega⟩
  | succ d ih =>
    intro j
    obtain ⟨j1, a1, b1, c1⟩ := ih j
    obtain ⟨n, hn⟩ := hf.moves (j1 + 1)
    obtain ⟨j', a, b, c⟩ := hf.next_inc n (j1 + 1) hn
    exact ⟨j', by omega, by omega, by omega⟩

/-- Each state `k` at or after the state of `j` has a last position after `j`. -/
theorem Stretch.last_at {f : Nat → Nat} (hf : Stretch f) {j k : Nat} (h : f j ≤ k) :
    ∃ j', j ≤ j' ∧ f j' = k ∧ f (j' + 1) = k + 1 := by
  obtain ⟨j', a, b, c⟩ := hf.reach_k (k - f j) j
  exact ⟨j', a, by omega, by omega⟩

/-- The induction of `D22_polarity`. At a position where the stretched behaviour moves, the
formula has the same value on both. At a position where it repeats a state, a framed read
can only become true and an angle read can only become false; `always` and `eventually`
take these away. -/
theorem pol_stretch {f : Nat → Nat} (hf : Stretch f) (τ : Nat → β) (φ : TF β) :
    ∀ (m : Mode) (j : Nat),
      ((φ.closed → (φ.pol m (fun i => τ (f i)) j ↔ φ.pol m τ (f j))) ∧
      (f (j + 1) = f j + 1 → (φ.pol m (fun i => τ (f i)) j ↔ φ.pol m τ (f j))) ∧
      (f (j + 1) = f j →
        (φ.pol Mode.framed τ (f j) → φ.pol Mode.framed (fun i => τ (f i)) j) ∧
        (φ.pol Mode.angle (fun i => τ (f i)) j → φ.pol Mode.angle τ (f j)))) := by
  induction φ with
  | st q =>
    intro m j
    exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => ⟨fun h => h, fun h => h⟩⟩
  | act P =>
    intro m j
    refine ⟨fun hc => False.elim hc, fun e => ?_, fun e => ⟨fun _ => ?_, fun h => ?_⟩⟩
    · show m.rd P (τ (f j)) (τ (f (j + 1))) ↔ m.rd P (τ (f j)) (τ (f j + 1))
      rw [e]
    · show τ (f (j + 1)) = τ (f j) ∨ P (τ (f j)) (τ (f (j + 1)))
      rw [e]; exact Or.inl rfl
    · have h' : τ (f (j + 1)) ≠ τ (f j) ∧ P (τ (f j)) (τ (f (j + 1))) := h
      rw [e] at h'
      exact absurd rfl h'.1
  | and a b iha ihb =>
    intro m j
    obtain ⟨a1, a2, a3⟩ := iha m j
    obtain ⟨b1, b2, b3⟩ := ihb m j
    refine ⟨fun hc => ?_, fun e => ?_, fun e => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have hc' : a.closed ∧ b.closed := hc
      exact and_congr (a1 hc'.1) (b1 hc'.2)
    · exact and_congr (a2 e) (b2 e)
    · have h' : a.pol Mode.framed τ (f j) ∧ b.pol Mode.framed τ (f j) := h
      exact ⟨(a3 e).1 h'.1, (b3 e).1 h'.2⟩
    · have h' : a.pol Mode.angle (fun i => τ (f i)) j ∧ b.pol Mode.angle (fun i => τ (f i)) j := h
      exact ⟨(a3 e).2 h'.1, (b3 e).2 h'.2⟩
  | or a b iha ihb =>
    intro m j
    obtain ⟨a1, a2, a3⟩ := iha m j
    obtain ⟨b1, b2, b3⟩ := ihb m j
    refine ⟨fun hc => ?_, fun e => ?_, fun e => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have hab : a.closed ∧ b.closed := hc
      exact or_congr (a1 hab.1) (b1 hab.2)
    · exact or_congr (a2 e) (b2 e)
    · have h' : a.pol Mode.framed τ (f j) ∨ b.pol Mode.framed τ (f j) := h
      exact Or.imp (a3 e).1 (b3 e).1 h'
    · have h' : a.pol Mode.angle (fun i => τ (f i)) j ∨ b.pol Mode.angle (fun i => τ (f i)) j := h
      exact Or.imp (a3 e).2 (b3 e).2 h'
  | always a ih =>
    intro m j
    have F : ∀ m' : Mode, (TF.always a).pol m' (fun i => τ (f i)) j ↔
        (TF.always a).pol m' τ (f j) := by
      intro m'
      show (∀ j', j ≤ j' → a.pol Mode.framed (fun i => τ (f i)) j') ↔
        (∀ k, f j ≤ k → a.pol Mode.framed τ k)
      constructor
      · intro h k hk
        obtain ⟨j', hj, h1, h2⟩ := hf.last_at hk
        have h3 := ((ih Mode.framed j').2.1 (by omega)).1 (h j' hj)
        rw [h1] at h3
        exact h3
      · intro h j' hj
        have hk : f j ≤ f j' := hf.mono' hj
        rcases hf.step j' with e | e
        · exact ((ih Mode.framed j').2.2 e).1 (h _ hk)
        · exact ((ih Mode.framed j').2.1 e).2 (h _ hk)
    exact ⟨fun _ => F m, fun _ => F m, fun _ => ⟨(F Mode.framed).2, (F Mode.angle).1⟩⟩
  | eventually a ih =>
    intro m j
    have F : ∀ m' : Mode, (TF.eventually a).pol m' (fun i => τ (f i)) j ↔
        (TF.eventually a).pol m' τ (f j) := by
      intro m'
      show (∃ j', j ≤ j' ∧ a.pol Mode.angle (fun i => τ (f i)) j') ↔
        (∃ k, f j ≤ k ∧ a.pol Mode.angle τ k)
      constructor
      · intro ⟨j', hj, h⟩
        refine ⟨f j', hf.mono' hj, ?_⟩
        rcases hf.step j' with e | e
        · exact ((ih Mode.angle j').2.2 e).2 h
        · exact ((ih Mode.angle j').2.1 e).1 h
      · intro ⟨k, hk, h⟩
        obtain ⟨j', hj, h1, h2⟩ := hf.last_at hk
        refine ⟨j', hj, ((ih Mode.angle j').2.1 (by omega)).2 ?_⟩
        rw [h1]; exact h
    exact ⟨fun _ => F m, fun _ => F m, fun _ => ⟨(F Mode.framed).2, (F Mode.angle).1⟩⟩

/-- THE POLARITY THEOREM: with the polarity rule, a formula whose reads are each under
an operator has the same value on the states of the instance `τ` and on `τ` with steps of
other instances put between its steps (`Stretch`). -/
theorem D22_polarity {f : Nat → Nat} (hf : Stretch f) (τ : Nat → β) (φ : TF β)
    (hc : φ.closed) (m : Mode) : φ.pol m (fun i => τ (f i)) 0 ↔ φ.pol m τ 0 := by
  have h := (pol_stretch hf τ φ m 0).1 hc
  rw [hf.zero] at h
  exact h

/-- On a behaviour where each step changes the state (the cell's own steps), the polarity
rule and the raw reading agree. -/
theorem pol_eq_raw (τ : Nat → β) (hch : ∀ i, τ (i + 1) ≠ τ i) (φ : TF β) :
    ∀ (m : Mode) (i : Nat), φ.pol m τ i ↔ φ.uni (fun P => P) τ i := by
  induction φ with
  | st q => exact fun _ _ => Iff.rfl
  | act P =>
    intro m i
    cases m with
    | framed =>
      show (τ (i + 1) = τ i ∨ P (τ i) (τ (i + 1))) ↔ P (τ i) (τ (i + 1))
      exact ⟨fun h => h.resolve_left (hch i), Or.inr⟩
    | angle =>
      show (τ (i + 1) ≠ τ i ∧ P (τ i) (τ (i + 1))) ↔ P (τ i) (τ (i + 1))
      exact ⟨fun h => h.2, fun h => ⟨hch i, h⟩⟩
  | and a b iha ihb => exact fun m i => and_congr (iha m i) (ihb m i)
  | or a b iha ihb => exact fun m i => or_congr (iha m i) (ihb m i)
  | always a ih =>
    intro m i
    show (∀ j, i ≤ j → a.pol Mode.framed τ j) ↔ (∀ j, i ≤ j → a.uni (fun P => P) τ j)
    exact ⟨fun h j hj => (ih Mode.framed j).1 (h j hj),
      fun h j hj => (ih Mode.framed j).2 (h j hj)⟩
  | eventually a ih =>
    intro m i
    show (∃ j, i ≤ j ∧ a.pol Mode.angle τ j) ↔ (∃ j, i ≤ j ∧ a.uni (fun P => P) τ j)
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (ih Mode.angle j).1 h⟩,
      fun ⟨j, hj, h⟩ => ⟨j, hj, (ih Mode.angle j).2 h⟩⟩

/-- The polarity rule gives the cell's own meaning: when `τ` is a behaviour of the cell
where each step changes its state, the formula read with the polarity rule on `τ` with steps
of other instances between (`Stretch`) has the value of the formula as written (raw) on
`τ`. -/
theorem D22_polarity_is_cell_meaning {f : Nat → Nat} (hf : Stretch f) (τ : Nat → β)
    (hch : ∀ i, τ (i + 1) ≠ τ i) (φ : TF β) (hc : φ.closed) (m : Mode) :
    φ.pol m (fun i => τ (f i)) 0 ↔ φ.uni (fun P => P) τ 0 :=
  (D22_polarity hf τ φ hc m).trans (pol_eq_raw τ hch φ m 0)

/-- The order of the readings on a whole formula: all reads angle implies the polarity
rule, and the polarity rule implies all reads framed. So the framed reading of main can give
a Holds that the rule does not give, and never a failure that the rule does not give. -/
theorem D22_sandwich (τ : Nat → β) (φ : TF β) :
    ∀ (m : Mode) (i : Nat),
      (φ.uni angleStep τ i → φ.pol m τ i) ∧ (φ.pol m τ i → φ.uni framedStep τ i) := by
  induction φ with
  | st q => exact fun _ _ => ⟨fun h => h, fun h => h⟩
  | act P =>
    intro m i
    cases m with
    | framed =>
      exact ⟨fun (h : angleStep P (τ i) (τ (i + 1))) => Or.inr h.2, fun h => h⟩
    | angle =>
      exact ⟨fun h => h, fun (h : angleStep P (τ i) (τ (i + 1))) => Or.inr h.2⟩
  | and a b iha ihb =>
    intro m i
    exact ⟨fun (h : a.uni angleStep τ i ∧ b.uni angleStep τ i) =>
        ⟨(iha m i).1 h.1, (ihb m i).1 h.2⟩,
      fun (h : a.pol m τ i ∧ b.pol m τ i) => ⟨(iha m i).2 h.1, (ihb m i).2 h.2⟩⟩
  | or a b iha ihb =>
    intro m i
    exact ⟨fun (h : a.uni angleStep τ i ∨ b.uni angleStep τ i) =>
        Or.imp (iha m i).1 (ihb m i).1 h,
      fun (h : a.pol m τ i ∨ b.pol m τ i) => Or.imp (iha m i).2 (ihb m i).2 h⟩
  | always a ih =>
    intro m i
    exact ⟨fun (h : ∀ j, i ≤ j → a.uni angleStep τ j) j hj => (ih Mode.framed j).1 (h j hj),
      fun (h : ∀ j, i ≤ j → a.pol Mode.framed τ j) j hj => (ih Mode.framed j).2 (h j hj)⟩
  | eventually a ih =>
    intro m i
    exact ⟨fun (h : ∃ j, i ≤ j ∧ a.uni angleStep τ j) =>
        let ⟨j, hj, hh⟩ := h; ⟨j, hj, (ih Mode.angle j).1 hh⟩,
      fun (h : ∃ j, i ≤ j ∧ a.pol Mode.angle τ j) =>
        let ⟨j, hj, hh⟩ := h; ⟨j, hj, (ih Mode.angle j).2 hh⟩⟩

/-- Each state two times: one step of another instance after each step of this one. -/
theorem half_stretch : Stretch (fun i => i / 2) :=
  ⟨rfl, fun j => by show (j + 1) / 2 = j / 2 ∨ (j + 1) / 2 = j / 2 + 1; omega,
    fun j => ⟨2, by show j / 2 < (j + 2) / 2; omega⟩⟩

/-- `invariant shrinks { n' < n }`. -/
def shrinks : Nat → Nat → Prop := fun n m => m < n

/-- Each other reading breaks: on the behaviour 0, 1, 2, ... of the counter and on the
same behaviour with one step of another instance after each step (`i / 2`):
(1) `always { eventually { shrinks } }` read framed fails on the first and HOLDS on the
second; (2) `always { grows }` read angle holds on the first and FAILS on the second;
(3) `always { grows }` read raw holds on the first and FAILS on the second;
(4) `always { eventually { n' == n } }` read raw fails on the first and HOLDS on the second. -/
theorem D22_wrong_readings_break :
    (¬ (TF.always (TF.eventually (TF.act shrinks))).uni framedStep (fun i : Nat => i) 0 ∧
      (TF.always (TF.eventually (TF.act shrinks))).uni framedStep (fun i : Nat => i / 2) 0) ∧
    ((TF.always (TF.act grows)).uni angleStep (fun i : Nat => i) 0 ∧
      ¬ (TF.always (TF.act grows)).uni angleStep (fun i : Nat => i / 2) 0) ∧
    ((TF.always (TF.act grows)).uni (fun P => P) (fun i : Nat => i) 0 ∧
      ¬ (TF.always (TF.act grows)).uni (fun P => P) (fun i : Nat => i / 2) 0) ∧
    (¬ (TF.always (TF.eventually (TF.act (fun n m : Nat => m = n)))).uni (fun P => P)
        (fun i : Nat => i) 0 ∧
      (TF.always (TF.eventually (TF.act (fun n m : Nat => m = n)))).uni (fun P => P)
        (fun i : Nat => i / 2) 0) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · have h' : ∀ j : Nat, 0 ≤ j → ∃ k : Nat, j ≤ k ∧ (k + 1 = k ∨ k + 1 < k) := h
    obtain ⟨k, _, hk⟩ := h' 0 (Nat.le_refl 0)
    omega
  · show ∀ j : Nat, 0 ≤ j → ∃ k : Nat, j ≤ k ∧ ((k + 1) / 2 = k / 2 ∨ (k + 1) / 2 < k / 2)
    intro j _
    exact ⟨2 * j, by omega, Or.inl (by omega)⟩
  · show ∀ j : Nat, 0 ≤ j → (j + 1 ≠ j ∧ j < j + 1)
    intro j _
    exact ⟨by omega, by omega⟩
  · have h' : ∀ j : Nat, 0 ≤ j → ((j + 1) / 2 ≠ j / 2 ∧ j / 2 < (j + 1) / 2) := h
    have h0 := (h' 0 (Nat.le_refl 0)).2
    omega
  · show ∀ j : Nat, 0 ≤ j → j < j + 1
    intro j _
    omega
  · have h' : ∀ j : Nat, 0 ≤ j → j / 2 < (j + 1) / 2 := h
    have h0 := h' 0 (Nat.le_refl 0)
    omega
  · have h' : ∀ j : Nat, 0 ≤ j → ∃ k : Nat, j ≤ k ∧ k + 1 = k := h
    obtain ⟨k, _, hk⟩ := h' 0 (Nat.le_refl 0)
    omega
  · show ∀ j : Nat, 0 ≤ j → ∃ k : Nat, j ≤ k ∧ (k + 1) / 2 = k / 2
    intro j _
    exact ⟨2 * j, by omega, by omega⟩

/-! ## A binder of a step value

`let d = n' - n`, `any k in {n' - n} { ... }`, `if n' == n { ... } else { ... }`: the bound
value reads the state after the step. A part of the scope that reads the bound name has no
prime in its own text (`d == 0`), and it is still a function of the step. -/

/-- The scope of a binder of a value `d : γ`, with no temporal operator. `st q` is a part
with no prime in its own text: it reads `d` and the state (`d == 0`). `act P` is a part
that reads `d` and the step. -/
inductive BF (γ β : Type) : Type where
  | st (q : γ → β → Prop) : BF γ β
  | act (P : γ → β → β → Prop) : BF γ β
  | and (a b : BF γ β) : BF γ β
  | or (a b : BF γ β) : BF γ β

/-- The scope as written, with the bound name at the value `d`, on the step `s -> t`. -/
def BF.holds {γ : Type} : BF γ β → γ → β → β → Prop
  | .st q, d, s, _ => q d s
  | .act P, d, s, t => P d s t
  | .and a b, d, s, t => a.holds d s t ∧ b.holds d s t
  | .or a b, d, s, t => a.holds d s t ∨ b.holds d s t

/-- The scope after the substitution of the step value `v` for the bound name: each part
reads the step, the part with no prime in its own text too. -/
def BF.subst {γ : Type} (v : β → β → γ) : BF γ β → TF β
  | .st q => .act (fun s t => q (v s t) s)
  | .act P => .act (fun s t => P (v s t) s t)
  | .and a b => .and (a.subst v) (b.subst v)
  | .or a b => .or (a.subst v) (b.subst v)

/-- The reading of the code (`src/modules/temporal_reads.rs`, `binds_step_value`): the
binder with its whole scope is one step formula. -/
def BF.whole {γ : Type} (v : β → β → γ) (φ : BF γ β) : TF β :=
  .act (fun s t => φ.holds (v s t) s t)

/-- The substitution is the meaning of the binder: read as written (raw), the formula after
the substitution is the scope at the value of the step. -/
theorem BF.subst_raw {γ : Type} (v : β → β → γ) (τ : Nat → β) (φ : BF γ β) :
    ∀ i : Nat, (φ.subst v).uni (fun P => P) τ i ↔
      φ.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1)) := by
  induction φ with
  | st q => exact fun _ => Iff.rfl
  | act P => exact fun _ => Iff.rfl
  | and a b iha ihb =>
    intro i
    show ((a.subst v).uni (fun P => P) τ i ∧ (b.subst v).uni (fun P => P) τ i) ↔
      (a.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1)) ∧
        b.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1)))
    exact and_congr (iha i) (ihb i)
  | or a b iha ihb =>
    intro i
    show ((a.subst v).uni (fun P => P) τ i ∨ (b.subst v).uni (fun P => P) τ i) ↔
      (a.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1)) ∨
        b.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1)))
    exact or_congr (iha i) (ihb i)

/-- The induction of `BF.pol_bind_act`: the polarity rule on the formula after the
substitution is one read of the whole scope. -/
theorem BF.pol_subst {γ : Type} (v : β → β → γ) (τ : Nat → β) (φ : BF γ β) :
    ∀ (m : Mode) (i : Nat), (φ.subst v).pol m τ i ↔
      m.rd (fun s t => φ.holds (v s t) s t) (τ i) (τ (i + 1)) := by
  induction φ with
  | st q => exact fun _ _ => Iff.rfl
  | act P => exact fun _ _ => Iff.rfl
  | and a b iha ihb =>
    intro m i
    cases m with
    | framed =>
      have ha : (a.subst v).pol Mode.framed τ i ↔
          (τ (i + 1) = τ i ∨ a.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))) :=
        iha Mode.framed i
      have hb : (b.subst v).pol Mode.framed τ i ↔
          (τ (i + 1) = τ i ∨ b.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))) :=
        ihb Mode.framed i
      show ((a.subst v).pol Mode.framed τ i ∧ (b.subst v).pol Mode.framed τ i) ↔
        (τ (i + 1) = τ i ∨ (a.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1)) ∧
          b.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))))
      constructor
      · intro h
        rcases ha.1 h.1 with e | pa
        · exact Or.inl e
        · rcases hb.1 h.2 with e | pb
          · exact Or.inl e
          · exact Or.inr ⟨pa, pb⟩
      · intro h
        rcases h with e | p
        · exact ⟨ha.2 (Or.inl e), hb.2 (Or.inl e)⟩
        · exact ⟨ha.2 (Or.inr p.1), hb.2 (Or.inr p.2)⟩
    | angle =>
      have ha : (a.subst v).pol Mode.angle τ i ↔
          (τ (i + 1) ≠ τ i ∧ a.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))) :=
        iha Mode.angle i
      have hb : (b.subst v).pol Mode.angle τ i ↔
          (τ (i + 1) ≠ τ i ∧ b.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))) :=
        ihb Mode.angle i
      show ((a.subst v).pol Mode.angle τ i ∧ (b.subst v).pol Mode.angle τ i) ↔
        (τ (i + 1) ≠ τ i ∧ (a.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1)) ∧
          b.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))))
      constructor
      · intro h
        exact ⟨(ha.1 h.1).1, (ha.1 h.1).2, (hb.1 h.2).2⟩
      · intro h
        exact ⟨ha.2 ⟨h.1, h.2.1⟩, hb.2 ⟨h.1, h.2.2⟩⟩
  | or a b iha ihb =>
    intro m i
    cases m with
    | framed =>
      have ha : (a.subst v).pol Mode.framed τ i ↔
          (τ (i + 1) = τ i ∨ a.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))) :=
        iha Mode.framed i
      have hb : (b.subst v).pol Mode.framed τ i ↔
          (τ (i + 1) = τ i ∨ b.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))) :=
        ihb Mode.framed i
      show ((a.subst v).pol Mode.framed τ i ∨ (b.subst v).pol Mode.framed τ i) ↔
        (τ (i + 1) = τ i ∨ (a.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1)) ∨
          b.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))))
      constructor
      · intro h
        rcases h with h | h
        · rcases ha.1 h with e | pa
          · exact Or.inl e
          · exact Or.inr (Or.inl pa)
        · rcases hb.1 h with e | pb
          · exact Or.inl e
          · exact Or.inr (Or.inr pb)
      · intro h
        rcases h with e | pa | pb
        · exact Or.inl (ha.2 (Or.inl e))
        · exact Or.inl (ha.2 (Or.inr pa))
        · exact Or.inr (hb.2 (Or.inr pb))
    | angle =>
      have ha : (a.subst v).pol Mode.angle τ i ↔
          (τ (i + 1) ≠ τ i ∧ a.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))) :=
        iha Mode.angle i
      have hb : (b.subst v).pol Mode.angle τ i ↔
          (τ (i + 1) ≠ τ i ∧ b.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))) :=
        ihb Mode.angle i
      show ((a.subst v).pol Mode.angle τ i ∨ (b.subst v).pol Mode.angle τ i) ↔
        (τ (i + 1) ≠ τ i ∧ (a.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1)) ∨
          b.holds (v (τ i) (τ (i + 1))) (τ i) (τ (i + 1))))
      constructor
      · intro h
        rcases h with h | h
        · exact ⟨(ha.1 h).1, Or.inl (ha.1 h).2⟩
        · exact ⟨(hb.1 h).1, Or.inr (hb.1 h).2⟩
      · intro h
        rcases h.2 with pa | pb
        · exact Or.inl (ha.2 ⟨h.1, pa⟩)
        · exact Or.inr (hb.2 ⟨h.1, pb⟩)

/-- THE BINDER RULE: the reading commutes with the substitution of a bound step value. The
polarity rule on the formula after the substitution (each part a read of the step) is the
polarity rule on the binder with its whole scope as one step formula: "unchanged, or the
scope" under `always`, "changed, and the scope" under `eventually`. So the code reads the
whole scope as one step formula. -/
theorem BF.pol_bind_act {γ : Type} (v : β → β → γ) (τ : Nat → β) (φ : BF γ β) (m : Mode)
    (i : Nat) : (φ.subst v).pol m τ i ↔ (φ.whole v).pol m τ i :=
  BF.pol_subst v τ φ m i

/-- `any k in {n' - n} { k == 0 }`: the scope `k == 0` has no prime in its own text. -/
def diffZero : BF Nat Nat := .st (fun d _ => d = 0)

/-- A bound step value read raw breaks (the fault before the binder rule): on the behaviour
0, 1, 2, ... of the counter and on the same behaviour with one step of another instance
after each step (`i / 2`), `always { eventually { any k in {n' - n} { k == 0 } } }` read
as written fails on the first and HOLDS on the second. Read by the binder rule it fails on
both. -/
theorem D22_bound_value_raw_breaks :
    (¬ (TF.always (TF.eventually (diffZero.subst (fun n m : Nat => m - n)))).uni (fun P => P)
        (fun i : Nat => i) 0 ∧
      (TF.always (TF.eventually (diffZero.subst (fun n m : Nat => m - n)))).uni (fun P => P)
        (fun i : Nat => i / 2) 0) ∧
    ¬ (TF.always (TF.eventually (diffZero.whole (fun n m : Nat => m - n)))).pol Mode.framed
        (fun i : Nat => i) 0 ∧
    ¬ (TF.always (TF.eventually (diffZero.whole (fun n m : Nat => m - n)))).pol Mode.framed
        (fun i : Nat => i / 2) 0 := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · have h' : ∀ j : Nat, 0 ≤ j → ∃ k : Nat, j ≤ k ∧ k + 1 - k = 0 := h
    obtain ⟨k, _, hk⟩ := h' 0 (Nat.le_refl 0)
    omega
  · show ∀ j : Nat, 0 ≤ j → ∃ k : Nat, j ≤ k ∧ (k + 1) / 2 - k / 2 = 0
    intro j _
    exact ⟨2 * j, by omega, by omega⟩
  · have h' : ∀ j : Nat, 0 ≤ j → ∃ k : Nat, j ≤ k ∧ (k + 1 ≠ k ∧ k + 1 - k = 0) := h
    obtain ⟨k, _, _, hk⟩ := h' 0 (Nat.le_refl 0)
    omega
  · have h' : ∀ j : Nat, 0 ≤ j →
        ∃ k : Nat, j ≤ k ∧ ((k + 1) / 2 ≠ k / 2 ∧ (k + 1) / 2 - k / 2 = 0) := h
    obtain ⟨k, _, hne, hk⟩ := h' 0 (Nat.le_refl 0)
    omega

/-- The limit of the binder rule: a part of the scope that does not read the bound name is
a part of the one step formula too. So `let d = n' - n` with the scope `q || P(d)` is not
the formula `q || P(n' - n)` written with no `let`, where `q` is a state predicate with its
own reading: on a step that leaves the instance unchanged, under `eventually`, the first is
false and the second is `q`. -/
theorem D22_scope_is_not_inline :
    (TF.or (TF.st (fun _ : Nat => True)) (TF.act (fun _ _ : Nat => False))).pol Mode.angle
        (fun _ => 0) 0 ∧
      ¬ ((BF.or (BF.st (fun _ _ => True)) (BF.act (fun _ _ _ => False)) : BF Nat Nat).whole
        (fun _ _ => 0)).pol Mode.angle (fun _ => 0) 0 := by
  refine ⟨?_, fun h => ?_⟩
  · show True ∨ ((0 : Nat) ≠ 0 ∧ False)
    exact Or.inl trivial
  · have h' : (0 : Nat) ≠ 0 ∧ (True ∨ False) := h
    exact h'.1 rfl

end Polarity

end Talia
