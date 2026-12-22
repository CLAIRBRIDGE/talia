import Talia.View.Examples

/-!
# View safety: step checks and action tests need R7

The code checks a step invariant only on a step that changes some variable, the hidden
ones too. An action named in a step invariant or in an action constraint tests the
exact step, so it reads the frame of the action: every variable that the action does
not write must be unchanged, the hidden ones too (`Model.lean`). The three gap fixtures
(`tests/fixtures/view-safety/gaps/`), as models:

- `step_change.tal` (`mc`): `reset` writes the hidden y to 0; the step invariant
  `x_moves { x' != x }` reads only x.
- `action_frame.tal` (`mf`): `go` writes x and the hidden y; the step invariant
  `never_probe { !probe }` names the action `probe`, which writes only x.
- `action_constraint_frame.tal` (`ma`): `go` writes x and the hidden y; the spec has
  `action constraint !probe`.

Each one meets R1, R2, R3, R4, R5, R6 and R8, breaks R7, and gives a different verdict
with the view `x` than without it, on a complete search. So the view is not safe, and
the safety theorem without R7 for step checks (the theorem of this model before the
change) is false: `old_rule_safe_safety_false`. `Soundness.rule_safe_safety` has R7 as a
hypothesis when the spec has a step invariant or an action constraint that names an
action, and holds.

A weaker condition: `Soundness.rule_safe_safety_weak` needs only R7w (a step that
changes no shown variable changes no variable) for a step invariant that names no
action. `mc` breaks R7w (`r7w_needed`). `mf` and `ma` meet R7w (`go` also changes x), so
R7w is not enough for an action test (`r7w_not_enough_for_test_in_inv`,
`r7w_not_enough_for_test_in_cons`).
-/

set_option linter.unusedSectionVars false

namespace Talia.View.StepChecks

open Talia.View Talia.View.Examples

/-! ## `step_change.tal`: a step invariant on a step that changes only hidden state

```
state x: 0..1
state y: Int            // init chooses y in {0, 1}
action reset { y = 0 }
step { reset }
invariant x_moves { x' != x }
view v = x
```
From (0, 1) the step of `reset` changes y, so `x_moves` is checked and is false. From
the kept (0, 0) the step changes nothing and is not checked. -/

/-- The fact `()`: `x_moves` is false on the step (x' = x). -/
def mc : Model Var2 Nat Unit Unit Unit Unit Empty Empty Unit where
  init s := s = st 0 0 ∨ s = st 0 1
  enabled _ _ := True
  err _ _ := none
  write _ _ v := match v with
    | .x => none
    | .y => some 0
  prop _ := ()
  stepProp _ _ _ _ := ()
  stepInv s _ t _ _ := t .x = s .x
  ty _ _ := True
  cons _ := true
  acons _ _ _ _ := true
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard a _ := nomatch a
  testWrite a _ _ := nomatch a

/-- The step check of `x_moves`: no step has the fact "`x_moves` is false". -/
def xMoves (_ : SafeNodeObs Unit Unit Unit) (e : SafeEdgeObs Unit Unit) : Prop :=
  ¬ e.stepCheck ()

/-- k0 is a complete search of mc with the view x.
Test: none of its own; a step of `step_change_unsafe`. -/
theorem mc_search : mc.graph.Search (key vx) k0 where
  gen := k0_gen (.inl rfl) rfl
  unique := k0_unique
  init_closed := k0_init_closed (fun _ h => h) fun _ => rfl
  step_closed := by
    intro g hg e t he
    simp only [k0, List.mem_cons, List.mem_nil_iff, or_false] at hg
    subst hg
    have he : mc.Edge _ _ _ := he
    rcases he with ⟨_, rfl⟩ | ⟨l, _, _, _, rfl, _⟩
    · exact ⟨_, by simp [k0], rfl⟩
    · exact ⟨(st 0 0, false), by simp [k0], key_eq rfl (by simp [vx, Model.succ, mc, st])⟩

/-- mc breaks the step invariant `x_moves`.
Test: none of its own; a step of `step_change_unsafe`. -/
theorem mc_model : ¬ mc.safetyGraph.StepCheck xMoves := by
  intro h
  have hr : mc.safetyGraph.Reach (st 0 1, false) :=
    Graph.reach_map.mpr (.init ⟨.inr rfl, rfl⟩)
  have he : mc.safetyGraph.step (st 0 1, false) (EdgeObs.safe (mc.stepObs (st 0 1) ()))
      (mc.succ (st 0 1) (), mc.stopAfter (st 0 1) ()) := ⟨_, mc.edge_step trivial rfl, rfl⟩
  exact h _ _ _ hr he ⟨⟨.y, by show (1 : Nat) ≠ 0; decide⟩, rfl⟩

/-- The search graph of mc meets `x_moves`.
Test: none of its own; a step of `step_change_unsafe`. -/
theorem mc_keep : (mc.safetyGraph.keep (key vx) k0).StepCheck xMoves := by
  intro n e n' _ ⟨hg, t, ⟨e0, he0, he⟩, _, _⟩
  subst he
  simp only [k0, List.mem_cons, List.mem_nil_iff, or_false] at hg
  subst hg
  have he0 : mc.Edge _ _ _ := he0
  rcases he0 with ⟨rfl, _⟩ | ⟨l, _, _, _, _, rfl⟩
  · intro h
    exact h
  · intro ⟨⟨v, hv⟩, _⟩
    apply hv
    cases v <;> rfl

/-- The view x of mc is not safe.
Test: none of its own; a step of `step_change_unsafe`. -/
theorem mc_unsafe : ¬ mc.safetyGraph.SafeKey (key vx) :=
  mc.not_safe_of_stepCheck mc_search fun hiff => mc_model (hiff.mpr mc_keep)

/-- mc meets R1 to R6 and R8, and breaks R7 and R7w.
Test: none of its own; a step of `step_change_unsafe`. -/
theorem mc_rule :
    R1 (vx (Val := Nat)) onlyX ∧ R2 mc noVars ∧ R3 mc (Shown onlyX noVars) ∧
    R4 mc (Shown onlyX noVars) ∧ R5 mc (Shown onlyX noVars) ∧ R6 mc (Shown onlyX noVars) ∧
    R8 mc (Shown onlyX noVars) ∧ NoTestInCons mc ∧ NoTestInInv mc ∧ ¬ NoStepInv mc ∧
    ¬ R7 mc (Shown onlyX noVars) ∧ ¬ R7w mc (Shown onlyX noVars) := by
  refine ⟨vx_r1, ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, ?_, fun a => a.elim, fun a => a.elim⟩,
    fun _ _ _ _ => ⟨Iff.rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, fun _ _ _ => trivial,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun h => h (), ?_, ?_⟩
  · intro s t _ s' t' _ h h'
    show (fun _ => s' .x = s .x) = (fun _ => t' .x = t .x)
    rw [agreeX h, agreeX h']
  · intro h
    have := h (st 0 1) () .y (by intro h; rcases h with h | h <;> cases h) trivial
    exact absurd this (by decide)
  · intro h
    have hx : ∀ v, Shown onlyX noVars v → mc.succ (st 0 1) () v = st 0 1 v := by
      intro v hv
      rcases hv with rfl | hv
      · rfl
      · exact hv.elim
    exact absurd (h (st 0 1) () trivial hx .y) (by decide)

/-- `step_change.tal`: the rule without R7 for a step invariant accepts the view `x`,
and the view is not safe: the model breaks `x_moves`, the search with the view does
not.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/step_change.tal and step_change_by_name.tal. -/
theorem step_change_unsafe :
    R1 (vx (Val := Nat)) onlyX ∧ R2 mc noVars ∧ R3 mc (Shown onlyX noVars) ∧
    R4 mc (Shown onlyX noVars) ∧ R5 mc (Shown onlyX noVars) ∧ R6 mc (Shown onlyX noVars) ∧
    R8 mc (Shown onlyX noVars) ∧ ¬ R7 mc (Shown onlyX noVars) ∧
    mc.graph.Search (key vx) k0 ∧ ¬ mc.safetyGraph.StepCheck xMoves ∧
    (mc.safetyGraph.keep (key vx) k0).StepCheck xMoves ∧ ¬ mc.safetyGraph.SafeKey (key vx) :=
  let ⟨h1, h2, h3, h4, h5, h6, h8, _, _, _, h7, _⟩ := mc_rule
  ⟨h1, h2, h3, h4, h5, h6, h8, h7, mc_search, mc_model, mc_keep, mc_unsafe⟩

/-- R7w is needed in `rule_safe_safety_weak`: `mc` has a step invariant that names no
action, meets every other condition, breaks R7w, and is not safe.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/step_change.tal. -/
theorem r7w_needed :
    NoTestInInv mc ∧ NoTestInCons mc ∧ ¬ R7w mc (Shown onlyX noVars) ∧
    ¬ mc.safetyGraph.SafeKey (key vx) :=
  let ⟨_, _, _, _, _, _, _, hc, hi, _, _, hw⟩ := mc_rule
  ⟨hi, hc, hw, mc_unsafe⟩

/-- The safety theorem of this model before the change (R1, R2, R3, R4, R5 and R8, with
no R7 for a step check) is false.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/step_change.tal. -/
theorem old_rule_safe_safety_false :
    ¬ ∀ (M : Model Var2 Nat Unit Unit Unit Unit Empty Empty Unit) (V : (Var2 → Nat) → Nat)
      (vv cv : Var2 → Prop), R1 V vv → R2 M cv → R3 M (Shown vv cv) → R4 M (Shown vv cv) →
      R5 M (Shown vv cv) → R8 M (Shown vv cv) → M.safetyGraph.SafeKey (key V) := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, _, h8, _⟩ := mc_rule
  exact mc_unsafe (h mc vx onlyX noVars h1 h2 h3 h4 h5 h8)

/-! ## `action_frame.tal`: an action named in a step invariant reads its frame

```
state x: 0..1
state y: Int            // init chooses y in {0, 1}
action go { require x == 0; x = 1; y = 1 }
action probe { require x == 0; x = 1 }
step { choose { go; next {} } }
invariant never_probe { !probe }
view v = x
```
From (0, 1) the step of `go` leaves y at 1, so it is a step of `probe`: `never_probe` is
false. From the kept (0, 0) it changes y, so it is not a step of `probe`. -/

inductive Act where
  | go
  | idle

/-- The test `()` is `probe`. The fact `()`: `never_probe` is false (the step is a step
of `probe`). -/
def mf : Model Var2 Nat Act Unit Unit Unit Empty Unit Unit where
  init s := s = st 0 0 ∨ s = st 0 1
  enabled s l := match l with
    | .go => s .x = 0
    | .idle => True
  err _ _ := none
  write _ l _ := match l with
    | .go => some 1
    | .idle => none
  prop _ := ()
  stepProp _ _ _ _ := ()
  stepInv _ _ _ τ _ := τ ()
  ty _ _ := True
  cons _ := true
  acons _ _ _ _ := true
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard _ s := s .x = 0
  testWrite _ _ v := match v with
    | .x => some 1
    | .y => none

/-- The step check of `never_probe`. -/
def neverProbe (_ : SafeNodeObs Unit Act Unit) (e : SafeEdgeObs Act Unit) : Prop :=
  ¬ e.stepCheck ()

def kf : List (Node Var2 Nat) := [(st 0 0, false), (st 1 1, false)]

/-- kf is a complete search of mf with the view x.
Test: none of its own; a step of `action_frame_unsafe`. -/
theorem mf_search : mf.graph.Search (key vx) kf where
  gen i h := match i, h with
    | 0, _ => .inl ⟨.inl rfl, rfl⟩
    | 1, _ => .inr ⟨0, by decide, by decide,
        edge_to (l := Act.go) (by exact rfl) rfl (by funext v; cases v <;> rfl) rfl⟩
    | n + 2, h => by
      exfalso
      simp only [kf, List.length_cons, List.length_nil] at h <;> omega
  unique a ha b hb hk := by
    simp only [kf, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | cases hk
  init_closed := by
    intro ⟨s, b⟩ ⟨hs, hb⟩
    change b = false at hb
    subst hb
    change s = st 0 0 ∨ s = st 0 1 at hs
    rcases hs with rfl | rfl
    · exact ⟨(st 0 0, false), by simp [kf], rfl⟩
    · exact ⟨(st 0 0, false), by simp [kf], rfl⟩
  step_closed := by
    intro g hg e t he
    simp only [kf, List.mem_cons, List.mem_nil_iff, or_false] at hg
    have he : mf.Edge _ _ _ := he
    rcases hg with rfl | rfl <;> rcases he with ⟨_, rfl⟩ | ⟨l, _, hen, _, rfl, _⟩
    · exact ⟨_, by simp [kf], rfl⟩
    · cases l
      · exact ⟨(st 1 1, false), by simp [kf], key_eq rfl (by simp [vx, Model.succ, mf, st])⟩
      · exact ⟨(st 0 0, false), by simp [kf], key_eq rfl (by simp [vx, Model.succ, mf, st])⟩
    · exact ⟨_, by simp [kf], rfl⟩
    · cases l
      · exact absurd (show (1 : Nat) = 0 from hen) (by decide)
      · exact ⟨(st 1 1, false), by simp [kf], key_eq rfl (by simp [vx, Model.succ, mf, st])⟩

/-- mf breaks the step invariant `never_probe`.
Test: none of its own; a step of `action_frame_unsafe`. -/
theorem mf_model : ¬ mf.safetyGraph.StepCheck neverProbe := by
  intro h
  have hr : mf.safetyGraph.Reach (st 0 1, false) :=
    Graph.reach_map.mpr (.init ⟨.inr rfl, rfl⟩)
  have he : mf.safetyGraph.step (st 0 1, false) (EdgeObs.safe (mf.stepObs (st 0 1) .go))
      (mf.succ (st 0 1) .go, mf.stopAfter (st 0 1) .go) :=
    ⟨_, mf.edge_step (s := st 0 1) (l := Act.go) rfl rfl, rfl⟩
  have hframe : ∀ v, mf.succ (st 0 1) .go v = (mf.testWrite () (st 0 1) v).getD (st 0 1 v) := by
    intro v
    cases v <;> rfl
  exact h _ _ _ hr he ⟨⟨.x, by show (0 : Nat) ≠ 1; decide⟩, (rfl : (st 0 1) .x = 0), hframe⟩

/-- The search graph of mf meets `never_probe`.
Test: none of its own; a step of `action_frame_unsafe`. -/
theorem mf_keep : (mf.safetyGraph.keep (key vx) kf).StepCheck neverProbe := by
  intro n e n' _ ⟨hg, t, ⟨e0, he0, he⟩, _, _⟩
  subst he
  simp only [kf, List.mem_cons, List.mem_nil_iff, or_false] at hg
  have he0 : mf.Edge _ _ _ := he0
  rcases hg with rfl | rfl <;> rcases he0 with ⟨rfl, _⟩ | ⟨l, _, hen, _, _, rfl⟩
  · intro h
    exact h
  · cases l
    · intro ⟨_, _, hw⟩
      exact absurd (hw .y) (by show ¬ ((1 : Nat) = 0); decide)
    · intro ⟨⟨v, hv⟩, _⟩
      exact hv rfl
  · intro h
    exact h
  · cases l
    · exact absurd (show (1 : Nat) = 0 from hen) (by decide)
    · intro ⟨⟨v, hv⟩, _⟩
      exact hv rfl

/-- The view x of mf is not safe.
Test: none of its own; a step of `action_frame_unsafe`. -/
theorem mf_unsafe : ¬ mf.safetyGraph.SafeKey (key vx) :=
  mf.not_safe_of_stepCheck mf_search fun hiff => mf_model (hiff.mpr mf_keep)

/-- mf meets R1 to R6, R8 and R7w, and breaks R7.
Test: none of its own; a step of `action_frame_unsafe`. -/
theorem mf_rule :
    R1 (vx (Val := Nat)) onlyX ∧ R2 mf noVars ∧ R3 mf (Shown onlyX noVars) ∧
    R4 mf (Shown onlyX noVars) ∧ R5 mf (Shown onlyX noVars) ∧ R6 mf (Shown onlyX noVars) ∧
    R8 mf (Shown onlyX noVars) ∧ NoTestInCons mf ∧ R7w mf (Shown onlyX noVars) ∧
    ¬ NoStepInv mf ∧ ¬ R7 mf (Shown onlyX noVars) := by
  refine ⟨vx_r1, ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, ?_, ?_⟩, ?_,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, fun _ _ _ => trivial,
    fun _ _ _ _ _ => rfl, ?_, fun h => h (), ?_⟩
  · intro _ s t h
    refine ⟨?_, fun _ => rfl⟩
    show s .x = 0 ↔ t .x = 0
    rw [agreeX h]
  · intro _ _ v hv
    rw [hidden_y hv]
    rfl
  · intro s t l h
    refine ⟨?_, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    cases l
    · show s .x = 0 ↔ t .x = 0
      rw [agreeX h]
    · exact Iff.rfl
  · intro s l hen hsh v
    cases l
    · exfalso
      have hx : mf.succ s .go .x = s .x := hsh .x (.inl rfl)
      have h0 : s .x = 0 := hen
      have h1 : mf.succ s .go .x = 1 := rfl
      exact absurd (h1.symm.trans (hx.trans h0)) (by decide)
    · rfl
  · intro h
    have := h (st 0 0) .go .y (by intro h; rcases h with h | h <;> cases h) rfl
    exact absurd this (by decide)

/-- `action_frame.tal`: the rule without R7 for a step invariant accepts the view `x`,
and the view is not safe.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/action_frame.tal. -/
theorem action_frame_unsafe :
    R1 (vx (Val := Nat)) onlyX ∧ R2 mf noVars ∧ R3 mf (Shown onlyX noVars) ∧
    R4 mf (Shown onlyX noVars) ∧ R5 mf (Shown onlyX noVars) ∧ R6 mf (Shown onlyX noVars) ∧
    R8 mf (Shown onlyX noVars) ∧ ¬ R7 mf (Shown onlyX noVars) ∧
    mf.graph.Search (key vx) kf ∧ ¬ mf.safetyGraph.StepCheck neverProbe ∧
    (mf.safetyGraph.keep (key vx) kf).StepCheck neverProbe ∧ ¬ mf.safetyGraph.SafeKey (key vx) :=
  let ⟨h1, h2, h3, h4, h5, h6, h8, _, _, _, h7⟩ := mf_rule
  ⟨h1, h2, h3, h4, h5, h6, h8, h7, mf_search, mf_model, mf_keep, mf_unsafe⟩

/-- R7w is not enough for a step invariant that names an action: `mf` meets R7w (`go`
also changes x) and every condition but R7, and is not safe.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/action_frame.tal. -/
theorem r7w_not_enough_for_test_in_inv :
    R7w mf (Shown onlyX noVars) ∧ NoTestInCons mf ∧ ¬ R7 mf (Shown onlyX noVars) ∧
    ¬ mf.safetyGraph.SafeKey (key vx) :=
  let ⟨_, _, _, _, _, _, _, hc, hw, _, h7⟩ := mf_rule
  ⟨hw, hc, h7, mf_unsafe⟩

/-! ## `action_constraint_frame.tal`: an action named in an action constraint reads its
frame

```
state x: 0..2
state y: Int            // init chooses y in {0, 1}
action go { require x == 0; x = 1; y = 0 }
action go_on { require x == 1; x = 2 }
action probe { require x == 0; x = 1 }
step { choose { go; go_on; next {} } }
invariant below_two { x < 2 }
action constraint !probe
view v = x
```
From the kept (0, 0) the step of `go` leaves y at 0, so it is a step of `probe`: the
action constraint stops its target (1, 0), and x = 2 is never reached. From (0, 1) the
step changes y, the target (1, 0) is not stopped, and `go_on` reaches x = 2. -/

inductive Act3 where
  | go
  | goOn
  | idle

/-- The test `()` is `probe`. The action constraint `!probe` is a Boolean of a fact, so
the model chooses its value with `Classical.propDecidable`. -/
noncomputable def ma : Model Var2 Nat Act3 Unit Bool Unit Empty Unit Empty where
  init s := s = st 0 0 ∨ s = st 0 1
  enabled s l := match l with
    | .go => s .x = 0
    | .goOn => s .x = 1
    | .idle => True
  err _ _ := none
  write _ l v := match l with
    | .go => (match v with
      | .x => some 1
      | .y => some 0)
    | .goOn => (match v with
      | .x => some 2
      | .y => none)
    | .idle => none
  prop s := decide (s .x < 2)
  stepProp _ _ _ _ := ()
  stepInv _ _ _ _ j := nomatch j
  ty _ _ := True
  cons _ := true
  acons _ _ _ τ := @decide (¬ τ ()) (Classical.propDecidable _)
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard _ s := s .x = 0
  testWrite _ _ v := match v with
    | .x => some 1
    | .y => none

/-- A step of ma stops its target exactly when it is a step of `probe`.
Test: none of its own; a step of `action_constraint_frame_unsafe`. -/
theorem ma_stop {s : Var2 → Nat} {l : Act3} :
    ma.stopAfter s l = !(@decide (¬ ma.test s (ma.succ s l) ()) (Classical.propDecidable _)) :=
  rfl

/-- A step of ma that is a step of `probe` stops its target.
Test: none of its own; a step of `action_constraint_frame_unsafe`. -/
theorem ma_stop_true {s : Var2 → Nat} {l : Act3}
    (h : ma.testGuard () s ∧ ∀ v, ma.succ s l v = (ma.testWrite () s v).getD (s v)) :
    ma.stopAfter s l = true :=
  ma_stop.trans (congrArg (fun b => !b)
    (@decide_eq_false _ (Classical.propDecidable _) fun h' => h' h))

/-- A step of ma that is not a step of `probe` does not stop its target.
Test: none of its own; a step of `action_constraint_frame_unsafe`. -/
theorem ma_stop_false {s : Var2 → Nat} {l : Act3}
    (h : ¬ (ma.testGuard () s ∧ ∀ v, ma.succ s l v = (ma.testWrite () s v).getD (s v))) :
    ma.stopAfter s l = false :=
  ma_stop.trans (congrArg (fun b => !b) (@decide_eq_true _ (Classical.propDecidable _) h))

/-- The step of `go` from (0, 0) goes to (1, 0).
Test: none of its own; a step of `action_constraint_frame_unsafe`. -/
theorem ma_go00 : ma.succ (st 0 0) .go = st 1 0 := by
  funext v
  cases v <;> rfl

/-- The step of `go` from (0, 0) stops its target.
Test: none of its own; a step of `action_constraint_frame_unsafe`. -/
theorem ma_stop_go00 : ma.stopAfter (st 0 0) .go = true :=
  ma_stop_true (s := st 0 0) (l := .go) ⟨rfl, fun v => by cases v <;> rfl⟩

/-- The idle step from (0, 0) does not stop its target.
Test: none of its own; a step of `action_constraint_frame_unsafe`. -/
theorem ma_stop_idle00 : ma.stopAfter (st 0 0) .idle = false :=
  ma_stop_false (s := st 0 0) (l := .idle) fun ⟨_, hw⟩ => absurd (hw .x) (by show ¬ ((0 : Nat) = 1); decide)

def ka : List (Node Var2 Nat) := [(st 0 0, false), (st 1 0, true)]

/-- ka is a complete search of ma with the view x.
Test: none of its own; a step of `action_constraint_frame_unsafe`. -/
theorem ma_search : ma.graph.Search (key vx) ka where
  gen i h := match i, h with
    | 0, _ => .inl ⟨.inl rfl, rfl⟩
    | 1, _ => .inr ⟨0, by decide, by decide,
        edge_to (l := Act3.go) (by exact rfl) rfl ma_go00 ma_stop_go00⟩
    | n + 2, h => by
      exfalso
      simp only [ka, List.length_cons, List.length_nil] at h <;> omega
  unique a ha b hb hk := by
    simp only [ka, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | cases hk
  init_closed := by
    intro ⟨s, b⟩ ⟨hs, hb⟩
    change b = false at hb
    subst hb
    change s = st 0 0 ∨ s = st 0 1 at hs
    rcases hs with rfl | rfl
    · exact ⟨(st 0 0, false), by simp [ka], rfl⟩
    · exact ⟨(st 0 0, false), by simp [ka], rfl⟩
  step_closed := by
    intro g hg e t he
    simp only [ka, List.mem_cons, List.mem_nil_iff, or_false] at hg
    have he : ma.Edge _ _ _ := he
    rcases hg with rfl | rfl <;> rcases he with ⟨_, rfl⟩ | ⟨l, h2, hen, _, rfl, _⟩
    · exact ⟨_, by simp [ka], rfl⟩
    · cases l
      · refine ⟨(st 1 0, true), by simp [ka], ?_⟩
        show key vx (st 1 0, true) = key vx (ma.succ (st 0 0) .go, ma.stopAfter (st 0 0) .go)
        rw [ma_go00, ma_stop_go00]
      · exact absurd (show (0 : Nat) = 1 from hen) (by decide)
      · refine ⟨(st 0 0, false), by simp [ka], ?_⟩
        show key vx (st 0 0, false) =
          key vx (ma.succ (st 0 0) .idle, ma.stopAfter (st 0 0) .idle)
        rw [ma_stop_idle00, show ma.succ (st 0 0) .idle = st 0 0 from rfl]
    · exact ⟨_, by simp [ka], rfl⟩
    · exact absurd h2 (by decide)

/-- ma reaches x = 2.
Test: none of its own; a step of `action_constraint_frame_unsafe`. -/
theorem ma_bad : ma.safetyGraph.Reachable (fun o => ¬ o.prop = true) := by
  obtain ⟨_, h1⟩ := edge_to (M := ma) (s := st 0 1) (t := st 1 0) (l := .go) (b := false)
    rfl rfl (by funext v; cases v <;> rfl)
    (ma_stop_false (s := st 0 1) (l := .go)
      fun ⟨_, hw⟩ => absurd (hw .y) (by show ¬ ((0 : Nat) = 1); decide))
  obtain ⟨_, h2⟩ := edge_to (M := ma) (s := st 1 0) (t := st 2 0) (l := .goOn) (b := false)
    rfl rfl (by funext v; cases v <;> rfl)
    (ma_stop_false (s := st 1 0) (l := .goOn)
      fun ⟨hg, _⟩ => absurd (show (1 : Nat) = 0 from hg) (by decide))
  exact ⟨(st 2 0, false), Graph.reach_map.mpr (.step (.step (.init (n := (st 0 1, false))
    ⟨.inr rfl, rfl⟩) h1) h2), by show ¬ decide ((2 : Nat) < 2) = true; decide⟩

/-- Each kept node of ma meets x < 2.
Test: none of its own; a step of `action_constraint_frame_unsafe`. -/
theorem ma_keep : (ma.safetyGraph.keep (key vx) ka).Invariant (fun o => o.prop = true) := by
  intro n hn
  have h := Graph.keep_reach_mem hn
  simp only [ka, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl <;> rfl

/-- The view x of ma is not safe.
Test: none of its own; a step of `action_constraint_frame_unsafe`. -/
theorem ma_unsafe : ¬ ma.safetyGraph.SafeKey (key vx) :=
  not_safe ma_search _ ma_bad ma_keep

/-- ma meets R1 to R6, R8 and R7w, and breaks R7.
Test: none of its own; a step of `action_constraint_frame_unsafe`. -/
theorem ma_rule :
    R1 (vx (Val := Nat)) onlyX ∧ R2 ma noVars ∧ R3 ma (Shown onlyX noVars) ∧
    R4 ma (Shown onlyX noVars) ∧ R5 ma (Shown onlyX noVars) ∧ R6 ma (Shown onlyX noVars) ∧
    R8 ma (Shown onlyX noVars) ∧ NoStepInv ma ∧ R7w ma (Shown onlyX noVars) ∧
    ¬ NoTestInCons ma ∧ ¬ R7 ma (Shown onlyX noVars) := by
  refine ⟨vx_r1, ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩,
    ⟨?_, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, ?_, ?_⟩, ?_,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, fun _ _ _ => trivial,
    fun j => j.elim, ?_, ?_, ?_⟩
  · intro s t h
    show decide (s .x < 2) = decide (t .x < 2)
    rw [agreeX h]
  · intro _ s t h
    refine ⟨?_, fun _ => rfl⟩
    show s .x = 0 ↔ t .x = 0
    rw [agreeX h]
  · intro _ _ v hv
    rw [hidden_y hv]
    rfl
  · intro s t l h
    refine ⟨?_, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    cases l
    · show s .x = 0 ↔ t .x = 0
      rw [agreeX h]
    · show s .x = 1 ↔ t .x = 1
      rw [agreeX h]
    · exact Iff.rfl
  · intro s l hen hsh v
    cases l
    · exfalso
      have hx : ma.succ s .go .x = s .x := hsh .x (.inl rfl)
      have h0 : s .x = 0 := hen
      have h1 : ma.succ s .go .x = 1 := rfl
      exact absurd (h1.symm.trans (hx.trans h0)) (by decide)
    · exfalso
      have hx : ma.succ s .goOn .x = s .x := hsh .x (.inl rfl)
      have h0 : s .x = 1 := hen
      have h1 : ma.succ s .goOn .x = 2 := rfl
      exact absurd (h1.symm.trans (hx.trans h0)) (by decide)
    · rfl
  · intro h
    have h1 : ma.acons (st 0 0) .idle (st 0 0) (fun _ => True) = false :=
      @decide_eq_false _ (Classical.propDecidable _) fun h => h trivial
    have h2 : ma.acons (st 0 0) .idle (st 0 0) (fun _ => False) = true :=
      @decide_eq_true _ (Classical.propDecidable _) fun h => h
    have := h (st 0 0) .idle (st 0 0) (fun _ => True) (fun _ => False)
    exact absurd (h1.symm.trans (this.trans h2)) (by decide)
  · intro h
    have := h (st 0 1) .go .y (by intro h; rcases h with h | h <;> cases h) rfl
    exact absurd this (by decide)

/-- `action_constraint_frame.tal`: the rule without R7 for an action constraint that
names an action accepts the view `x`, and the view is not safe.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/action_constraint_frame.tal. -/
theorem action_constraint_frame_unsafe :
    R1 (vx (Val := Nat)) onlyX ∧ R2 ma noVars ∧ R3 ma (Shown onlyX noVars) ∧
    R4 ma (Shown onlyX noVars) ∧ R5 ma (Shown onlyX noVars) ∧ R6 ma (Shown onlyX noVars) ∧
    R8 ma (Shown onlyX noVars) ∧ ¬ R7 ma (Shown onlyX noVars) ∧
    ma.graph.Search (key vx) ka ∧ ma.safetyGraph.Reachable (fun o => ¬ o.prop = true) ∧
    (ma.safetyGraph.keep (key vx) ka).Invariant (fun o => o.prop = true) ∧
    ¬ ma.safetyGraph.SafeKey (key vx) :=
  let ⟨h1, h2, h3, h4, h5, h6, h8, _, _, _, h7⟩ := ma_rule
  ⟨h1, h2, h3, h4, h5, h6, h8, h7, ma_search, ma_bad, ma_keep, ma_unsafe⟩

/-- R7w is not enough for an action constraint that names an action: `ma` has no step
invariant, meets R7w and every condition but R7, and is not safe.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/action_constraint_frame.tal. -/
theorem r7w_not_enough_for_test_in_cons :
    NoStepInv ma ∧ R7w ma (Shown onlyX noVars) ∧ ¬ R7 ma (Shown onlyX noVars) ∧
    ¬ ma.safetyGraph.SafeKey (key vx) :=
  let ⟨_, _, _, _, _, _, _, hs, hw, _, h7⟩ := ma_rule
  ⟨hs, hw, h7, ma_unsafe⟩

end Talia.View.StepChecks
