import Talia.View.Model

/-!
# View safety: the rule R1 to R8, stated on the model, and its soundness

Each condition is stated SEMANTICALLY: "the guard of every action is a function of the
shown part", not "the text of the guard names no hidden variable". The comment of each
condition names the syntactic test of `src/check/view_safety.rs` that is meant to
establish it. R0 (`refines`) is not modelled: the model has no refinement mapping.

`viewVars` are the variables that the view names; `constVars` the hidden variables
that R2 counts as shown. `Shown viewVars constVars` is the shown part.

A step check reads the step invariants only on a step that changes some variable, and
an action test reads the frame of its action (`Model.lean`). Both read a hidden variable
that a step writes. So R7 is a hypothesis of the safety theorem when the spec has a step
invariant (`NoStepInv` is false) or an action constraint that names an action
(`NoTestInCons` is false).

Theorems:

- `rule_safe_safety`: R1, R2, R3, R4, R5, R8, and R7 when the spec has a step invariant
  or an action constraint that names an action, give SAFE for the safety observations.
- `rule_safe_safety_weak`: the same with a weaker condition for a step invariant that
  names no action: R7w (a step that changes no shown variable changes no variable).
- `rule_safe_liveness`: R1, R2, R3, R4, R5, R7, R8 give SAFE for all observations,
  fairness and change included. R6 is NOT a hypothesis: it is not needed.
- `rule_sound_safety`, `rule_sound_liveness`: with any complete search, the verdict of
  every invariant, `reach`, deadlock, type check, error check, step check (and, for the
  second, every temporal property with fairness) is the verdict of the model.
- `R6_body_of_R4_R7`: the parts of R6 about the fair action's body follow from R4 and R7.
-/

set_option linter.unusedSectionVars false

namespace Talia.View

variable {Var Val L E O P F A S W : Type}

def Agree (X : Var → Prop) (s t : Var → Val) : Prop := ∀ v, X v → s v = t v

def Shown (viewVars constVars : Var → Prop) (v : Var) : Prop := viewVars v ∨ constVars v

/-- Agreement on a set of variables is symmetric.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Agree.symm {X : Var → Prop} {s t : Var → Val} (h : Agree X s t) : Agree X t s :=
  fun v hv => (h v hv).symm

/-! ## The conditions -/

/-- R1. Two states with the same view value agree on every variable that the view names.
Code: `one_to_one` accepts only a state variable, a constant, or a tuple or a record
(without `..copy`) of these, through derived names. -/
def R1 (V : (Var → Val) → W) (viewVars : Var → Prop) : Prop :=
  ∀ s t, V s = V t → Agree viewVars s t

/-- R2. No step changes a variable of `constVars`, and all initial states agree on it.
Code: `is_constant`: no action, update, branch or step names it as a write target, and
every `init` writes it once, at the top, from a value that reads no state and no local. -/
def R2 (M : Model Var Val L E O P F A S) (constVars : Var → Prop) : Prop :=
  (∀ s l v, constVars v → M.enabled s l → M.succ s l v = s v) ∧
    (∀ i j, M.init i → M.init j → Agree constVars i j)

/-- R3. Every checked property is a function of the shown part: its state atoms of the
state; its temporal step atoms and its step invariants of the label, the shown part of
the source and of the target, and the value of each action test. An action named as a
test: its guard and the values that it writes are functions of the shown part, and it
writes no hidden variable. The frame of a tested action (the variables that it does not
write) and the change of the state are NOT functions of the shown part; R7 covers them.
Code: the properties that the spec checks, and the action constraints, read only shown
variables through `states_read` (derived values, functions, and the whole declaration of
each action that they name, its write targets too). -/
def R3 (M : Model Var Val L E O P F A S) (sh : Var → Prop) : Prop :=
  (∀ s t, Agree sh s t → M.prop s = M.prop t) ∧
    (∀ s t l s' t' τ, Agree sh s t → Agree sh s' t' →
      M.stepProp s l s' τ = M.stepProp t l t' τ) ∧
    (∀ s t l s' t' τ, Agree sh s t → Agree sh s' t' →
      M.stepInv s l s' τ = M.stepInv t l t' τ) ∧
    (∀ a s t, Agree sh s t → (M.testGuard a s ↔ M.testGuard a t) ∧
      ∀ v, M.testWrite a s v = M.testWrite a t v) ∧
    (∀ a s v, ¬ sh v → M.testWrite a s v = none)

/-- R4. Which labels are enabled (guards, `choose` sets, arguments), the error of each
step, and every value it writes (to any variable, with which variables it writes) are
functions of the shown part. Code: `model_steps` and `body_reads`: each `require`,
`assert`, `let`, `choose` set, argument of a call, write value, write guard and write
index of every action, update, branch and `step` reads only shown variables; a write to
a part of a variable reads the variable. -/
def R4 (M : Model Var Val L E O P F A S) (sh : Var → Prop) : Prop :=
  ∀ s t l, Agree sh s t → (M.enabled s l ↔ M.enabled t l) ∧
    (M.enabled s l → M.err s l = M.err t l ∧ ∀ v, M.write s l v = M.write t l v)

/-- R5. Every `constraint` is a function of the shown part, and every `action
constraint` of the label, the shown part of the source and the target, and the value of
each action test. Code: the reads of each constraint and action constraint of the spec. -/
def R5 (M : Model Var Val L E O P F A S) (sh : Var → Prop) : Prop :=
  (∀ s t, Agree sh s t → M.cons s = M.cons t) ∧
    (∀ s t l s' t' τ, Agree sh s t → Agree sh s' t' → M.acons s l s' τ = M.acons t l t' τ)

/-- R6. Every fairness clause reads only shown variables: its `on` variables are shown,
and the fair action's body reads shown variables and writes no hidden one. Code: the
reads of the clause's target (through the whole action declaration, write targets
included) and its `on` variables. -/
def R6 (M : Model Var Val L E O P F A S) (sh : Var → Prop) : Prop :=
  (∀ c v, M.fairOn c v → sh v) ∧
    (∀ c l, M.fairInst c l → ∀ s t, Agree sh s t → (M.enabled s l ↔ M.enabled t l) ∧
      (M.enabled s l → M.err s l = M.err t l ∧ ∀ v, M.write s l v = M.write t l v)) ∧
    (∀ c l, M.fairInst c l → ∀ s v, ¬ sh v → M.enabled s l → M.succ s l v = s v)

/-- R7 (for a spec with a liveness check, a step invariant, or an action constraint that
names an action). No step changes a hidden variable. Code: no action, update, branch or
step names a hidden variable as a write target. -/
def R7 (M : Model Var Val L E O P F A S) (sh : Var → Prop) : Prop :=
  ∀ s l v, ¬ sh v → M.enabled s l → M.succ s l v = s v

/-- The spec has no step invariant: no fact of a step check. Code: no checked property is
a step invariant (`block_is_step_invariant`: it reads a primed value, tests an action, or
reads a step invariant by name). -/
def NoStepInv (_M : Model Var Val L E O P F A S) : Prop := S → False

/-- No action constraint names an action: each one ignores the action tests. Code:
`expr_tests_action` is false for each action constraint. -/
def NoTestInCons (M : Model Var Val L E O P F A S) : Prop :=
  ∀ s l t τ τ', M.acons s l t τ = M.acons s l t τ'

/-- No step invariant names an action: each one ignores the action tests. -/
def NoTestInInv (M : Model Var Val L E O P F A S) : Prop :=
  ∀ s l t τ τ', M.stepInv s l t τ = M.stepInv s l t τ'

/-- R7w, weaker than R7: a step that changes no shown variable changes no variable. A step
may change a hidden variable when it also changes a shown one. Not a test of the code. -/
def R7w (M : Model Var Val L E O P F A S) (sh : Var → Prop) : Prop :=
  ∀ s l, M.enabled s l → (∀ v, sh v → M.succ s l v = s v) → ∀ v, M.succ s l v = s v

/-- R8. The type check accepts every value of a hidden variable. Code:
`type_cannot_fail`: no domain, and a type of `Int`, `Bool`, `String`, `Set`, `List`
with no range. -/
def R8 (M : Model Var Val L E O P F A S) (sh : Var → Prop) : Prop :=
  ∀ v, ¬ sh v → ∀ x, M.ty v x

/-! ## Lemmas -/

namespace Model

variable (M : Model Var Val L E O P F A S) {sh : Var → Prop}

/-- Under R4, two states that agree on the shown part have successors that agree on it.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem succ_agree (h4 : R4 M sh) {s t : Var → Val} {l : L} (hst : Agree sh s t)
    (hen : M.enabled s l) : Agree sh (M.succ s l) (M.succ t l) := by
  intro v hv
  simp only [Model.succ]
  rw [((h4 s t l hst).2 hen).2 v, hst v hv]

/-- A model with a reachable node has an initial state.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem reach_init {n : Node Var Val} (hn : M.graph.Reach n) : ∃ i, M.init i := by
  refine Graph.Reach.induct (motive := fun _ => ∃ i, M.init i) ?_ ?_ n hn
  · intro _ h
    exact ⟨_, h.1⟩
  · intro _ _ _ _ ih _
    exact ih

/-- Under R2, every reachable state agrees with every initial state on the constant variables.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem const_reach {cv : Var → Prop} (h2 : R2 M cv) {n : Node Var Val} (hn : M.graph.Reach n) :
    ∀ i, M.init i → Agree cv n.1 i := by
  refine Graph.Reach.induct (motive := fun n => ∀ i, M.init i → Agree cv n.1 i) ?_ ?_ n hn
  · intro _ h
    exact fun i hi => h2.2 _ i h.1 hi
  · intro _ _ _ _ ih he
    intro i hi v hv
    have he : M.Edge _ _ _ := he
    rcases he with ⟨_, rfl⟩ | ⟨l, _, hen, _, rfl, _⟩
    · exact ih i hi v hv
    · show M.succ _ l v = i v
      rw [h2.1 _ l v hv hen]
      exact ih i hi v hv

/-- Two reachable nodes with the same key have the same flag and agree on the shown part.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem same_key {V : (Var → Val) → W} {vv cv : Var → Prop} (h1 : R1 V vv) (h2 : R2 M cv)
    {a b : Node Var Val} (ha : M.graph.Reach a) (hb : M.graph.Reach b)
    (hk : key V a = key V b) : a.2 = b.2 ∧ Agree (Shown vv cv) a.1 b.1 := by
  obtain ⟨sa, ba⟩ := a
  obtain ⟨sb, bb⟩ := b
  cases ba <;> cases bb
  · have hv : V sa = V sb := Sum.inl.inj hk
    obtain ⟨i, hi⟩ := M.reach_init ha
    refine ⟨rfl, fun v hv' => ?_⟩
    rcases hv' with hv' | hv'
    · exact h1 _ _ hv v hv'
    · exact (M.const_reach h2 ha i hi v hv').trans (M.const_reach h2 hb i hi v hv').symm
  · simp [key] at hk
  · simp [key] at hk
  · have h : (sa, true) = (sb, true) := Sum.inr.inj hk
    cases h
    exact ⟨rfl, fun _ _ => rfl⟩

/-- Under R8, the type check is a function of the shown part.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem typeOk_eq (h8 : R8 M sh) {s t : Var → Val} (hst : Agree sh s t) :
    (∀ v, M.ty v (s v)) = (∀ v, M.ty v (t v)) := by
  have one : ∀ s t : Var → Val, Agree sh s t → (∀ v, M.ty v (s v)) → ∀ v, M.ty v (t v) := by
    intro s t hst h v
    rcases Classical.em (sh v) with hv | hv
    · rw [← hst v hv]
      exact h v
    · exact h8 v hv _
  exact propext ⟨one s t hst, one t s hst.symm⟩

/-- Under R4, deadlock is a function of the shown part.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem deadlock_eq (h4 : R4 M sh) {s t : Var → Val} (hst : Agree sh s t) (b : Bool) :
    (b = false ∧ ∀ l, ¬ M.enabled s l) = (b = false ∧ ∀ l, ¬ M.enabled t l) := by
  apply propext
  constructor
  · exact fun ⟨hb, h⟩ => ⟨hb, fun l hl => h l ((h4 s t l hst).1.mpr hl)⟩
  · exact fun ⟨hb, h⟩ => ⟨hb, fun l hl => h l ((h4 s t l hst).1.mp hl)⟩

/-- Under R4, the run-time errors of a state are a function of the shown part.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem errs_eq (h4 : R4 M sh) {s t : Var → Val} (hst : Agree sh s t) (b : Bool) :
    (fun l e => b = false ∧ M.enabled s l ∧ M.err s l = some e) =
      (fun l e => b = false ∧ M.enabled t l ∧ M.err t l = some e) := by
  have one : ∀ s t : Var → Val, Agree sh s t → ∀ l e,
      b = false ∧ M.enabled s l ∧ M.err s l = some e →
        b = false ∧ M.enabled t l ∧ M.err t l = some e := by
    intro s t hst l e ⟨hb, hen, herr⟩
    exact ⟨hb, (h4 s t l hst).1.mp hen, ((h4 s t l hst).2 hen).1 ▸ herr⟩
  funext l e
  exact propext ⟨one s t hst l e, one t s hst.symm l e⟩

/-- R7 implies R7w.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem r7w_of_r7 (h7 : R7 M sh) : R7w M sh := by
  intro s l hen hsh v
  rcases Classical.em (sh v) with hv | hv
  · exact hsh v hv
  · exact h7 s l v hv hen

/-- The value of each action test on a step is a function of the shown part, under R3
and R7: the frame of a tested action holds on a hidden variable because no step changes
one.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem test_eq (h3 : R3 M sh) (h4 : R4 M sh) (h7 : R7 M sh) {s t : Var → Val} {l : L}
    (hst : Agree sh s t) (hen : M.enabled s l) :
    M.test s (M.succ s l) = M.test t (M.succ t l) := by
  have one : ∀ s t : Var → Val, Agree sh s t → M.enabled s l → M.enabled t l →
      Agree sh (M.succ s l) (M.succ t l) → ∀ a, M.test s (M.succ s l) a →
        M.test t (M.succ t l) a := by
    intro s t hst _ hent hsucc a ⟨hg, hw⟩
    refine ⟨((h3.2.2.2.1 a s t hst).1).mp hg, fun v => ?_⟩
    rcases Classical.em (sh v) with hv | hv
    · rw [← hsucc v hv, hw v, (h3.2.2.2.1 a s t hst).2 v, hst v hv]
    · exact (h7 t l v hv hent).trans
        (congrArg (fun o => Option.getD o (t v)) (h3.2.2.2.2 a t v hv)).symm
  have hent := (h4 s t l hst).1.mp hen
  have hsucc := M.succ_agree h4 hst hen
  funext a
  exact propext ⟨one s t hst hen hent hsucc a, one t s hst.symm hent hen hsucc.symm a⟩

/-- Under R3, R4, R5, and R7 or no action test in an action constraint, whether a step stops its target is a function of the shown part.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem stopAfter_eq (h3 : R3 M sh) (h4 : R4 M sh) (h5 : R5 M sh)
    (hcons : NoTestInCons M ∨ R7 M sh) {s t : Var → Val} {l : L}
    (hst : Agree sh s t) (hen : M.enabled s l) : M.stopAfter s l = M.stopAfter t l := by
  have hsucc := M.succ_agree h4 hst hen
  show (!M.cons (M.succ s l) || !M.acons s l (M.succ s l) (M.test s (M.succ s l))) =
    (!M.cons (M.succ t l) || !M.acons t l (M.succ t l) (M.test t (M.succ t l)))
  rcases hcons with hT | h7
  · rw [h5.1 _ _ hsucc, hT s l (M.succ s l) (M.test s (M.succ s l)) (M.test t (M.succ t l)),
      h5.2 s t l (M.succ s l) (M.succ t l) (M.test t (M.succ t l)) hst hsucc]
  · rw [h5.1 _ _ hsucc, M.test_eq h3 h4 h7 hst hen,
      h5.2 s t l (M.succ s l) (M.succ t l) (M.test t (M.succ t l)) hst hsucc]

/-- Under R7w, whether a step changes some variable is a function of the shown part.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem changes_of (h4 : R4 M sh) (h7w : R7w M sh) {s t : Var → Val} {l : L}
    (hst : Agree sh s t) (hen : M.enabled s l) :
    (∃ v, s v ≠ M.succ s l v) → ∃ v, t v ≠ M.succ t l v := by
  intro ⟨v, hv⟩
  rcases Classical.em (∃ w, sh w ∧ s w ≠ M.succ s l w) with ⟨w, hw, hne⟩ | hno
  · refine ⟨w, ?_⟩
    rw [← hst w hw, ← M.succ_agree h4 hst hen w hw]
    exact hne
  · exfalso
    apply hv
    refine (h7w s l hen (fun w hw => ?_) v).symm
    exact Classical.byContradiction fun hne => hno ⟨w, hw, fun h => hne h.symm⟩

/-- The facts that a step check reads of a step are a function of the shown part: when
the spec has no step invariant; or under R7w when no step invariant names an action; or
under R7.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem stepCheck_eq (h3 : R3 M sh) (h4 : R4 M sh)
    (hinv : NoStepInv M ∨ (NoTestInInv M ∧ R7w M sh) ∨ R7 M sh) {s t : Var → Val} {l : L}
    (hst : Agree sh s t) (hen : M.enabled s l) :
    (M.stepObs s l : EdgeObs Var L P F S).stepCheck = (M.stepObs t l).stepCheck := by
  have hent := (h4 s t l hst).1.mp hen
  have hsucc := M.succ_agree h4 hst hen
  have same : ∀ X : Prop, R7w M sh →
      ((∃ v, s v ≠ M.succ s l v) ∧ X) = ((∃ v, t v ≠ M.succ t l v) ∧ X) := by
    intro X h7w
    exact propext ⟨fun ⟨h, x⟩ => ⟨M.changes_of h4 h7w hst hen h, x⟩,
      fun ⟨h, x⟩ => ⟨M.changes_of h4 h7w hst.symm hent h, x⟩⟩
  funext j
  show ((∃ v, s v ≠ M.succ s l v) ∧ M.stepInv s l (M.succ s l) (M.test s (M.succ s l)) j) =
    ((∃ v, t v ≠ M.succ t l v) ∧ M.stepInv t l (M.succ t l) (M.test t (M.succ t l)) j)
  rcases hinv with hS | ⟨hT, h7w⟩ | h7
  · exact (hS j).elim
  · rw [hT s l (M.succ s l) (M.test s (M.succ s l)) (M.test t (M.succ t l)),
      h3.2.2.1 s t l (M.succ s l) (M.succ t l) (M.test t (M.succ t l)) hst hsucc]
    exact same _ h7w
  · rw [M.test_eq h3 h4 h7 hst hen,
      h3.2.2.1 s t l (M.succ s l) (M.succ t l) (M.test t (M.succ t l)) hst hsucc]
    exact same _ (M.r7w_of_r7 h7)

/-- The change of a step is a function of the shown part, under R7.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem changed_iff (h4 : R4 M sh) (h7 : R7 M sh) {s t : Var → Val} {l : L}
    (hst : Agree sh s t) (hen : M.enabled s l) (v : Var) :
    (s v ≠ M.succ s l v) ↔ (t v ≠ M.succ t l v) := by
  have hent := (h4 s t l hst).1.mp hen
  rcases Classical.em (sh v) with hv | hv
  · rw [hst v hv, M.succ_agree h4 hst hen v hv]
  · rw [h7 s l v hv hen, h7 t l v hv hent]
    exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩

/-- Under R4 and R7, two labels with one successor from a state have one successor from each state with the same shown part.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem succ_eq_of (h4 : R4 M sh) (h7 : R7 M sh) {s t : Var → Val} {l l' : L}
    (hst : Agree sh s t) (hen : M.enabled s l) (hen' : M.enabled s l')
    (h : M.succ s l' = M.succ s l) : M.succ t l' = M.succ t l := by
  have hent := (h4 s t l hst).1.mp hen
  have hent' := (h4 s t l' hst).1.mp hen'
  funext v
  rcases Classical.em (sh v) with hv | hv
  · rw [← M.succ_agree h4 hst hen' v hv, ← M.succ_agree h4 hst hen v hv, h]
  · rw [h7 t l' v hv hent', h7 t l v hv hent]

/-- Under R4 and R7, a step that counts for a fair instance counts for it from each state with the same shown part.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem taken_of (h4 : R4 M sh) (h7 : R7 M sh) {s t : Var → Val} {l : L}
    (hst : Agree sh s t) (hen : M.enabled s l) (c : F) :
    M.taken c s (M.succ s l) → M.taken c t (M.succ t l) := by
  intro ⟨⟨v, hon, hch⟩, l', hinst, hen', herr', hsucc⟩
  refine ⟨⟨v, hon, (M.changed_iff h4 h7 hst hen v).mp hch⟩, l', hinst,
    (h4 s t l' hst).1.mp hen', ?_, M.succ_eq_of h4 h7 hst hen hen' hsucc⟩
  rw [← ((h4 s t l' hst).2 hen').1]
  exact herr'

/-- Under R4 and R7, the fair instances that a step counts for are a function of the shown part.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem taken_eq (h4 : R4 M sh) (h7 : R7 M sh) {s t : Var → Val} {l : L}
    (hst : Agree sh s t) (hen : M.enabled s l) :
    (fun c => M.taken c s (M.succ s l)) = (fun c => M.taken c t (M.succ t l)) := by
  have hent := (h4 s t l hst).1.mp hen
  funext c
  exact propext ⟨M.taken_of h4 h7 hst hen c, M.taken_of h4 h7 hst.symm hent c⟩

/-- Under R4 and R7, the fair instances enabled in a state are a function of the shown part.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem fair_eq (h4 : R4 M sh) (h7 : R7 M sh) {s t : Var → Val} (hst : Agree sh s t) (b : Bool) :
    (fun c => b = false ∧ ∃ l, M.enabled s l ∧ M.err s l = none ∧ M.taken c s (M.succ s l)) =
      (fun c => b = false ∧ ∃ l, M.enabled t l ∧ M.err t l = none ∧
        M.taken c t (M.succ t l)) := by
  have one : ∀ s t : Var → Val, Agree sh s t → ∀ c,
      (b = false ∧ ∃ l, M.enabled s l ∧ M.err s l = none ∧ M.taken c s (M.succ s l)) →
        b = false ∧ ∃ l, M.enabled t l ∧ M.err t l = none ∧ M.taken c t (M.succ t l) := by
    intro s t hst c ⟨hb, l, hen, herr, htk⟩
    refine ⟨hb, l, (h4 s t l hst).1.mp hen, ?_, M.taken_of h4 h7 hst hen c htk⟩
    rw [← ((h4 s t l hst).2 hen).1]
    exact herr
  funext c
  exact propext ⟨one s t hst c, one t s hst.symm c⟩

/-- Under R3, R4 and R7, the whole observation of a step is a function of the shown part.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem stepObs_eq (h3 : R3 M sh) (h4 : R4 M sh) (h7 : R7 M sh) {s t : Var → Val} {l : L}
    (hst : Agree sh s t) (hen : M.enabled s l) :
    (M.stepObs s l : EdgeObs Var L P F S) = M.stepObs t l := by
  have hsucc := M.succ_agree h4 hst hen
  have hch : (fun v => s v ≠ M.succ s l v) = (fun v => t v ≠ M.succ t l v) :=
    funext fun v => propext (M.changed_iff h4 h7 hst hen v)
  have hc := M.stepCheck_eq h3 h4 (.inr (.inr h7)) hst hen
  have hp : M.stepProp s l (M.succ s l) (M.test s (M.succ s l)) =
      M.stepProp t l (M.succ t l) (M.test t (M.succ t l)) := by
    rw [M.test_eq h3 h4 h7 hst hen]
    exact h3.2.1 s t l _ _ _ hst hsucc
  show EdgeObs.mk (some l) (some (M.stepProp s l (M.succ s l) (M.test s (M.succ s l))))
      (M.stepObs s l : EdgeObs Var L P F S).stepCheck (fun v => s v ≠ M.succ s l v)
      (fun c => M.taken c s (M.succ s l)) =
    EdgeObs.mk (some l) (some (M.stepProp t l (M.succ t l) (M.test t (M.succ t l))))
      (M.stepObs t l : EdgeObs Var L P F S).stepCheck (fun v => t v ≠ M.succ t l v)
      (fun c => M.taken c t (M.succ t l))
  rw [hp, hc, hch, M.taken_eq h4 h7 hst hen]

/-! ## The bisimulation: same flag and same shown part -/

/-- The relation of the proof: same flag, same shown part. It does not need reachability:
under the hypotheses it is a bisimulation of the whole graph. -/
def SameShown (sh : Var → Prop) (a b : Node Var Val) : Prop := a.2 = b.2 ∧ Agree sh a.1 b.1

/-- The relation of the proof is symmetric.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem SameShown.symm {a b : Node Var Val} (h : SameShown sh a b) : SameShown sh b a :=
  ⟨h.1.symm, h.2.symm⟩

/-- Under R3, R4, R5, R8 and the step-check conditions, same flag and same shown part is a bisimulation for the safety observations.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem isBisim_safe (h3 : R3 M sh) (h4 : R4 M sh) (h5 : R5 M sh) (h8 : R8 M sh)
    (hinv : NoStepInv M ∨ (NoTestInInv M ∧ R7w M sh) ∨ R7 M sh)
    (hcons : NoTestInCons M ∨ R7 M sh) :
    Graph.IsBisim M.safetyGraph M.safetyGraph (SameShown sh) := by
  have forth : ∀ a b, SameShown sh a b → ∀ e' a', M.safetyGraph.step a e' a' →
      ∃ b', M.safetyGraph.step b e' b' ∧ SameShown sh a' b' := by
    intro ⟨sa, ba⟩ ⟨sb, bb⟩ ⟨hb, hag⟩ e' a' he
    change ba = bb at hb
    subst hb
    obtain ⟨e, he, rfl⟩ := he
    have he : M.Edge _ _ _ := he
    rcases he with ⟨rfl, rfl⟩ | ⟨l, ha2, hen, herr, rfl, rfl⟩
    · exact ⟨(sb, ba), ⟨stutterObs, M.edge_stutter _, rfl⟩, rfl, hag⟩
    · change ba = false at ha2
      subst ha2
      have henb : M.enabled sb l := (h4 sa sb l hag).1.mp hen
      have herrb : M.err sb l = none := by
        rw [← ((h4 sa sb l hag).2 hen).1]
        exact herr
      have hsucc := M.succ_agree h4 hag hen
      refine ⟨(M.succ sb l, M.stopAfter sb l), ⟨M.stepObs sb l, M.edge_step henb herrb, ?_⟩,
        M.stopAfter_eq h3 h4 h5 hcons hag hen, hsucc⟩
      show SafeEdgeObs.mk (some l) (M.stepObs sb l : EdgeObs Var L P F S).stepCheck =
        SafeEdgeObs.mk (some l) (M.stepObs sa l : EdgeObs Var L P F S).stepCheck
      rw [M.stepCheck_eq h3 h4 hinv hag hen]
  refine ⟨?_, forth, ?_⟩
  · intro ⟨sa, ba⟩ ⟨sb, bb⟩ ⟨hb, hag⟩
    change ba = bb at hb
    subst hb
    show NodeObs.safe (M.nodeObs (sa, ba)) = NodeObs.safe (M.nodeObs (sb, ba))
    show SafeNodeObs.mk (M.prop sa) (∀ v, M.ty v (sa v)) ba (ba = false ∧ ∀ l, ¬ M.enabled sa l)
        (fun l e => ba = false ∧ M.enabled sa l ∧ M.err sa l = some e) =
      SafeNodeObs.mk (M.prop sb) (∀ v, M.ty v (sb v)) ba (ba = false ∧ ∀ l, ¬ M.enabled sb l)
        (fun l e => ba = false ∧ M.enabled sb l ∧ M.err sb l = some e)
    rw [h3.1 sa sb hag, M.typeOk_eq h8 hag, M.deadlock_eq h4 hag, M.errs_eq h4 hag]
  · intro a b hab e' b' he
    obtain ⟨a', ha', hba'⟩ := forth b a hab.symm e' b' he
    exact ⟨a', ha', hba'.symm⟩

/-- Under R3, R4, R5, R7 and R8, same flag and same shown part is a bisimulation for all observations.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem isBisim_full (h3 : R3 M sh) (h4 : R4 M sh) (h5 : R5 M sh) (h7 : R7 M sh)
    (h8 : R8 M sh) : Graph.IsBisim M.graph M.graph (SameShown sh) := by
  have forth : ∀ a b, SameShown sh a b → ∀ e a', M.graph.step a e a' →
      ∃ b', M.graph.step b e b' ∧ SameShown sh a' b' := by
    intro ⟨sa, ba⟩ ⟨sb, bb⟩ ⟨hb, hag⟩ e a' he
    change ba = bb at hb
    subst hb
    have he : M.Edge _ _ _ := he
    rcases he with ⟨rfl, rfl⟩ | ⟨l, ha2, hen, herr, rfl, rfl⟩
    · exact ⟨(sb, ba), M.edge_stutter _, rfl, hag⟩
    · change ba = false at ha2
      subst ha2
      have henb : M.enabled sb l := (h4 sa sb l hag).1.mp hen
      have herrb : M.err sb l = none := by
        rw [← ((h4 sa sb l hag).2 hen).1]
        exact herr
      refine ⟨(M.succ sb l, M.stopAfter sb l), ?_, M.stopAfter_eq h3 h4 h5 (.inr h7) hag hen,
        M.succ_agree h4 hag hen⟩
      rw [M.stepObs_eq h3 h4 h7 hag hen]
      exact M.edge_step henb herrb
  refine ⟨?_, forth, ?_⟩
  · intro ⟨sa, ba⟩ ⟨sb, bb⟩ ⟨hb, hag⟩
    change ba = bb at hb
    subst hb
    show NodeObs.mk (M.prop sa) (∀ v, M.ty v (sa v)) ba (ba = false ∧ ∀ l, ¬ M.enabled sa l)
        (fun l e => ba = false ∧ M.enabled sa l ∧ M.err sa l = some e)
        (fun c => ba = false ∧ ∃ l, M.enabled sa l ∧ M.err sa l = none ∧
          M.taken c sa (M.succ sa l)) =
      NodeObs.mk (M.prop sb) (∀ v, M.ty v (sb v)) ba (ba = false ∧ ∀ l, ¬ M.enabled sb l)
        (fun l e => ba = false ∧ M.enabled sb l ∧ M.err sb l = some e)
        (fun c => ba = false ∧ ∃ l, M.enabled sb l ∧ M.err sb l = none ∧
          M.taken c sb (M.succ sb l))
    rw [h3.1 sa sb hag, M.typeOk_eq h8 hag, M.deadlock_eq h4 hag, M.errs_eq h4 hag,
      M.fair_eq h4 h7 hag]
  · intro a b hab e b' he
    obtain ⟨a', ha', hba'⟩ := forth b a hab.symm e b' he
    exact ⟨a', ha', hba'.symm⟩

/-! ## SAFE from the rule -/

section Rule

variable {V : (Var → Val) → W} {vv cv : Var → Prop}

/-- The rule without R6 gives SAFE for the safety observations, with a weaker condition
than R7 for a step invariant that names no action: R7w (a step that changes no shown
variable changes no variable). A step invariant that names an action, and an action
constraint that names an action, still need R7.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem rule_safe_safety_weak (h1 : R1 V vv) (h2 : R2 M cv) (h3 : R3 M (Shown vv cv))
    (h4 : R4 M (Shown vv cv)) (h5 : R5 M (Shown vv cv)) (h8 : R8 M (Shown vv cv))
    (hinv : NoStepInv M ∨ (NoTestInInv M ∧ R7w M (Shown vv cv)) ∨ R7 M (Shown vv cv))
    (hcons : NoTestInCons M ∨ R7 M (Shown vv cv)) :
    M.safetyGraph.SafeKey (key V) := by
  intro a b ha hb hk
  exact ⟨_, M.isBisim_safe h3 h4 h5 h8 hinv hcons,
    M.same_key h1 h2 (Graph.reach_map.mp ha) (Graph.reach_map.mp hb) hk⟩

/-- The rule without R6 gives SAFE for the safety observations. R7 is a hypothesis only
when the spec has a step invariant (`NoStepInv` is false) or an action constraint that
names an action (`NoTestInCons` is false), as in the code.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem rule_safe_safety (h1 : R1 V vv) (h2 : R2 M cv) (h3 : R3 M (Shown vv cv))
    (h4 : R4 M (Shown vv cv)) (h5 : R5 M (Shown vv cv)) (h8 : R8 M (Shown vv cv))
    (hinv : NoStepInv M ∨ R7 M (Shown vv cv)) (hcons : NoTestInCons M ∨ R7 M (Shown vv cv)) :
    M.safetyGraph.SafeKey (key V) :=
  M.rule_safe_safety_weak h1 h2 h3 h4 h5 h8 (hinv.elim (fun h => .inl h) fun h => .inr (.inr h))
    hcons

/-- The rule without R6 gives SAFE for all observations, fairness and change included.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem rule_safe_liveness (h1 : R1 V vv) (h2 : R2 M cv) (h3 : R3 M (Shown vv cv))
    (h4 : R4 M (Shown vv cv)) (h5 : R5 M (Shown vv cv)) (h7 : R7 M (Shown vv cv))
    (h8 : R8 M (Shown vv cv)) : M.graph.SafeKey (key V) :=
  fun _ _ ha hb hk => ⟨_, M.isBisim_full h3 h4 h5 h7 h8, M.same_key h1 h2 ha hb hk⟩

/-! ## The verdicts with and without the view -/

/-- SAFE for the safety observations gives the safety verdicts of the model, for any
complete search.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem safe_sound_safety (hS : M.safetyGraph.SafeKey (key V))
    {K : List (Node Var Val)} (hK : M.graph.Search (key V) K) :
    (∀ I, M.safetyGraph.Invariant I ↔ (M.safetyGraph.keep (key V) K).Invariant I) ∧
    (∀ Q, M.safetyGraph.Reachable Q ↔ (M.safetyGraph.keep (key V) K).Reachable Q) ∧
    (∀ C, M.safetyGraph.StepCheck C ↔ (M.safetyGraph.keep (key V) K).StepCheck C) := by
  have h := Graph.keep_equivalent hS (hK.map EdgeObs.safe NodeObs.safe)
  exact ⟨h.invariant, h.reachable, h.stepCheck⟩

/-- SAFE gives every verdict of the model, temporal properties with fairness included.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem safe_sound_liveness (hS : M.graph.SafeKey (key V))
    {K : List (Node Var Val)} (hK : M.graph.Search (key V) K) :
    (∀ I, M.graph.Invariant I ↔ (M.graph.keep (key V) K).Invariant I) ∧
    (∀ Q, M.graph.Reachable Q ↔ (M.graph.keep (key V) K).Reachable Q) ∧
    (∀ C, M.graph.StepCheck C ↔ (M.graph.keep (key V) K).StepCheck C) ∧
    (∀ Φ, M.graph.Temporal Φ ↔ (M.graph.keep (key V) K).Temporal Φ) := by
  have h := Graph.keep_equivalent hS hK
  exact ⟨h.invariant, h.reachable, h.stepCheck, h.temporal⟩

/-- Soundness for safety: R1, R2, R3, R4, R5, R8, and R7 when the spec has a step
invariant or an action constraint that names an action, give, for any complete search
with the view, the verdict of every invariant, `reach`, deadlock (`fun o => ¬ o.deadlock`),
type check (`fun o => o.typeOk`), error check and step check of the model.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem rule_sound_safety (h1 : R1 V vv) (h2 : R2 M cv) (h3 : R3 M (Shown vv cv))
    (h4 : R4 M (Shown vv cv)) (h5 : R5 M (Shown vv cv)) (h8 : R8 M (Shown vv cv))
    (hinv : NoStepInv M ∨ R7 M (Shown vv cv)) (hcons : NoTestInCons M ∨ R7 M (Shown vv cv))
    {K : List (Node Var Val)} (hK : M.graph.Search (key V) K) :
    (∀ I, M.safetyGraph.Invariant I ↔ (M.safetyGraph.keep (key V) K).Invariant I) ∧
    (∀ Q, M.safetyGraph.Reachable Q ↔ (M.safetyGraph.keep (key V) K).Reachable Q) ∧
    (∀ C, M.safetyGraph.StepCheck C ↔ (M.safetyGraph.keep (key V) K).StepCheck C) :=
  M.safe_sound_safety (M.rule_safe_safety h1 h2 h3 h4 h5 h8 hinv hcons) hK

/-- Soundness for liveness: R1, R2, R3, R4, R5, R7, R8 (not R6) give every verdict of
the model, temporal properties with fairness included.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem rule_sound_liveness (h1 : R1 V vv) (h2 : R2 M cv) (h3 : R3 M (Shown vv cv))
    (h4 : R4 M (Shown vv cv)) (h5 : R5 M (Shown vv cv)) (h7 : R7 M (Shown vv cv))
    (h8 : R8 M (Shown vv cv)) {K : List (Node Var Val)} (hK : M.graph.Search (key V) K) :
    ∀ Φ, M.graph.Temporal Φ ↔ (M.graph.keep (key V) K).Temporal Φ :=
  (M.safe_sound_liveness (M.rule_safe_liveness h1 h2 h3 h4 h5 h7 h8) hK).2.2.2

/-- A verdict that differs on one complete search proves the view NOT safe.
Test: `view_rule_proves_no_unsafe_model_safe_and_witnesses_are_real` in tests/it/native/view_safety.rs. -/
theorem not_safe_of_invariant {K : List (Node Var Val)} (hK : M.graph.Search (key V) K)
    {I : SafeNodeObs O L E → Prop}
    (h : ¬ (M.safetyGraph.Invariant I ↔ (M.safetyGraph.keep (key V) K).Invariant I)) :
    ¬ M.safetyGraph.SafeKey (key V) :=
  fun hS => h ((M.safe_sound_safety hS hK).1 I)

/-- A step-check verdict that differs on one complete search proves the view not safe.
Test: `view_rule_proves_no_unsafe_model_safe_and_witnesses_are_real` in tests/it/native/view_safety.rs. -/
theorem not_safe_of_stepCheck {K : List (Node Var Val)} (hK : M.graph.Search (key V) K)
    {C : SafeNodeObs O L E → SafeEdgeObs L S → Prop}
    (h : ¬ (M.safetyGraph.StepCheck C ↔ (M.safetyGraph.keep (key V) K).StepCheck C)) :
    ¬ M.safetyGraph.SafeKey (key V) :=
  fun hS => h ((M.safe_sound_safety hS hK).2.2 C)

/-- A temporal verdict that differs on one complete search proves the view not safe.
Test: `view_rule_proves_no_unsafe_model_safe_and_witnesses_are_real` in tests/it/native/view_safety.rs. -/
theorem not_safe_of_temporal {K : List (Node Var Val)} (hK : M.graph.Search (key V) K)
    {Φ : (Nat → NodeObs O L E F × EdgeObs Var L P F S) → Prop}
    (h : ¬ (M.graph.Temporal Φ ↔ (M.graph.keep (key V) K).Temporal Φ)) :
    ¬ M.graph.SafeKey (key V) :=
  fun hS => h ((M.safe_sound_liveness hS hK).2.2.2 Φ)

end Rule

/-! ## R6 is not needed -/

/-- The parts of R6 about the fair action's body are R4 and R7 restricted to the fair
instances. The remaining part, "the `on` variables are shown", is used by no proof:
under R7 a hidden variable never changes, so it never decides whether a step changes an
`on` variable. `rule_safe_liveness` has no R6 hypothesis.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/fair_on_guard.tal and fair_on_written.tal. -/
theorem R6_body_of_R4_R7 (h4 : R4 M sh) (h7 : R7 M sh) :
    (∀ c l, M.fairInst c l → ∀ s t, Agree sh s t → (M.enabled s l ↔ M.enabled t l) ∧
      (M.enabled s l → M.err s l = M.err t l ∧ ∀ v, M.write s l v = M.write t l v)) ∧
    (∀ c l, M.fairInst c l → ∀ s v, ¬ sh v → M.enabled s l → M.succ s l v = s v) :=
  ⟨fun _ l _ s t hst => h4 s t l hst, fun _ l _ s v hv hen => h7 s l v hv hen⟩

end Model

end Talia.View
