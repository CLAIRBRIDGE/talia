import Talia.TemporalRead

/-!
# The frame of a step formula belongs to the module that writes it

The rule covers the test of an action by name. Tests:
`tests/it/modules/action_tests.rs`.

The rule: a step formula has the frame of the module that WRITES it. A read by name has
the frame of the instance that DECLARES the step invariant.

The types: `ω` is the state of the instance of the writer (for the entry: the whole
model). `c : ω → γ` shows the state of an instance `c` inside the writer. A behaviour of
the model shows the states `τ : Nat → ω` of the writer.

W1. `TF.polAt fr` is the polarity rule `TF.pol` with the frame given as a projection `fr`
    of the state. `writerReading` is `polAt` with the identity (the state of the writer);
    `declarerReading` is `polAt` with `c`. Both are `TF.pol` (`W1_writer_is_pol`,
    `W1_declarer_is_pol`), and one read is `framed` of the core (`W1_read_is_framed`).
W2. For the entry the writer is the whole model: `always { A }` is `[][A]_vars` (the
    `StepJob` of the core) and `eventually { A }` is `<><<A>>_vars` (`W2_entry_always`,
    `W2_entry_always_job`, `W2_entry_eventually`, `W2_entry_shapes`). With the frame of an
    instance this is false (`W2_instance_frame_differs`).
W3. One writer, one reading: the reading reads the relation and the frame, not the way the
    relation is written (`W3_one_writer`, `W3_name_is_inline`, `W3_joint_step_differs`).
W4. The two readings differ (`W4_model1`, `W4_model2`).
W5. They agree on a behaviour exactly when each step that changes the writer changes the
    instance (`ChangesWith`; `W5_agree`, `W5_weakest`, `W5_iff`, `W5_job`).
W6. The writer reading of the module alone carries over to its instance in a larger model
    (`W6_writer_sound`, `W6_stretch`), for a formula that reads the state of the writer
    alone. A relation that also reads the rest of the whole model does not carry over
    (`W6_whole_model_relation_fails`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Talia

open Classical

section WriterFrame

variable {α ω γ κ ρ : Type}

/-! ## W1: the reading with a frame given as a projection -/

/-- A step predicate `P` of the instance `c`, as a step formula over the state of the
writer: `c.n' == 1 - c.n` for `n' == 1 - n`. -/
def liftStep (c : ω → γ) (P : γ → γ → Prop) : ω → ω → Prop := fun s t => P (c s) (c t)

/-- One read of a step formula `F` with the frame `fr`: framed is "`fr` unchanged, or
`F`", angle is "`fr` changed, and `F`". With `F = liftStep fr P` it is `Mode.rd P` on the
projection, and the framed case is `framed fr P` of the core (`W1_read_is_framed`). -/
def readAt (m : Mode) (fr : ω → κ) (F : ω → ω → Prop) (s t : ω) : Prop :=
  match m with
  | .framed => fr t = fr s ∨ F s t
  | .angle => fr t ≠ fr s ∧ F s t

/-- THE READING WITH A FRAME: the polarity rule `TF.pol`, where each read of a step formula
has the frame `fr`, a projection of the state. -/
def TF.polAt (fr : ω → κ) : TF ω → Mode → (Nat → ω) → Nat → Prop
  | .st q, _, τ, i => q (τ i)
  | .act F, m, τ, i => readAt m fr F (τ i) (τ (i + 1))
  | .and a b, m, τ, i => a.polAt fr m τ i ∧ b.polAt fr m τ i
  | .or a b, m, τ, i => a.polAt fr m τ i ∨ b.polAt fr m τ i
  | .always a, _, τ, i => ∀ j, i ≤ j → a.polAt fr Mode.framed τ j
  | .eventually a, _, τ, i => ∃ j, i ≤ j ∧ a.polAt fr Mode.angle τ j

/-- A formula of the instance `c`, as the writer writes it over its own state: `c.n` for
`n` and `liftStep c P` for a step predicate `P`. -/
def TF.lift (c : ω → γ) : TF γ → TF ω
  | .st q => .st (fun s => q (c s))
  | .act P => .act (liftStep c P)
  | .and a b => .and (a.lift c) (b.lift c)
  | .or a b => .or (a.lift c) (b.lift c)
  | .always a => .always (a.lift c)
  | .eventually a => .eventually (a.lift c)

/-- THE WRITER READING: the formula is written by the module with the state `ω`, so each
step formula has the frame of that state (the identity projection). `τ` shows the states
of the instance of the writer; for the entry it is the behaviour of the whole model. -/
def writerReading (c : ω → γ) (φ : TF γ) (m : Mode) (τ : Nat → ω) (i : Nat) : Prop :=
  (φ.lift c).polAt (fun s => s) m τ i

/-- THE DECLARER READING (a read by name): each step predicate is a step invariant that
the instance `c` declares, so it has the frame of `c`. -/
def declarerReading (c : ω → γ) (φ : TF γ) (m : Mode) (τ : Nat → ω) (i : Nat) : Prop :=
  (φ.lift c).polAt c m τ i

/-- W1: one read with the frame `fr` of a step predicate of `fr` is `Mode.rd` of
`TemporalRead.lean` on the projection, and the framed read is `framed` of the core. -/
theorem W1_read_is_framed (fr : ω → κ) (P : κ → κ → Prop) (s t : ω) :
    (∀ m : Mode, readAt m fr (liftStep fr P) s t ↔ m.rd P (fr s) (fr t)) ∧
      (readAt Mode.framed fr (liftStep fr P) s t ↔ framed fr P s t) := by
  refine ⟨fun m => ?_, Iff.rfl⟩
  cases m with
  | framed => exact Iff.rfl
  | angle => exact Iff.rfl

/-- With the identity projection, the reading with a frame is `TF.pol`. -/
theorem polAt_id (τ : Nat → ω) (φ : TF ω) :
    ∀ (m : Mode) (i : Nat), φ.polAt (fun s => s) m τ i ↔ φ.pol m τ i := by
  induction φ with
  | st q => exact fun _ _ => Iff.rfl
  | act F =>
    intro m i
    cases m with
    | framed => exact Iff.rfl
    | angle => exact Iff.rfl
  | and a b iha ihb => exact fun m i => and_congr (iha m i) (ihb m i)
  | or a b iha ihb => exact fun m i => or_congr (iha m i) (ihb m i)
  | always a ih =>
    intro m i
    show (∀ j, i ≤ j → a.polAt (fun s => s) Mode.framed τ j) ↔
      (∀ j, i ≤ j → a.pol Mode.framed τ j)
    exact ⟨fun h j hj => (ih Mode.framed j).1 (h j hj),
      fun h j hj => (ih Mode.framed j).2 (h j hj)⟩
  | eventually a ih =>
    intro m i
    show (∃ j, i ≤ j ∧ a.polAt (fun s => s) Mode.angle τ j) ↔
      (∃ j, i ≤ j ∧ a.pol Mode.angle τ j)
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (ih Mode.angle j).1 h⟩,
      fun ⟨j, hj, h⟩ => ⟨j, hj, (ih Mode.angle j).2 h⟩⟩

/-- With the projection `c`, the reading with a frame of a formula of `c` is `TF.pol` on
the states of `c`. -/
theorem polAt_lift (c : ω → γ) (τ : Nat → ω) (φ : TF γ) :
    ∀ (m : Mode) (i : Nat), (φ.lift c).polAt c m τ i ↔ φ.pol m (fun k => c (τ k)) i := by
  induction φ with
  | st q => exact fun _ _ => Iff.rfl
  | act P =>
    intro m i
    cases m with
    | framed => exact Iff.rfl
    | angle => exact Iff.rfl
  | and a b iha ihb => exact fun m i => and_congr (iha m i) (ihb m i)
  | or a b iha ihb => exact fun m i => or_congr (iha m i) (ihb m i)
  | always a ih =>
    intro m i
    show (∀ j, i ≤ j → (a.lift c).polAt c Mode.framed τ j) ↔
      (∀ j, i ≤ j → a.pol Mode.framed (fun k => c (τ k)) j)
    exact ⟨fun h j hj => (ih Mode.framed j).1 (h j hj),
      fun h j hj => (ih Mode.framed j).2 (h j hj)⟩
  | eventually a ih =>
    intro m i
    show (∃ j, i ≤ j ∧ (a.lift c).polAt c Mode.angle τ j) ↔
      (∃ j, i ≤ j ∧ a.pol Mode.angle (fun k => c (τ k)) j)
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (ih Mode.angle j).1 h⟩,
      fun ⟨j, hj, h⟩ => ⟨j, hj, (ih Mode.angle j).2 h⟩⟩

/-- W1: the writer reading is the polarity rule `TF.pol` on the states of the writer, for
the formula as the writer writes it (`TF.lift`). So `D22_polarity` covers it with the
writer in the place of the cell. -/
theorem W1_writer_is_pol (c : ω → γ) (φ : TF γ) (m : Mode) (τ : Nat → ω) (i : Nat) :
    writerReading c φ m τ i ↔ (φ.lift c).pol m τ i :=
  polAt_id τ (φ.lift c) m i

/-- W1: the declarer reading is the polarity rule `TF.pol` on the states of the instance
that declares the step invariant, as the checker reads `c.P`. -/
theorem W1_declarer_is_pol (c : ω → γ) (φ : TF γ) (m : Mode) (τ : Nat → ω) (i : Nat) :
    declarerReading c φ m τ i ↔ φ.pol m (fun k => c (τ k)) i :=
  polAt_lift c τ φ m i

/-- `eventually { always { F } }` with a frame, on the positions of the behaviour. -/
theorem polAt_ea (fr : ω → κ) (F : ω → ω → Prop) (m : Mode) (τ : Nat → ω) :
    (TF.eventually (TF.always (TF.act F))).polAt fr m τ 0 ↔
      Ev (fun i => fr (τ (i + 1)) = fr (τ i) ∨ F (τ i) (τ (i + 1))) := by
  constructor
  · intro h
    have h' : ∃ j, 0 ≤ j ∧
        ∀ k, j ≤ k → (fr (τ (k + 1)) = fr (τ k) ∨ F (τ k) (τ (k + 1))) := h
    obtain ⟨j, _, hj⟩ := h'
    exact ⟨j, hj⟩
  · intro h
    obtain ⟨j, hj⟩ := h
    show ∃ j, 0 ≤ j ∧ ∀ k, j ≤ k → (fr (τ (k + 1)) = fr (τ k) ∨ F (τ k) (τ (k + 1)))
    exact ⟨j, Nat.zero_le j, hj⟩

/-- `always { eventually { F } }` with a frame, on the positions of the behaviour. -/
theorem polAt_ae (fr : ω → κ) (F : ω → ω → Prop) (m : Mode) (τ : Nat → ω) :
    (TF.always (TF.eventually (TF.act F))).polAt fr m τ 0 ↔
      Inf (fun i => fr (τ (i + 1)) ≠ fr (τ i) ∧ F (τ i) (τ (i + 1))) := by
  constructor
  · intro h
    have h' : ∀ j, 0 ≤ j →
        ∃ k, j ≤ k ∧ (fr (τ (k + 1)) ≠ fr (τ k) ∧ F (τ k) (τ (k + 1))) := h
    exact fun n => h' n (Nat.zero_le n)
  · intro h
    show ∀ j, 0 ≤ j → ∃ k, j ≤ k ∧ (fr (τ (k + 1)) ≠ fr (τ k) ∧ F (τ k) (τ (k + 1)))
    exact fun n _ => h n

/-- The writer reading of `eventually { always { P } }`. -/
theorem writer_ea (c : ω → γ) (P : γ → γ → Prop) (m : Mode) (τ : Nat → ω) :
    writerReading c (TF.eventually (TF.always (TF.act P))) m τ 0 ↔
      Ev (fun i => τ (i + 1) = τ i ∨ P (c (τ i)) (c (τ (i + 1)))) :=
  polAt_ea (fun s => s) (liftStep c P) m τ

/-- The declarer reading of `eventually { always { P } }`. -/
theorem declarer_ea (c : ω → γ) (P : γ → γ → Prop) (m : Mode) (τ : Nat → ω) :
    declarerReading c (TF.eventually (TF.always (TF.act P))) m τ 0 ↔
      Ev (fun i => c (τ (i + 1)) = c (τ i) ∨ P (c (τ i)) (c (τ (i + 1)))) :=
  polAt_ea c (liftStep c P) m τ

/-- The writer reading of `always { eventually { P } }`. -/
theorem writer_ae (c : ω → γ) (P : γ → γ → Prop) (m : Mode) (τ : Nat → ω) :
    writerReading c (TF.always (TF.eventually (TF.act P))) m τ 0 ↔
      Inf (fun i => τ (i + 1) ≠ τ i ∧ P (c (τ i)) (c (τ (i + 1)))) :=
  polAt_ae (fun s => s) (liftStep c P) m τ

/-- The declarer reading of `always { eventually { P } }`. -/
theorem declarer_ae (c : ω → γ) (P : γ → γ → Prop) (m : Mode) (τ : Nat → ω) :
    declarerReading c (TF.always (TF.eventually (TF.act P))) m τ 0 ↔
      Inf (fun i => c (τ (i + 1)) ≠ c (τ i) ∧ P (c (τ i)) (c (τ (i + 1)))) :=
  polAt_ae c (liftStep c P) m τ

/-! ## W2: the entry reads over the whole model, as TLA+ -/

/-- W2, `always`: for the entry (the frame is the whole model) `always { A }` is `[A]_vars`
on each step of the behaviour: `framed` of the core with the identity. -/
theorem W2_entry_always (A : α → α → Prop) (m : Mode) (σ : Nat → α) :
    (TF.always (TF.act A)).polAt (fun x => x) m σ 0 ↔
      ∀ i, framed (fun x => x) A (σ i) (σ (i + 1)) := by
  constructor
  · intro h i
    have h' : ∀ j, 0 ≤ j → (σ (j + 1) = σ j ∨ A (σ j) (σ (j + 1))) := h
    exact h' i (Nat.zero_le i)
  · intro h
    show ∀ j, 0 ≤ j → (σ (j + 1) = σ j ∨ A (σ j) (σ (j + 1)))
    exact fun j _ => h j

/-- W2, `always`, as a job: for the entry `always { A }` on every behaviour of the model is
the step job of the core, TLA+ `[][A]_vars`. -/
theorem W2_entry_always_job (M : Sys α) (A : α → α → Prop) (m : Mode) :
    TemporalJob M (fun _ => True) (fun σ => (TF.always (TF.act A)).polAt (fun x => x) m σ 0) ↔
      StepJob M A := by
  constructor
  · intro h x y hx hs hne
    obtain ⟨σ, n, hσ, hn⟩ := run_through hx
    have h1 : ∀ j, 0 ≤ j →
        (ext σ n y (j + 1) = ext σ n y j ∨ A (ext σ n y j) (ext σ n y (j + 1))) :=
      h _ (run_extend hσ hn hs) trivial
    have h2 := h1 n (Nat.zero_le n)
    rw [ext_le (Nat.le_refl n), ext_gt (Nat.lt_succ_self n), hn] at h2
    rcases h2 with e | a
    · exact absurd e.symm hne
    · exact a
  · intro h σ hσ _
    show ∀ j, 0 ≤ j → (σ (j + 1) = σ j ∨ A (σ j) (σ (j + 1)))
    intro j _
    rcases hσ.2 j with he | hs
    · exact Or.inl he
    · by_cases e : σ j = σ (j + 1)
      · exact Or.inl e.symm
      · exact Or.inr (h _ _ (run_reach hσ j) hs e)

/-- W2, `eventually`: for the entry `eventually { A }` is `<><<A>>_vars`: some step changes
the whole model and is an `A` step. It is "not `[][not A]_vars`", with `framed` of the
core. -/
theorem W2_entry_eventually (A : α → α → Prop) (m : Mode) (σ : Nat → α) :
    ((TF.eventually (TF.act A)).polAt (fun x => x) m σ 0 ↔
        ∃ i, σ (i + 1) ≠ σ i ∧ A (σ i) (σ (i + 1))) ∧
      ((TF.eventually (TF.act A)).polAt (fun x => x) m σ 0 ↔
        ¬ ∀ i, framed (fun x => x) (fun x y => ¬ A x y) (σ i) (σ (i + 1))) := by
  have e1 : (TF.eventually (TF.act A)).polAt (fun x => x) m σ 0 ↔
      ∃ i, σ (i + 1) ≠ σ i ∧ A (σ i) (σ (i + 1)) := by
    constructor
    · intro h
      have h' : ∃ j, 0 ≤ j ∧ (σ (j + 1) ≠ σ j ∧ A (σ j) (σ (j + 1))) := h
      obtain ⟨j, _, hj⟩ := h'
      exact ⟨j, hj⟩
    · intro h
      obtain ⟨j, hj⟩ := h
      show ∃ j, 0 ≤ j ∧ (σ (j + 1) ≠ σ j ∧ A (σ j) (σ (j + 1)))
      exact ⟨j, Nat.zero_le j, hj⟩
  refine ⟨e1, e1.trans ⟨fun h hall => ?_, fun h => ?_⟩⟩
  · obtain ⟨i, hc, ha⟩ := h
    have hi : σ (i + 1) = σ i ∨ ¬ A (σ i) (σ (i + 1)) := hall i
    rcases hi with e | na
    · exact hc e
    · exact na ha
  · apply Classical.byContradiction
    intro hn
    apply h
    intro i
    show σ (i + 1) = σ i ∨ ¬ A (σ i) (σ (i + 1))
    by_cases e : σ (i + 1) = σ i
    · exact Or.inl e
    · exact Or.inr (fun ha => hn ⟨i, e, ha⟩)

/-- W2, the two forms that the checker permits: for the entry
`always { eventually { A } }` is `[]<><<A>>_vars` and `eventually { always { A } }` is
`<>[][A]_vars`, with `Inf`, `Ev` and `framed` of the core. -/
theorem W2_entry_shapes (A : α → α → Prop) (m : Mode) (σ : Nat → α) :
    ((TF.always (TF.eventually (TF.act A))).polAt (fun x => x) m σ 0 ↔
        Inf (fun i => σ (i + 1) ≠ σ i ∧ A (σ i) (σ (i + 1)))) ∧
      ((TF.eventually (TF.always (TF.act A))).polAt (fun x => x) m σ 0 ↔
        Ev (fun i => framed (fun x => x) A (σ i) (σ (i + 1)))) :=
  ⟨polAt_ae (fun x => x) A m σ, polAt_ea (fun x => x) A m σ⟩

/-! ## W3: one writer, one reading -/

/-- W3: the reading reads the frame and the relation. A test of an action by name and the
relation of the action written inline, by one writer, are one relation with one frame, so
they have one reading (`TF.act`). -/
theorem W3_one_writer (fr : ω → κ) (A B : ω → ω → Prop) (h : ∀ s t, A s t ↔ B s t)
    (m : Mode) (τ : Nat → ω) (i : Nat) :
    (TF.act A).polAt fr m τ i ↔ (TF.act B).polAt fr m τ i := by
  cases m with
  | framed =>
    show (fr (τ (i + 1)) = fr (τ i) ∨ A (τ i) (τ (i + 1))) ↔
      (fr (τ (i + 1)) = fr (τ i) ∨ B (τ i) (τ (i + 1)))
    exact or_congr Iff.rfl (h _ _)
  | angle =>
    show (fr (τ (i + 1)) ≠ fr (τ i) ∧ A (τ i) (τ (i + 1))) ↔
      (fr (τ (i + 1)) ≠ fr (τ i) ∧ B (τ i) (τ (i + 1)))
    exact and_congr Iff.rfl (h _ _)

/-- The relation of an action of the instance `c` as the engines read its name: the
relation `P` on the state of `c`, and the rest `r` of the state unchanged
(`tests/it/modules/action_tests.rs`: "`go` of `a`, and each other state unchanged"). -/
def aloneStep (c : ω → γ) (r : ω → ρ) (P : γ → γ → Prop) : ω → ω → Prop :=
  fun s t => P (c s) (c t) ∧ r t = r s

/-- W3 for the relation of a name: on a step where the relation of the action on the
instance leaves the rest of the state unchanged, the test by name (`c.go`) and the inline
relation (`c.n' == 1 - c.n`) have one reading, with any frame. -/
theorem W3_name_is_inline (c : ω → γ) (r : ω → ρ) (P : γ → γ → Prop) (fr : ω → κ)
    (m : Mode) (τ : Nat → ω) (i : Nat)
    (h : P (c (τ i)) (c (τ (i + 1))) → r (τ (i + 1)) = r (τ i)) :
    (TF.act (aloneStep c r P)).polAt fr m τ i ↔ (TF.act (liftStep c P)).polAt fr m τ i := by
  have e : aloneStep c r P (τ i) (τ (i + 1)) ↔ liftStep c P (τ i) (τ (i + 1)) :=
    ⟨fun hp => hp.1, fun hp => ⟨hp, h hp⟩⟩
  cases m with
  | framed =>
    show (fr (τ (i + 1)) = fr (τ i) ∨ aloneStep c r P (τ i) (τ (i + 1))) ↔
      (fr (τ (i + 1)) = fr (τ i) ∨ liftStep c P (τ i) (τ (i + 1)))
    exact or_congr Iff.rfl e
  | angle =>
    show (fr (τ (i + 1)) ≠ fr (τ i) ∧ aloneStep c r P (τ i) (τ (i + 1))) ↔
      (fr (τ (i + 1)) ≠ fr (τ i) ∧ liftStep c P (τ i) (τ (i + 1)))
    exact and_congr Iff.rfl e

/-- `go` of the cell: `n' = 1 - n`. -/
def cellGo : Nat → Nat → Prop := fun n m => m = 1 - n

/-- `invariant ng { !go }` of the cell. -/
def cellNotGo : Nat → Nat → Prop := fun n m => ¬ cellGo n m

/-- W3, the limit: the state of the writer is `(x, n)` with `n` the state of `c`. On a
step that changes `c` by `go` and `x` together, the inline relation `c.n' == 1 - c.n` is
true and the relation of the name `c.go` ("and each other state unchanged") is false, in
both readings with the frame of the writer. -/
theorem W3_joint_step_differs (m : Mode) :
    readAt m (fun s : Nat × Nat => s) (liftStep Prod.snd cellGo) (0, 0) (1, 1) ∧
      ¬ readAt m (fun s : Nat × Nat => s) (aloneStep Prod.snd Prod.fst cellGo)
        (0, 0) (1, 1) := by
  cases m with
  | framed =>
    refine ⟨Or.inr ?_, fun h => ?_⟩
    · show (1 : Nat) = 1 - 0
      decide
    · have h' : ((1, 1) : Nat × Nat) = (0, 0) ∨ ((1 : Nat) = 1 - 0 ∧ (1 : Nat) = 0) := h
      rcases h' with e | e
      · exact absurd e (by decide)
      · exact absurd e.2 (by decide)
  | angle =>
    refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
    · show ((1, 1) : Nat × Nat) ≠ (0, 0)
      decide
    · show (1 : Nat) = 1 - 0
      decide
    · have h' : ((1, 1) : Nat × Nat) ≠ (0, 0) ∧ ((1 : Nat) = 1 - 0 ∧ (1 : Nat) = 0) := h
      exact absurd h'.2.2 (by decide)

/-! ## W4: the two readings differ -/

/-- Model 1, the whole model `(a, b)`: two instances of `outer`, each with the state
`(x, n)`, where `n` is the state of `inst c = cell()`. The only step is `b.xgo`: it changes
`x` of `b`. -/
def outerModel : Sys ((Nat × Nat) × (Nat × Nat)) where
  init s := s.1 = (0, 0) ∧ s.2 = (0, 0)
  step s t := t.1 = s.1 ∧ t.2.1 = 1 - s.2.1 ∧ t.2.2 = s.2.2

/-- The behaviour of model 1 where `b` takes `xgo` for ever. -/
def xRun : Nat → (Nat × Nat) × (Nat × Nat) := fun i => ((0, 0), (i % 2, 0))

/-- `p2` and `p2n` of model 1: `always { eventually { !go } }`, with `!go` written as
`!c.go` by `outer` (the writer reading) or read as `c.ng` (the declarer reading). -/
abbrev p2 : TF Nat := TF.always (TF.eventually (TF.act cellNotGo))

/-- `xRun` is a behaviour of model 1. -/
theorem xRun_run : outerModel.Run xRun := by
  refine ⟨⟨rfl, rfl⟩, fun i => Or.inr ⟨rfl, ?_, rfl⟩⟩
  show (i + 1) % 2 = 1 - i % 2
  omega

/-- `xRun` meets `fair b.xgo`. -/
theorem xRun_fair : WF (fun _ => True) outerModel.step xRun := by
  intro _ n
  refine ⟨n, Nat.le_refl n, ?_⟩
  show outerModel.step (xRun n) (xRun (n + 1))
  refine ⟨rfl, ?_, rfl⟩
  show (n + 1) % 2 = 1 - n % 2
  omega

/-- W4, model 1: under `fair b.xgo`, `b.p2 = always { eventually { !c.go } }` with the
writer reading HOLDS ("b changed, and not c.go": each `xgo` step). With the declarer
reading (`always { eventually { c.ng } }`) it FAILS on every behaviour: `c` never changes. -/
theorem W4_model1 (m : Mode) :
    outerModel.Run xRun ∧ WF (fun _ => True) outerModel.step xRun ∧
      TemporalJob outerModel (WF (fun _ => True) outerModel.step)
        (fun σ => writerReading Prod.snd p2 m (fun i => (σ i).2) 0) ∧
      (∀ σ, outerModel.Run σ → ¬ declarerReading Prod.snd p2 m (fun i => (σ i).2) 0) ∧
      ¬ TemporalJob outerModel (WF (fun _ => True) outerModel.step)
        (fun σ => declarerReading Prod.snd p2 m (fun i => (σ i).2) 0) := by
  have hdecl : ∀ σ, outerModel.Run σ →
      ¬ declarerReading Prod.snd p2 m (fun i => (σ i).2) 0 := by
    intro σ hσ h
    have h2 := (declarer_ae Prod.snd cellNotGo m (fun i => (σ i).2)).1 h
    obtain ⟨i, _, hc, _⟩ := h2 0
    apply hc
    show (σ (i + 1)).2.2 = (σ i).2.2
    rcases hσ.2 i with he | hs
    · rw [he]
    · exact hs.2.2
  refine ⟨xRun_run, xRun_fair, fun σ hσ hw => ?_, hdecl, fun h => ?_⟩
  · refine (writer_ae Prod.snd cellNotGo m (fun i => (σ i).2)).2 ?_
    intro n
    obtain ⟨i, hni, hs⟩ := hw ⟨0, fun _ _ => trivial⟩ n
    have h2 : (σ (i + 1)).2.1 = 1 - (σ i).2.1 := hs.2.1
    have h3 : (σ (i + 1)).2.2 = (σ i).2.2 := hs.2.2
    refine ⟨i, hni, ?_, ?_⟩
    · show (σ (i + 1)).2 ≠ (σ i).2
      intro e
      have e1 : (σ (i + 1)).2.1 = (σ i).2.1 := congrArg Prod.fst e
      omega
    · show ¬ ((σ (i + 1)).2.2 = 1 - (σ i).2.2)
      omega
  · exact hdecl xRun xRun_run (h xRun xRun_run xRun_fair)

/-- Model 2, the entry: `inst a = cell()`, `inst b = cell()`, `step { b.go }`. The state is
`(a.n, b.n)`. -/
def twoCells : Sys (Nat × Nat) where
  init s := s.1 = 0 ∧ s.2 = 0
  step s t := t.1 = s.1 ∧ t.2 = 1 - s.2

/-- The behaviour of model 2 where `b` takes `go` for ever. -/
def bRun : Nat → Nat × Nat := fun i => (0, i % 2)

/-- `y3` and `y3n` of model 2: `eventually { always { go } }`, with `go` written as `a.go`
by the entry (the writer reading) or read as `a.isgo` (the declarer reading). -/
abbrev y3 : TF Nat := TF.eventually (TF.always (TF.act cellGo))

/-- `bRun` is a behaviour of model 2. -/
theorem bRun_run : twoCells.Run bRun := by
  refine ⟨⟨rfl, rfl⟩, fun i => Or.inr ⟨rfl, ?_⟩⟩
  show (i + 1) % 2 = 1 - i % 2
  omega

/-- `bRun` meets `fair b.go`. -/
theorem bRun_fair : WF (fun _ => True) twoCells.step bRun := by
  intro _ n
  refine ⟨n, Nat.le_refl n, ?_⟩
  show twoCells.step (bRun n) (bRun (n + 1))
  refine ⟨rfl, ?_⟩
  show (n + 1) % 2 = 1 - n % 2
  omega

/-- On `bRun` no step is a stutter or an `a.go` step, from any position on. -/
theorem bRun_never_go :
    ¬ Ev (fun i => bRun (i + 1) = bRun i ∨ cellGo (bRun i).1 (bRun (i + 1)).1) := by
  intro h
  obtain ⟨n, hn⟩ := h
  rcases hn n (Nat.le_refl n) with e | g
  · have e' : (n + 1) % 2 = n % 2 := congrArg Prod.snd e
    omega
  · have g' : (0 : Nat) = 1 - 0 := g
    exact absurd g' (by decide)

/-- W4, model 2, the other direction: `y3 = eventually { always { a.go } }` written by the
entry (the writer reading, over the whole model) FAILS on the behaviour where `b` steps
for ever: each step changes the model and is no `a.go`. With the declarer reading
(`eventually { always { a.isgo } }`: "a unchanged, or go") it HOLDS on every behaviour. -/
theorem W4_model2 (m : Mode) :
    twoCells.Run bRun ∧ WF (fun _ => True) twoCells.step bRun ∧
      ¬ writerReading Prod.fst y3 m bRun 0 ∧
      ¬ TemporalJob twoCells (WF (fun _ => True) twoCells.step)
        (fun σ => writerReading Prod.fst y3 m σ 0) ∧
      TemporalJob twoCells (fun _ => True) (fun σ => declarerReading Prod.fst y3 m σ 0) := by
  have hw : ¬ writerReading Prod.fst y3 m bRun 0 :=
    fun h => bRun_never_go ((writer_ea Prod.fst cellGo m bRun).1 h)
  refine ⟨bRun_run, bRun_fair, hw, fun h => hw (h bRun bRun_run bRun_fair), fun σ hσ _ => ?_⟩
  refine (declarer_ea Prod.fst cellGo m σ).2 ⟨0, fun i _ => Or.inl ?_⟩
  show (σ (i + 1)).1 = (σ i).1
  rcases hσ.2 i with he | hs
  · rw [he]
  · exact hs.1

/-- W4: the two readings are not equal: one formula, one projection and one behaviour with
two verdicts, in each direction. -/
theorem W4_readings_differ (m : Mode) :
    (writerReading Prod.snd p2 m (fun i => (xRun i).2) 0 ∧
      ¬ declarerReading Prod.snd p2 m (fun i => (xRun i).2) 0) ∧
    (¬ writerReading Prod.fst y3 m bRun 0 ∧ declarerReading Prod.fst y3 m bRun 0) :=
  ⟨⟨(W4_model1 m).2.2.1 xRun xRun_run xRun_fair, (W4_model1 m).2.2.2.1 xRun xRun_run⟩,
    ⟨(W4_model2 m).2.2.1, (W4_model2 m).2.2.2.2 bRun bRun_run trivial⟩⟩

/-- `a.n' == 1 - a.n` of model 2, over the whole model `(a.n, b.n)`. -/
abbrev aGo : Nat × Nat → Nat × Nat → Prop := liftStep Prod.fst cellGo

/-- W2 on model 2: `eventually { always { a.go } }` of the entry, with the frame of the
whole model, is TLA+ `<>[][a.go]_vars`. -/
theorem W2_entry_model (m : Mode) (σ : Nat → Nat × Nat) :
    (TF.eventually (TF.always (TF.act aGo))).polAt (fun x => x) m σ 0 ↔
      Ev (fun i => framed (fun x => x) aGo (σ i) (σ (i + 1))) :=
  (W2_entry_shapes aGo m σ).2

/-- W2, the frame matters: with the frame of the instance `a` in place of the whole model,
`eventually { always { a.go } }` HOLDS on `bRun`, and TLA+ `<>[][a.go]_vars` FAILS on it.
So the entry case equals TLA+ only with the frame of the whole model. -/
theorem W2_instance_frame_differs (m : Mode) :
    (TF.eventually (TF.always (TF.act aGo))).polAt Prod.fst m bRun 0 ∧
      ¬ Ev (fun i => framed (fun x => x) aGo (bRun i) (bRun (i + 1))) := by
  refine ⟨?_, bRun_never_go⟩
  refine (polAt_ea Prod.fst aGo m bRun).2 ⟨0, fun i _ => Or.inl rfl⟩

/-! ## W5: when the two readings agree -/

/-- THE CONDITION of W5, on the states `τ` of the writer along a behaviour: each step that
changes the writer changes the instance `c`. (A step that leaves `c` as it was leaves the
whole writer as it was.) -/
def ChangesWith (c : ω → γ) (τ : Nat → ω) : Prop :=
  ∀ i, c (τ (i + 1)) = c (τ i) → τ (i + 1) = τ i

/-- W5: under `ChangesWith`, the writer reading and the declarer reading give one verdict,
for every formula, at every position. -/
theorem W5_agree (c : ω → γ) (τ : Nat → ω) (h : ChangesWith c τ) (φ : TF γ) :
    ∀ (m : Mode) (i : Nat), writerReading c φ m τ i ↔ declarerReading c φ m τ i := by
  induction φ with
  | st q => exact fun _ _ => Iff.rfl
  | act P =>
    intro m i
    cases m with
    | framed =>
      show (τ (i + 1) = τ i ∨ P (c (τ i)) (c (τ (i + 1)))) ↔
        (c (τ (i + 1)) = c (τ i) ∨ P (c (τ i)) (c (τ (i + 1))))
      exact ⟨fun h' => h'.imp (congrArg c) id, fun h' => h'.imp (h i) id⟩
    | angle =>
      show (τ (i + 1) ≠ τ i ∧ P (c (τ i)) (c (τ (i + 1)))) ↔
        (c (τ (i + 1)) ≠ c (τ i) ∧ P (c (τ i)) (c (τ (i + 1))))
      exact ⟨fun h' => ⟨fun e => h'.1 (h i e), h'.2⟩,
        fun h' => ⟨fun e => h'.1 (congrArg c e), h'.2⟩⟩
  | and a b iha ihb =>
    intro m i
    show (writerReading c a m τ i ∧ writerReading c b m τ i) ↔
      (declarerReading c a m τ i ∧ declarerReading c b m τ i)
    exact and_congr (iha m i) (ihb m i)
  | or a b iha ihb =>
    intro m i
    show (writerReading c a m τ i ∨ writerReading c b m τ i) ↔
      (declarerReading c a m τ i ∨ declarerReading c b m τ i)
    exact or_congr (iha m i) (ihb m i)
  | always a ih =>
    intro m i
    show (∀ j, i ≤ j → writerReading c a Mode.framed τ j) ↔
      (∀ j, i ≤ j → declarerReading c a Mode.framed τ j)
    exact ⟨fun h' j hj => (ih Mode.framed j).1 (h' j hj),
      fun h' j hj => (ih Mode.framed j).2 (h' j hj)⟩
  | eventually a ih =>
    intro m i
    show (∃ j, i ≤ j ∧ writerReading c a Mode.angle τ j) ↔
      (∃ j, i ≤ j ∧ declarerReading c a Mode.angle τ j)
    exact ⟨fun ⟨j, hj, h'⟩ => ⟨j, hj, (ih Mode.angle j).1 h'⟩,
      fun ⟨j, hj, h'⟩ => ⟨j, hj, (ih Mode.angle j).2 h'⟩⟩

/-- W5, the condition is the weakest: when the two readings agree on each formula whose
reads are under an operator, the behaviour meets `ChangesWith`. The formula that finds a
step that changes the writer and not `c`, with `v` the state of `c` there, is
`always { !(c == v && c' == v) }`. -/
theorem W5_weakest (c : ω → γ) (τ : Nat → ω)
    (hag : ∀ φ : TF γ, φ.closed →
      (writerReading c φ Mode.framed τ 0 ↔ declarerReading c φ Mode.framed τ 0)) :
    ChangesWith c τ := by
  intro i hc
  apply Classical.byContradiction
  intro hne
  have hd : declarerReading c
      (TF.always (TF.act (fun a b => ¬ (a = c (τ i) ∧ b = c (τ i))))) Mode.framed τ 0 := by
    show ∀ j, 0 ≤ j → (c (τ (j + 1)) = c (τ j) ∨
      ¬ (c (τ j) = c (τ i) ∧ c (τ (j + 1)) = c (τ i)))
    intro j _
    by_cases e : c (τ (j + 1)) = c (τ j)
    · exact Or.inl e
    · exact Or.inr (fun hh => e (hh.2.trans hh.1.symm))
  have hw := (hag (TF.always (TF.act (fun a b => ¬ (a = c (τ i) ∧ b = c (τ i)))))
    trivial).2 hd
  have hw' : ∀ j, 0 ≤ j → (τ (j + 1) = τ j ∨
      ¬ (c (τ j) = c (τ i) ∧ c (τ (j + 1)) = c (τ i))) := hw
  rcases hw' i (Nat.zero_le i) with e | np
  · exact hne e
  · exact np ⟨rfl, hc⟩

/-- W5, both directions: on a behaviour, the two readings give one verdict for every
formula whose reads are under an operator if and only if each step that changes the writer
changes the instance. -/
theorem W5_iff (c : ω → γ) (τ : Nat → ω) :
    ChangesWith c τ ↔
      ∀ φ : TF γ, φ.closed →
        ∀ m : Mode, (writerReading c φ m τ 0 ↔ declarerReading c φ m τ 0) :=
  ⟨fun h φ _ m => W5_agree c τ h φ m 0,
    fun h => W5_weakest c τ (fun φ hc => h φ hc Mode.framed)⟩

/-- W5, the simple case: a writer with no state outside the instance (`c` shows the whole
state of the writer) meets the condition on every behaviour. -/
theorem W5_no_state_outside (c : ω → γ) (hinj : ∀ s t, c s = c t → s = t) (τ : Nat → ω) :
    ChangesWith c τ :=
  fun i e => hinj _ _ e

/-- ASSUMPTION of W5 for a model: each reachable step that changes the instance of the
writer (`w`) changes the instance `c` inside it. -/
def WriterInside (M : Sys α) (w : α → ω) (c : ω → γ) : Prop :=
  ∀ x y, M.Reach x → M.step x y → c (w y) = c (w x) → w y = w x

/-- Under `WriterInside`, each behaviour of the model meets `ChangesWith`. -/
theorem changesWith_of_inside {M : Sys α} {w : α → ω} {c : ω → γ}
    (hI : WriterInside M w c) {σ : Nat → α} (hσ : M.Run σ) :
    ChangesWith c (fun i => w (σ i)) := by
  intro i e
  rcases hσ.2 i with he | hs
  · exact congrArg w he
  · exact hI _ _ (run_reach hσ i) hs e

/-- W5 for a model: under `WriterInside`, the job with the writer reading and the job with
the declarer reading have one verdict, for every formula and every fairness. -/
theorem W5_job {M : Sys α} {w : α → ω} {c : ω → γ} (hI : WriterInside M w c)
    (fair : (Nat → α) → Prop) (φ : TF γ) (m : Mode) :
    TemporalJob M fair (fun σ => writerReading c φ m (fun i => w (σ i)) 0) ↔
      TemporalJob M fair (fun σ => declarerReading c φ m (fun i => w (σ i)) 0) :=
  ⟨fun h σ hσ hf => (W5_agree c _ (changesWith_of_inside hI hσ) φ m 0).1 (h σ hσ hf),
    fun h σ hσ hf => (W5_agree c _ (changesWith_of_inside hI hσ) φ m 0).2 (h σ hσ hf)⟩

/-- W5, the condition is needed: without it the two readings do not agree (model 1, where
`xgo` changes `outer` and not `c`). -/
theorem W5_needs_condition (m : Mode) :
    ¬ ChangesWith Prod.snd (fun i => (xRun i).2) ∧
      ¬ ∀ (τ : Nat → Nat × Nat) (φ : TF Nat),
        (writerReading Prod.snd φ m τ 0 ↔ declarerReading Prod.snd φ m τ 0) := by
  have hdiff := (W4_readings_differ m).1
  exact ⟨fun h => hdiff.2 ((W5_agree Prod.snd _ h p2 m 0).1 hdiff.1),
    fun h => hdiff.2 ((h (fun i => (xRun i).2) p2).1 hdiff.1)⟩

/-! ## W6: from the module alone to its instance in a larger model -/

/-- W6: the writer reading is sound for the instance of the writer. `C` is the module
alone (its own steps; as an entry its frame is its whole state), `M` is a larger model and
`w` shows the state of the instance of the module. Under R (`RefinesObs`: each step of `M`
leaves the instance as it was or is a step of the module) and `FairTransfers`, a property
that holds for the module alone holds for the instance. It is `D22_of_cell` with the
writer in the place of the cell. -/
theorem W6_writer_sound {M : Sys α} {C : Sys ω} {w : α → ω} {fairM : (Nat → α) → Prop}
    {fairC : (Nat → ω) → Prop} (hR : RefinesObs M C w)
    (hF : FairTransfers M w fairM fairC) (φ : TF ω) (m : Mode)
    (h : TemporalJob C fairC (fun τ => φ.polAt (fun s => s) m τ 0)) :
    TemporalJob M fairM (fun σ => φ.polAt (fun s => s) m (fun i => w (σ i)) 0) :=
  D22_of_cell hR hF (fun τ => φ.polAt (fun s => s) m τ 0) h

/-- W6 on one behaviour: the writer reading of a formula whose reads are under an operator
has one value on the states `τ` of the instance of the writer and on `τ` with steps of the
rest of the model between its steps (`Stretch`). It is `D22_polarity` with the writer in
the place of the cell. -/
theorem W6_stretch {f : Nat → Nat} (hf : Stretch f) (τ : Nat → ω) (φ : TF ω)
    (hc : φ.closed) (m : Mode) :
    φ.polAt (fun s => s) m (fun i => τ (f i)) 0 ↔ φ.polAt (fun s => s) m τ 0 :=
  (polAt_id (fun i => τ (f i)) φ m 0).trans
    ((D22_polarity hf τ φ hc m).trans (polAt_id τ φ m 0).symm)

/-- The cell alone: `init { n = 0 }`, `step { go }`. -/
def cell : Sys Nat where
  init n := n = 0
  step n k := cellGo n k

/-- A larger model `(b.n, e)`: its one step takes `b.go` and changes the other state `e`
in the same step. It meets R for the cell. -/
def jointGo : Sys (Nat × Nat) where
  init s := s.1 = 0 ∧ s.2 = 0
  step s t := t.1 = 1 - s.1 ∧ t.2 = 1 - s.2

/-- The behaviour of `jointGo` that steps for ever. -/
def jRun : Nat → Nat × Nat := fun i => (i % 2, i % 2)

/-- `jRun` is a behaviour of `jointGo`. -/
theorem jRun_run : jointGo.Run jRun := by
  refine ⟨⟨rfl, rfl⟩, fun i => Or.inr ⟨?_, ?_⟩⟩
  · show (i + 1) % 2 = 1 - i % 2
    omega
  · show (i + 1) % 2 = 1 - i % 2
    omega

/-- `jRun` meets the fairness of the step. -/
theorem jRun_fair : WF (fun _ => True) jointGo.step jRun := by
  intro _ n
  refine ⟨n, Nat.le_refl n, ?_⟩
  show jointGo.step (jRun n) (jRun (n + 1))
  refine ⟨?_, ?_⟩
  · show (n + 1) % 2 = 1 - n % 2
    omega
  · show (n + 1) % 2 = 1 - n % 2
    omega

/-- W6, the limit: W6 needs a formula that reads the state of the writer alone. The
relation of a name read over the whole model, "`go` of the instance, and each other state
of the model unchanged" (`aloneStep` with the rest of the whole model), is no such formula.
`always { eventually { go } }` under `fair go` holds for the cell alone. In `jointGo`,
which meets R and `FairTransfers`, it holds with the inline relation (by W6) and FAILS
with the relation of the name: no step leaves the other state unchanged. -/
theorem W6_whole_model_relation_fails :
    RefinesObs jointGo cell Prod.fst ∧
      FairTransfers jointGo Prod.fst (WF (fun _ => True) jointGo.step)
        (WF (fun _ => True) cell.step) ∧
      TemporalJob cell (WF (fun _ => True) cell.step) (often (angleStep cellGo)) ∧
      TemporalJob jointGo (WF (fun _ => True) jointGo.step)
        (fun σ => often (angleStep cellGo) (fun i => (σ i).1)) ∧
      ¬ TemporalJob jointGo (WF (fun _ => True) jointGo.step)
        (fun σ => Inf (fun i =>
          readAt Mode.angle Prod.fst (aloneStep Prod.fst Prod.snd cellGo)
            (σ i) (σ (i + 1)))) := by
  have hR : RefinesObs jointGo cell Prod.fst :=
    ⟨fun _ hx => hx.1, fun _ _ _ hs => Or.inr hs.1⟩
  have hF : FairTransfers jointGo Prod.fst (WF (fun _ => True) jointGo.step)
      (WF (fun _ => True) cell.step) := by
    intro σ _ hw _ n
    obtain ⟨i, hni, hs⟩ := hw ⟨0, fun _ _ => trivial⟩ n
    exact ⟨i, hni, hs.1⟩
  have hC : TemporalJob cell (WF (fun _ => True) cell.step) (often (angleStep cellGo)) := by
    intro τ _ hw n
    obtain ⟨i, hni, hs⟩ := hw ⟨0, fun _ _ => trivial⟩ n
    have hs' : τ (i + 1) = 1 - τ i := hs
    refine ⟨i, hni, ?_, hs⟩
    show τ (i + 1) ≠ τ i
    omega
  refine ⟨hR, hF, hC, D22_of_cell hR hF (often (angleStep cellGo)) hC, fun h => ?_⟩
  have h1 : Inf (fun i =>
      readAt Mode.angle Prod.fst (aloneStep Prod.fst Prod.snd cellGo)
        (jRun i) (jRun (i + 1))) :=
    h jRun jRun_run jRun_fair
  obtain ⟨i, _, hr⟩ := h1 0
  have hr' : (i + 1) % 2 ≠ i % 2 ∧ ((i + 1) % 2 = 1 - i % 2 ∧ (i + 1) % 2 = i % 2) := hr
  exact hr'.1 hr'.2.2

end WriterFrame

end Talia
