/-!
# What a stopped search reports

Statements about the VERDICT of a breadth-first search that is stopped before it finishes (a state
limit, a time limit, a memory or disk stop, an interrupt). They do not say how the engine orders
its states (`DiscoveryOrder.lean` does); they say what the report may say at a stop.

The model (abstract, not the Rust code, and one worker):

- A graph `Graph σ`: a list of initial states and a successor function.
- A configuration `Cfg`: `stored` (the states admitted, in order), `expd` (the stored states that
  are already expanded, in order; always a prefix of `stored`), `pend` (the candidates that wait to
  be stored: the initial states, then the successors of the last expansion).
- One `step` does ONE event: it stores one candidate (when it is new) or drops it (when it is
  seen), or, when no candidate waits, it expands the next stored state. A stop is any `run g k`:
  the configuration after `k` events. A state limit `N` is the first stop `k` with `N` stored
  states (`LimitStop`: the engine stops right after it admits the `N`-th state). A timeout, a memory stop, a disk stop and an
  interrupt are an arbitrary `k`: the theorems below hold for every `k`.
- A property is `bad : σ → Bool` (an invariant, or an `always` over the state only: the state
  violates it when `bad` holds). A violation of the whole graph: `∃ s, Reach g s ∧ bad s`.
- The verdict is `ce s` (a counterexample at `s`), `holds`, or `notChecked`. `holds` needs a run that
  has finished (`isFinal`: nothing waits and every stored state is expanded).
- (a) `verdictA`: CHECK AT STORE. The first stored state with `bad` is the counterexample.
  This is the worker loop (a state is checked when it is stored).
- (b) `verdictB`: CHECK AT EXPANSION. The first expanded state with `bad` is the counterexample.
  This is the old ordered path.

What is proved (no unfinished proof, no extra assumption, no `native_decide`; see the printed list at
the end):

1. S1 `verdictA_ce_reach`, `verdictB_ce_reach`: a counterexample of a stopped run is a reachable bad
   state (`Reach` is a path from an initial state: the trace replays).
2. S2 `verdictA_holds_sound`, `verdictB_holds_sound`: `holds` is never reported when a bad state is
   reachable. `verdictA_notFinal`: a run that has not finished never reports `holds`.
3. S4 `verdictA_mono`, `verdictB_mono`, `limitA_mono`: a counterexample at a stop `k` is the same
   counterexample at every later stop; a larger state limit stops later (`limitStop_mono`), so a
   counterexample at limit `N` is one at every larger limit. `verdictA_final_iff`: at a finished
   run `ce` is reported exactly when the graph is violated, so the unbounded run says violation.
4. `verdictB_dominated`, `verdictB_final`: (b) reports `ce` at a stop only if (a) reports `ce` at
   the same stop; at a finished run the two verdicts are equal. `gap_example`: a checked `example`
   where (a) reports `ce` and (b) reports `notChecked` at the same stop.
5. Views. `Cfg.stepV`, `runV`: the search that keeps one state for each class of a view `vw`.
   `viewA_ce_reach`: a counterexample under a view is still a real one (S1).
   `viewA_holds_sound`: `holds` under a view is sound when the property is constant on each view
   class (`ConstOn`) AND the view is a congruence of the successor relation (`Congruent`: states of
   one class have successors in the same classes). `view_gap_const_only`, `view_gap_cong_only`:
   the two examples where only one of the two conditions holds and `holds` is wrong.

What the model leaves out (it says nothing about these):

- Several workers, levels, the order in which a limit cuts a level (the model has one order),
  the batch publication of the ordered path, files and disk, fingerprints (a collision makes
  `seen` wrong; see `DiscoveryOrder.lean` item E for the arrival order only).
- Liveness (`eventually`, `always eventually`, fairness): their verdict needs the whole graph, and
  a stopped graph has none: the model only says that the engine must not report `holds` then.
  Deadlock is the case `succ s = []`; it is not a separate property here.
- Constraints and symmetry. A constraint is a graph with fewer edges (the constrained graph is
  the graph); symmetry is a view whose classes are the orbits.
- That the Rust code implements `step`. That is a statement about code; `StopVerdictTest` in
  `src/explore/stop_verdict_tests.rs` tests it by running.
-/

set_option linter.unusedSectionVars false

namespace Talia.Search.StopVerdict

universe u

variable {σ : Type u} [DecidableEq σ]

/-- A graph: the initial states and the successor function. -/
structure Graph (σ : Type u) where
  init : List σ
  succ : σ → List σ

/-- Reachable states: a path from an initial state. -/
inductive Reach (g : Graph σ) : σ → Prop
  | init {s : σ} : s ∈ g.init → Reach g s
  | step {p s : σ} : Reach g p → s ∈ g.succ p → Reach g s

/-- The search state. -/
structure Cfg (σ : Type u) where
  stored : List σ
  expd : List σ
  pend : List σ

/-- Nothing waits and every stored state is expanded. -/
def Cfg.isFinal (c : Cfg σ) : Bool :=
  c.pend.isEmpty && (c.stored[c.expd.length]?).isNone

/-- One event of the search. -/
def Cfg.step (g : Graph σ) (c : Cfg σ) : Cfg σ :=
  match c.pend with
  | s :: r =>
    if s ∈ c.stored then { c with pend := r }
    else { c with stored := c.stored ++ [s], pend := r }
  | [] =>
    match c.stored[c.expd.length]? with
    | some p => { c with expd := c.expd ++ [p], pend := g.succ p }
    | none => c

/-- The configuration after `k` events. -/
def run (g : Graph σ) : Nat → Cfg σ
  | 0 => ⟨[], [], g.init⟩
  | k + 1 => (run g k).step g

/-- The verdict of a run. -/
inductive Verdict (σ : Type u)
  | ce (s : σ)
  | holds
  | notChecked
  deriving DecidableEq

/-- The verdict when the states of `checked` are the ones that were checked. -/
def verdictWith (bad : σ → Bool) (checked : List σ) (c : Cfg σ) : Verdict σ :=
  match checked.find? bad with
  | some s => .ce s
  | none => if c.isFinal then .holds else .notChecked

/-- (a) Check at store (the worker loop). -/
def verdictA (bad : σ → Bool) (c : Cfg σ) : Verdict σ := verdictWith bad c.stored c

/-- (b) Check at expansion (the old ordered path). -/
def verdictB (bad : σ → Bool) (c : Cfg σ) : Verdict σ := verdictWith bad c.expd c

/-! ## The invariant of a run -/

structure Inv (g : Graph σ) (c : Cfg σ) : Prop where
  stored_reach : ∀ s ∈ c.stored, Reach g s
  pend_reach : ∀ s ∈ c.pend, Reach g s
  expd_prefix : c.expd <+: c.stored
  closed : ∀ p ∈ c.expd, ∀ t ∈ g.succ p, t ∈ c.stored ∨ t ∈ c.pend
  inits : ∀ s ∈ g.init, s ∈ c.stored ∨ s ∈ c.pend

theorem inv_start (g : Graph σ) : Inv g (run g 0) :=
  { stored_reach := by simp [run]
    pend_reach := fun s h => Reach.init (by simpa [run] using h)
    expd_prefix := by simp [run]
    closed := by simp [run]
    inits := fun s h => Or.inr (by simpa [run] using h) }

theorem inv_step (g : Graph σ) (c : Cfg σ) (h : Inv g c) : Inv g (c.step g) := by
  obtain ⟨hs, hp, hx, hc, hi⟩ := h
  rcases c with ⟨st, ex, pe⟩
  simp only at hs hp hx hc hi
  cases pe with
  | cons s r =>
    by_cases hm : s ∈ st
    · simp only [Cfg.step, hm, if_true]
      refine ⟨hs, fun x hx' => hp x (List.mem_cons_of_mem _ hx'), hx, ?_, ?_⟩
      · intro p hp' t ht
        rcases hc p hp' t ht with h1 | h1
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact Or.inl (h2 ▸ hm)
          · exact Or.inr h2
      · intro x hx'
        rcases hi x hx' with h1 | h1
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact Or.inl (h2 ▸ hm)
          · exact Or.inr h2
    · simp only [Cfg.step, hm, if_false]
      refine ⟨?_, fun x hx' => hp x (List.mem_cons_of_mem _ hx'), ?_, ?_, ?_⟩
      · intro x hx'
        rcases List.mem_append.mp hx' with h1 | h1
        · exact hs x h1
        · rw [List.mem_singleton.mp h1]; exact hp s (List.mem_cons_self ..)
      · exact hx.trans (List.prefix_append _ _)
      · intro p hp' t ht
        rcases hc p hp' t ht with h1 | h1
        · exact Or.inl (List.mem_append_left _ h1)
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact Or.inl (List.mem_append_right _ (by simp [h2]))
          · exact Or.inr h2
      · intro x hx'
        rcases hi x hx' with h1 | h1
        · exact Or.inl (List.mem_append_left _ h1)
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact Or.inl (List.mem_append_right _ (by simp [h2]))
          · exact Or.inr h2
  | nil =>
    simp only [Cfg.step]
    cases hq : st[ex.length]? with
    | none => dsimp only; exact ⟨hs, hp, hx, hc, hi⟩
    | some p =>
      dsimp only
      have hpst : p ∈ st := List.mem_of_getElem? hq
      refine ⟨hs, ?_, ?_, ?_, ?_⟩
      · intro x hx'
        exact (hs p hpst |> fun hr => Reach.step hr hx')
      · obtain ⟨t, ht⟩ := hx
        subst ht
        have : (ex ++ t)[ex.length]? = t[0]? := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [hq] at this
        cases t with
        | nil => simp at this
        | cons a t' =>
          simp at this
          subst this
          exact ⟨t', by simp⟩
      · intro q hq' t ht
        rcases List.mem_append.mp hq' with h1 | h1
        · rcases hc q h1 t ht with h2 | h2
          · exact Or.inl h2
          · simp at h2
        · rw [List.mem_singleton.mp h1] at ht
          exact Or.inr ht
      · intro x hx'
        rcases hi x hx' with h1 | h1
        · exact Or.inl h1
        · simp at h1

theorem inv_run (g : Graph σ) (k : Nat) : Inv g (run g k) := by
  induction k with
  | zero => exact inv_start g
  | succ k ih => exact inv_step g _ ih

/-! ## A finished run holds every reachable state -/

theorem final_expd (g : Graph σ) (c : Cfg σ) (h : Inv g c) (hf : c.isFinal = true) :
    c.expd = c.stored := by
  have hl : c.stored.length ≤ c.expd.length := by
    simp only [Cfg.isFinal, Bool.and_eq_true, Option.isNone_iff_eq_none] at hf
    exact List.getElem?_eq_none_iff.mp hf.2
  exact List.IsPrefix.eq_of_length h.expd_prefix
    (Nat.le_antisymm h.expd_prefix.length_le hl)

theorem final_complete (g : Graph σ) (c : Cfg σ) (h : Inv g c) (hf : c.isFinal = true) :
    ∀ s, Reach g s → s ∈ c.stored := by
  have hp : c.pend = [] := by
    simp only [Cfg.isFinal, Bool.and_eq_true, List.isEmpty_iff] at hf
    exact hf.1
  have he := final_expd g c h hf
  intro s hs
  induction hs with
  | init hi =>
    rcases h.inits _ hi with h1 | h1
    · exact h1
    · simp [hp] at h1
  | step hr hsu ih =>
    rename_i p s'
    have hpe : p ∈ c.expd := he ▸ ih
    rcases h.closed p hpe s' hsu with h1 | h1
    · exact h1
    · simp [hp] at h1

/-! ## S1: a counterexample is a violation -/

theorem verdictA_ce_reach (g : Graph σ) (bad : σ → Bool) (k : Nat) (s : σ)
    (h : verdictA bad (run g k) = .ce s) : Reach g s ∧ bad s = true := by
  unfold verdictA verdictWith at h
  cases hf : (run g k).stored.find? bad with
  | none => simp only [hf] at h; by_cases hb : (run g k).isFinal = true <;> simp [hb] at h
  | some t =>
    simp only [hf, Verdict.ce.injEq] at h
    subst h
    exact ⟨(inv_run g k).stored_reach _ (List.mem_of_find?_eq_some hf), List.find?_some hf⟩

theorem verdictB_ce_reach (g : Graph σ) (bad : σ → Bool) (k : Nat) (s : σ)
    (h : verdictB bad (run g k) = .ce s) : Reach g s ∧ bad s = true := by
  unfold verdictB verdictWith at h
  cases hf : (run g k).expd.find? bad with
  | none => simp only [hf] at h; by_cases hb : (run g k).isFinal = true <;> simp [hb] at h
  | some t =>
    simp only [hf, Verdict.ce.injEq] at h
    subst h
    have hm := List.mem_of_find?_eq_some hf
    exact ⟨(inv_run g k).stored_reach _ ((inv_run g k).expd_prefix.subset hm),
      List.find?_some hf⟩

/-! ## S2: `holds` is sound -/

theorem verdictA_notFinal (bad : σ → Bool) (c : Cfg σ) (hf : c.isFinal = false) :
    verdictA bad c ≠ .holds := by
  unfold verdictA verdictWith
  cases c.stored.find? bad <;> simp [hf]

theorem verdictA_holds_sound (g : Graph σ) (bad : σ → Bool) (k : Nat)
    (h : verdictA bad (run g k) = .holds) : ∀ s, Reach g s → bad s = false := by
  unfold verdictA verdictWith at h
  cases hf : (run g k).stored.find? bad with
  | some t => simp [hf] at h
  | none =>
    simp only [hf] at h
    have hfin : (run g k).isFinal = true := by
      by_cases hb : (run g k).isFinal = true
      · exact hb
      · simp [hb] at h
    intro s hs
    have hin := final_complete g _ (inv_run g k) hfin s hs
    have := List.find?_eq_none.mp hf s hin
    simpa using this

theorem verdictB_holds_sound (g : Graph σ) (bad : σ → Bool) (k : Nat)
    (h : verdictB bad (run g k) = .holds) : ∀ s, Reach g s → bad s = false := by
  unfold verdictB verdictWith at h
  cases hf : (run g k).expd.find? bad with
  | some t => simp [hf] at h
  | none =>
    simp only [hf] at h
    have hfin : (run g k).isFinal = true := by
      by_cases hb : (run g k).isFinal = true
      · exact hb
      · simp [hb] at h
    intro s hs
    have hin := final_complete g _ (inv_run g k) hfin s hs
    rw [← final_expd g _ (inv_run g k) hfin] at hin
    have := List.find?_eq_none.mp hf s hin
    simpa using this

/-! ## S4: monotone -/

theorem step_prefix (g : Graph σ) (c : Cfg σ) : c.stored <+: (c.step g).stored ∧ c.expd <+: (c.step g).expd := by
  rcases c with ⟨st, ex, pe⟩
  cases pe with
  | cons s r =>
    by_cases hm : s ∈ st
    · simp [Cfg.step, hm]
    · simp only [Cfg.step, hm, if_false]
      exact ⟨List.prefix_append _ _, List.prefix_refl _⟩
  | nil =>
    simp only [Cfg.step]
    cases hq : st[ex.length]? with
    | none => simp
    | some p => dsimp only; exact ⟨List.prefix_refl _, List.prefix_append _ _⟩

theorem run_prefix (g : Graph σ) (k n : Nat) :
    (run g k).stored <+: (run g (k + n)).stored ∧ (run g k).expd <+: (run g (k + n)).expd := by
  induction n with
  | zero => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | succ n ih =>
    have := step_prefix g (run g (k + n))
    exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩

theorem find_prefix {l1 l2 : List σ} (p : σ → Bool) (h : l1 <+: l2) (s : σ)
    (hs : l1.find? p = some s) : l2.find? p = some s := by
  obtain ⟨t, rfl⟩ := h
  simp [List.find?_append, hs]

theorem verdictA_mono (g : Graph σ) (bad : σ → Bool) (k k' : Nat) (hk : k ≤ k') (s : σ)
    (h : verdictA bad (run g k) = .ce s) : verdictA bad (run g k') = .ce s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold verdictA verdictWith at h ⊢
  cases hf : (run g k).stored.find? bad with
  | none => simp only [hf] at h; by_cases hb : (run g k).isFinal = true <;> simp [hb] at h
  | some t =>
    simp only [hf, Verdict.ce.injEq] at h
    subst h
    simp [find_prefix bad (run_prefix g k n).1 t hf]

theorem verdictB_mono (g : Graph σ) (bad : σ → Bool) (k k' : Nat) (hk : k ≤ k') (s : σ)
    (h : verdictB bad (run g k) = .ce s) : verdictB bad (run g k') = .ce s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold verdictB verdictWith at h ⊢
  cases hf : (run g k).expd.find? bad with
  | none => simp only [hf] at h; by_cases hb : (run g k).isFinal = true <;> simp [hb] at h
  | some t =>
    simp only [hf, Verdict.ce.injEq] at h
    subst h
    simp [find_prefix bad (run_prefix g k n).2 t hf]

/-- The run does not move once it has finished. -/
theorem step_final (g : Graph σ) (c : Cfg σ) (hf : c.isFinal = true) : c.step g = c := by
  rcases c with ⟨st, ex, pe⟩
  simp only [Cfg.isFinal, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hf
  obtain ⟨h1, h2⟩ := hf
  subst h1
  simp [Cfg.step, h2]

theorem run_final_stable (g : Graph σ) (k n : Nat) (hf : (run g k).isFinal = true) :
    run g (k + n) = run g k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (run g (k + n)).step g = _
    rw [ih]; exact step_final g _ hf

/-- At a finished run, `ce` is reported exactly when the graph has a reachable bad state. -/
theorem verdictA_final_iff (g : Graph σ) (bad : σ → Bool) (k : Nat) (hf : (run g k).isFinal = true) :
    (∃ s, verdictA bad (run g k) = .ce s) ↔ ∃ s, Reach g s ∧ bad s = true := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, verdictA_ce_reach g bad k s hs⟩
  · rintro ⟨s, hr, hb⟩
    have hin := final_complete g _ (inv_run g k) hf s hr
    unfold verdictA verdictWith
    cases hq : (run g k).stored.find? bad with
    | some t => exact ⟨t, by simp⟩
    | none =>
      have := List.find?_eq_none.mp hq s hin
      simp [hb] at this

/-- A counterexample at any stop is a counterexample of the finished run: the unbounded run
reports a violation too. -/
theorem stopped_ce_then_unbounded_ce (g : Graph σ) (bad : σ → Bool) (k K : Nat) (s : σ)
    (hf : (run g K).isFinal = true) (h : verdictA bad (run g k) = .ce s) :
    ∃ s', verdictA bad (run g K) = .ce s' := by
  by_cases hk : k ≤ K
  · exact ⟨s, verdictA_mono g bad k K hk s h⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hk)
    rw [run_final_stable g K n hf] at h
    exact ⟨s, h⟩

/-- The states stored never go down as the run goes on. -/
theorem stored_length_mono (g : Graph σ) {k k' : Nat} (hk : k ≤ k') :
    (run g k).stored.length ≤ (run g k').stored.length := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact (run_prefix g k n).1.length_le

/-- A state limit `N` stops the run at the first stop with `N` states stored (the engine stops
right after it admits the `N`-th state; the new state is checked when the loop checks at store). -/
def LimitStop (g : Graph σ) (N k : Nat) : Prop :=
  N ≤ (run g k).stored.length ∧ ∀ j, j < k → (run g j).stored.length < N

theorem limitStop_mono (g : Graph σ) {N N' k k' : Nat} (hN : N ≤ N')
    (h : LimitStop g N k) (h' : LimitStop g N' k') : k ≤ k' := by
  rcases Nat.lt_or_ge k' k with hlt | hge
  · have := h.2 k' hlt
    have := h'.1
    omega
  · exact hge

/-- S4 for a state limit: a counterexample at limit `N` is one at every larger limit. -/
theorem limitA_mono (g : Graph σ) (bad : σ → Bool) {N N' k k' : Nat} (hN : N ≤ N')
    (h : LimitStop g N k) (h' : LimitStop g N' k') (s : σ)
    (hv : verdictA bad (run g k) = .ce s) : verdictA bad (run g k') = .ce s :=
  verdictA_mono g bad k k' (limitStop_mono g hN h h') s hv

/-! ## The difference between (a) and (b) -/

theorem verdictB_dominated (g : Graph σ) (bad : σ → Bool) (k : Nat) (s : σ)
    (h : verdictB bad (run g k) = .ce s) : ∃ s', verdictA bad (run g k) = .ce s' := by
  unfold verdictB verdictWith at h
  cases hf : (run g k).expd.find? bad with
  | none => simp only [hf] at h; by_cases hb : (run g k).isFinal = true <;> simp [hb] at h
  | some t =>
    have hm := List.mem_of_find?_eq_some hf
    have hb := List.find?_some hf
    have hst : t ∈ (run g k).stored := (inv_run g k).expd_prefix.subset hm
    unfold verdictA verdictWith
    cases hq : (run g k).stored.find? bad with
    | some u => exact ⟨u, by simp⟩
    | none =>
      have := List.find?_eq_none.mp hq t hst
      simp [hb] at this

theorem verdictB_final (g : Graph σ) (bad : σ → Bool) (k : Nat) (hf : (run g k).isFinal = true) :
    verdictB bad (run g k) = verdictA bad (run g k) := by
  unfold verdictA verdictB
  rw [final_expd g _ (inv_run g k) hf]

/-- A path of 6 states `0 → 1 → … → 5`; the state `3` is bad. -/
def chain : Graph Nat := ⟨[0], fun n => if n < 5 then [n + 1] else []⟩

/-- After 7 events (store 0, expand 0, store 1, expand 1, store 2, expand 2, store 3) the state `3`
is stored and not expanded: (a) reports it, (b) does not. -/
example : verdictA (fun n => n == 3) (run chain 7) = .ce 3 ∧
    verdictB (fun n => n == 3) (run chain 7) = .notChecked := by decide

/-- With a state limit of 4 the run stops at the stop 7: the same stop as above. -/
example : LimitStop chain 4 7 := ⟨by decide, by decide⟩

/-- (b) catches up: after 8 events (expand 3) both report the counterexample. -/
example : verdictA (fun n => n == 3) (run chain 8) = .ce 3 ∧
    verdictB (fun n => n == 3) (run chain 8) = .ce 3 := by decide

/-- On a run that stopped at its first event nothing is reported by either. -/
example : verdictA (fun n => n == 3) (run chain 1) = .notChecked := by decide

/-! ## Views: one stored state for each class -/

section View

variable {τ : Type u} [DecidableEq τ]

/-- The event of the search under a view: a candidate is seen when its CLASS is stored. -/
def Cfg.stepV (g : Graph σ) (vw : σ → τ) (c : Cfg σ) : Cfg σ :=
  match c.pend with
  | s :: r =>
    if vw s ∈ c.stored.map vw then { c with pend := r }
    else { c with stored := c.stored ++ [s], pend := r }
  | [] =>
    match c.stored[c.expd.length]? with
    | some p => { c with expd := c.expd ++ [p], pend := g.succ p }
    | none => c

def runV (g : Graph σ) (vw : σ → τ) : Nat → Cfg σ
  | 0 => ⟨[], [], g.init⟩
  | k + 1 => (runV g vw k).stepV g vw

/-- The property is constant on each class of the view (on the reachable states). -/
def ConstOn (g : Graph σ) (vw : σ → τ) (bad : σ → Bool) : Prop :=
  ∀ s t, Reach g s → Reach g t → vw s = vw t → bad s = bad t

/-- The view is a congruence of the successor relation (on the reachable states): a successor of
a state has the class of a successor of every state of the same class. -/
def Congruent (g : Graph σ) (vw : σ → τ) : Prop :=
  ∀ s t, Reach g s → Reach g t → vw s = vw t → ∀ s' ∈ g.succ s, ∃ t' ∈ g.succ t, vw s' = vw t'

structure InvV (g : Graph σ) (vw : σ → τ) (c : Cfg σ) : Prop where
  stored_reach : ∀ s ∈ c.stored, Reach g s
  pend_reach : ∀ s ∈ c.pend, Reach g s
  expd_prefix : c.expd <+: c.stored
  closed : ∀ p ∈ c.expd, ∀ t ∈ g.succ p, vw t ∈ c.stored.map vw ∨ t ∈ c.pend
  inits : ∀ s ∈ g.init, vw s ∈ c.stored.map vw ∨ s ∈ c.pend

theorem invV_step (g : Graph σ) (vw : σ → τ) (c : Cfg σ) (h : InvV g vw c) :
    InvV g vw (c.stepV g vw) := by
  obtain ⟨hs, hp, hx, hc, hi⟩ := h
  rcases c with ⟨st, ex, pe⟩
  simp only at hs hp hx hc hi
  cases pe with
  | cons s r =>
    by_cases hm : vw s ∈ st.map vw
    · simp only [Cfg.stepV, hm, if_true]
      refine ⟨hs, fun x hx' => hp x (List.mem_cons_of_mem _ hx'), hx, ?_, ?_⟩
      · intro p hp' t ht
        rcases hc p hp' t ht with h1 | h1
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact Or.inl (h2 ▸ hm)
          · exact Or.inr h2
      · intro x hx'
        rcases hi x hx' with h1 | h1
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact Or.inl (h2 ▸ hm)
          · exact Or.inr h2
    · simp only [Cfg.stepV, hm, if_false]
      refine ⟨?_, fun x hx' => hp x (List.mem_cons_of_mem _ hx'), ?_, ?_, ?_⟩
      · intro x hx'
        rcases List.mem_append.mp hx' with h1 | h1
        · exact hs x h1
        · rw [List.mem_singleton.mp h1]; exact hp s (List.mem_cons_self ..)
      · exact hx.trans (List.prefix_append _ _)
      · intro p hp' t ht
        rcases hc p hp' t ht with h1 | h1
        · rcases List.mem_map.mp h1 with ⟨y, hy, hy'⟩
          exact Or.inl (List.mem_map.mpr ⟨y, List.mem_append_left _ hy, hy'⟩)
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact Or.inl (List.mem_map.mpr ⟨s, List.mem_append_right _ (by simp), by rw [h2]⟩)
          · exact Or.inr h2
      · intro x hx'
        rcases hi x hx' with h1 | h1
        · rcases List.mem_map.mp h1 with ⟨y, hy, hy'⟩
          exact Or.inl (List.mem_map.mpr ⟨y, List.mem_append_left _ hy, hy'⟩)
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact Or.inl (List.mem_map.mpr ⟨s, List.mem_append_right _ (by simp), by rw [h2]⟩)
          · exact Or.inr h2
  | nil =>
    simp only [Cfg.stepV]
    cases hq : st[ex.length]? with
    | none => dsimp only; exact ⟨hs, hp, hx, hc, hi⟩
    | some p =>
      dsimp only
      have hpst : p ∈ st := List.mem_of_getElem? hq
      refine ⟨hs, ?_, ?_, ?_, ?_⟩
      · intro x hx'
        exact (hs p hpst |> fun hr => Reach.step hr hx')
      · obtain ⟨t, ht⟩ := hx
        subst ht
        have : (ex ++ t)[ex.length]? = t[0]? := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [hq] at this
        cases t with
        | nil => simp at this
        | cons a t' =>
          simp at this
          subst this
          exact ⟨t', by simp⟩
      · intro q hq' t ht
        rcases List.mem_append.mp hq' with h1 | h1
        · rcases hc q h1 t ht with h2 | h2
          · exact Or.inl h2
          · simp at h2
        · rw [List.mem_singleton.mp h1] at ht
          exact Or.inr ht
      · intro x hx'
        rcases hi x hx' with h1 | h1
        · exact Or.inl h1
        · simp at h1

theorem invV_run (g : Graph σ) (vw : σ → τ) (k : Nat) : InvV g vw (runV g vw k) := by
  induction k with
  | zero =>
    exact { stored_reach := by simp [runV]
            pend_reach := fun s h => Reach.init (by simpa [runV] using h)
            expd_prefix := by simp [runV]
            closed := by simp [runV]
            inits := fun s h => Or.inr (by simpa [runV] using h) }
  | succ k ih => exact invV_step g vw _ ih

/-- Check at store under a view. -/
def viewA (vw : σ → τ) (bad : σ → Bool) (g : Graph σ) (k : Nat) : Verdict σ :=
  verdictWith bad (runV g vw k).stored (runV g vw k)

/-- S1 under a view: a counterexample is a real violation. -/
theorem viewA_ce_reach (g : Graph σ) (vw : σ → τ) (bad : σ → Bool) (k : Nat) (s : σ)
    (h : viewA vw bad g k = .ce s) : Reach g s ∧ bad s = true := by
  unfold viewA verdictWith at h
  cases hf : (runV g vw k).stored.find? bad with
  | none => simp only [hf] at h; by_cases hb : (runV g vw k).isFinal = true <;> simp [hb] at h
  | some t =>
    simp only [hf, Verdict.ce.injEq] at h
    subst h
    exact ⟨(invV_run g vw k).stored_reach _ (List.mem_of_find?_eq_some hf), List.find?_some hf⟩

/-- At a finished run under a congruent view, every reachable state has the class of a stored one. -/
theorem viewFinal_complete (g : Graph σ) (vw : σ → τ) (hcong : Congruent g vw) (c : Cfg σ)
    (h : InvV g vw c) (hf : c.isFinal = true) :
    ∀ s, Reach g s → vw s ∈ c.stored.map vw := by
  have hp : c.pend = [] := by
    simp only [Cfg.isFinal, Bool.and_eq_true, List.isEmpty_iff] at hf
    exact hf.1
  have he : c.expd = c.stored := by
    have hl : c.stored.length ≤ c.expd.length := by
      simp only [Cfg.isFinal, Bool.and_eq_true, Option.isNone_iff_eq_none] at hf
      exact List.getElem?_eq_none_iff.mp hf.2
    exact List.IsPrefix.eq_of_length h.expd_prefix (Nat.le_antisymm h.expd_prefix.length_le hl)
  intro s hs
  induction hs with
  | init hi =>
    rcases h.inits _ hi with h1 | h1
    · exact h1
    · simp [hp] at h1
  | step hr hsu ih =>
    rename_i p s'
    obtain ⟨q, hq, hqp⟩ := List.mem_map.mp ih
    obtain ⟨t', ht', hcl⟩ := hcong p q hr (h.stored_reach q hq) hqp.symm s' hsu
    have hqe : q ∈ c.expd := he ▸ hq
    rcases h.closed q hqe t' ht' with h1 | h1
    · rw [hcl]; exact h1
    · simp [hp] at h1

/-- Soundness of `holds` under a view: the property is constant on each class and the view is a
congruence of the successors. -/
theorem viewA_holds_sound (g : Graph σ) (vw : σ → τ) (bad : σ → Bool)
    (hconst : ConstOn g vw bad) (hcong : Congruent g vw) (k : Nat)
    (h : viewA vw bad g k = .holds) : ∀ s, Reach g s → bad s = false := by
  unfold viewA verdictWith at h
  cases hf : (runV g vw k).stored.find? bad with
  | some t => simp [hf] at h
  | none =>
    simp only [hf] at h
    have hfin : (runV g vw k).isFinal = true := by
      by_cases hb : (runV g vw k).isFinal = true
      · exact hb
      · simp [hb] at h
    intro s hs
    have hin := viewFinal_complete g vw hcong _ (invV_run g vw k) hfin s hs
    obtain ⟨q, hq, hqs⟩ := List.mem_map.mp hin
    have h1 := List.find?_eq_none.mp hf q hq
    have h2 := hconst q s ((invV_run g vw k).stored_reach q hq) hs hqs
    simp at h1
    rw [← h2]; simpa using h1

/-- `holds` is wrong when the property is not constant on a class (the view is a congruence):
states `0 → 1 → 2 → 1`, classes `{0,2}` and `{1}`, bad = `2`. The search never stores `2`. -/
def vgraph1 : Graph Nat :=
  ⟨[0], fun n => if n == 0 then [1] else if n == 1 then [2] else if n == 2 then [1] else []⟩

theorem vgraph1_reach {n : Nat} (h : Reach vgraph1 n) : n < 3 := by
  induction h with
  | init hi => simp [vgraph1] at hi; omega
  | step hr hsu ih =>
    rename_i p s
    simp only [vgraph1] at hsu
    by_cases a : (p == 0) = true <;> by_cases b : (p == 1) = true <;>
      by_cases c : (p == 2) = true <;> simp [a, b, c] at hsu <;> omega

theorem vgraph1_cong_aux : ∀ s, s < 3 → ∀ t, t < 3 → s % 2 = t % 2 →
    ∀ s' ∈ vgraph1.succ s, ∃ t' ∈ vgraph1.succ t, s' % 2 = t' % 2 := by
  decide

theorem vgraph1_congruent : Congruent vgraph1 (fun n => n % 2) := fun s t hs ht hst =>
  vgraph1_cong_aux s (vgraph1_reach hs) t (vgraph1_reach ht) hst

theorem view_gap_const_only :
    viewA (fun n : Nat => n % 2) (fun n => n == 2) vgraph1 8 = .holds ∧
    Reach vgraph1 2 ∧ (2 == 2) = true ∧ Congruent vgraph1 (fun n => n % 2) := by
  have r0 : Reach vgraph1 0 := Reach.init (by simp [vgraph1])
  have r1 : Reach vgraph1 1 := Reach.step (p := 0) r0 (by simp [vgraph1])
  have r2 : Reach vgraph1 2 := Reach.step (p := 1) r1 (by simp [vgraph1])
  exact ⟨by decide, r2, rfl, vgraph1_congruent⟩

/-- `holds` is wrong when the view is not a congruence (the property is constant on each class):
states `0 → 1 → 2 → 3`, classes `{0,2}`, `{1}`, `{3}`, bad = `3`. -/
def vgraph2 : Graph Nat := ⟨[0], fun n => if n < 3 then [n + 1] else []⟩

def vw2 (n : Nat) : Nat := if n == 3 then 2 else n % 2

theorem view_gap_cong_only :
    viewA vw2 (fun n => n == 3) vgraph2 8 = .holds ∧
    Reach vgraph2 3 ∧ ConstOn vgraph2 vw2 (fun n => n == 3) ∧ ¬ Congruent vgraph2 vw2 := by
  have r0 : Reach vgraph2 0 := Reach.init (by simp [vgraph2])
  have r1 : Reach vgraph2 1 := Reach.step (p := 0) r0 (by simp [vgraph2])
  have r2 : Reach vgraph2 2 := Reach.step (p := 1) r1 (by simp [vgraph2])
  have r3 : Reach vgraph2 3 := Reach.step (p := 2) r2 (by simp [vgraph2])
  refine ⟨by decide, r3, ?_, ?_⟩
  · intro s t _ _ h
    unfold vw2 at h
    by_cases hs : s = 3
    · by_cases ht : t = 3
      · subst hs; subst ht; rfl
      · exfalso
        subst hs
        simp [ht] at h <;> omega
    · by_cases ht : t = 3
      · exfalso
        subst ht
        simp [hs] at h <;> omega
      · have a : (s == 3) = false := by simp [hs]
        have b : (t == 3) = false := by simp [ht]
        show (s == 3) = (t == 3); rw [a, b]
  · intro hc
    obtain ⟨t', ht', hcl⟩ := hc 0 2 r0 r2 (by decide) 1 (by simp [vgraph2])
    simp [vgraph2] at ht'
    subst ht'
    revert hcl
    decide

end View

end Talia.Search.StopVerdict

#print axioms Talia.Search.StopVerdict.verdictA_ce_reach
#print axioms Talia.Search.StopVerdict.verdictB_ce_reach
#print axioms Talia.Search.StopVerdict.verdictA_holds_sound
#print axioms Talia.Search.StopVerdict.verdictB_holds_sound
#print axioms Talia.Search.StopVerdict.verdictA_notFinal
#print axioms Talia.Search.StopVerdict.verdictA_mono
#print axioms Talia.Search.StopVerdict.verdictB_mono
#print axioms Talia.Search.StopVerdict.limitA_mono
#print axioms Talia.Search.StopVerdict.verdictA_final_iff
#print axioms Talia.Search.StopVerdict.stopped_ce_then_unbounded_ce
#print axioms Talia.Search.StopVerdict.verdictB_dominated
#print axioms Talia.Search.StopVerdict.verdictB_final
#print axioms Talia.Search.StopVerdict.viewA_ce_reach
#print axioms Talia.Search.StopVerdict.viewA_holds_sound
#print axioms Talia.Search.StopVerdict.view_gap_const_only
#print axioms Talia.Search.StopVerdict.view_gap_cong_only
