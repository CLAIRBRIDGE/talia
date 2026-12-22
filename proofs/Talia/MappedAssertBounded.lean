import Talia.EncoderSimplifications
import Talia.Assert

namespace Talia

section Bounded

variable {P S Aux : Type}

def realStepAt (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop) (d : Nat)
    (v : SymbolicValuation S Aux) : Prop :=
  ∃ act ∈ (p v.auxiliary).actions, ¬ failure act ∧ act.id ≠ 0 ∧ v.selector d = act.id ∧
    act.guard (v.state d) ∧ v.state (d + 1) = act.next (v.state d)

def generated (p : SymbolicProgram P S) (failure : SymbolicAction S → Prop) : Sys S :=
  ⟨p.system.init, fun s t => ∃ act ∈ p.actions, ¬ failure act ∧ act.id ≠ 0 ∧ act.guard s ∧ t = act.next s⟩

def FailuresStay (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop) : Prop :=
  ∀ aux, ∀ act ∈ (p aux).actions, failure act → ∀ s, act.next s = s

def stepQuery (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop) (Q : S → S → Prop)
    (d : Nat) (v : SymbolicValuation S Aux) : Prop :=
  realStepAt p failure d v ∧ ¬ Q (v.state d) (v.state (d + 1))

theorem reach_iff_stutter_reachAt {M : Sys S} {x : S} : M.Reach x ↔ ∃ n, M.withStutter.ReachAt n x := by
  constructor
  · intro h
    refine Sys.Reach.induct (M := M) (motive := fun y => ∃ n, M.withStutter.ReachAt n y)
      (fun y hy => ⟨0, hy⟩) ?_ x h
    rintro y z _ ⟨n, hn⟩ st
    exact ⟨n + 1, y, hn, Or.inr st⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero => exact Sys.Reach.init hn
    | succ n ih =>
      obtain ⟨y, hy, st⟩ := hn
      rcases st with rfl | st
      · exact ih hy
      · exact (ih hy).step st

theorem generated_reachAt_iff (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop)
    (stay : FailuresStay p failure) (aux : Aux) (n : Nat) (x : S) :
    (p aux).system.toSys.withStutter.ReachAt n x ↔ (generated (p aux) failure).withStutter.ReachAt n x := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · rintro ⟨y, hy, st⟩
      refine ⟨y, (ih y).mp hy, ?_⟩
      rcases st with same | ⟨act, ha, nz, g, rfl⟩
      · exact Or.inl same
      · by_cases f : failure act
        · exact Or.inl (stay aux act ha f y)
        · exact Or.inr ⟨act, ha, f, nz, g, rfl⟩
    · rintro ⟨y, hy, st⟩
      refine ⟨y, (ih y).mpr hy, ?_⟩
      rcases st with same | ⟨act, ha, _, nz, g, rfl⟩
      · exact Or.inl same
      · exact Or.inr ⟨act, ha, nz, g, rfl⟩

theorem step_query_iff (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop)
    (stay : FailuresStay p failure) (Q : S → S → Prop) (aux : Aux) (d : Nat) :
    (∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧ SymbolicContext p (d + 1) [] [] v ∧
      stepQuery p failure Q d v) ↔
      ∃ x y, (generated (p aux) failure).withStutter.ReachAt d x ∧ (generated (p aux) failure).step x y ∧
        ¬ Q x y := by
  constructor
  · rintro ⟨v, rfl, h, ⟨act, ha, f, nz, hsel, g, next⟩, bad⟩
    have before : (p v.auxiliary).pathAssertions d v.state v.selector :=
      ⟨h.1.1, fun i hi => h.1.2 i (by omega)⟩
    refine ⟨v.state d, v.state (d + 1), (generated_reachAt_iff p failure stay _ d _).mp
      (((p v.auxiliary).pathAssertions_iff_reachAt d _).mp ⟨v.state, v.selector, before, rfl⟩),
      ⟨act, ha, f, nz, g, next⟩, bad⟩
  · rintro ⟨x, y, hx, ⟨act, ha, f, nz, g, rfl⟩, bad⟩
    obtain ⟨state, selector, path, last⟩ :=
      ((p aux).pathAssertions_iff_reachAt d x).mpr ((generated_reachAt_iff p failure stay aux d x).mpr hx)
    let v : SymbolicValuation S Aux :=
      ⟨fun i => if i = d + 1 then act.next x else state i,
        fun i => if i = d then act.id else selector i, aux⟩
    have early : ∀ i ≤ d, v.state i = state i := fun i hi => by
      simp only [v]
      rw [if_neg (by omega)]
    have atd : v.state d = x := (early d (Nat.le_refl _)).trans last
    have atn : v.state (d + 1) = act.next x := by simp [v]
    refine ⟨v, rfl, ⟨⟨?_, fun i hi => ?_⟩, by simp, by simp⟩, ⟨act, ha, f, nz, by simp [v], ?_, ?_⟩, ?_⟩
    · rw [early 0 (Nat.zero_le _)]
      exact path.1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · have s1 : v.selector i = selector i := by
          simp only [v]
          rw [if_neg (by omega)]
        rw [s1, early i (by omega), early (i + 1) (by omega)]
        exact path.2 i lt
      · right
        refine ⟨act, by simp [v], ha, nz, ?_, ?_⟩
        · rw [atd]
          exact g
        · rw [atn, atd]
    · rw [atd]
      exact g
    · rw [atn, atd]
    · rw [atd, atn]
      exact bad

theorem step_bounded_iff (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop)
    (stay : FailuresStay p failure) (Q : S → S → Prop) (aux : Aux) (bound : Nat) :
    (∀ d < bound, ¬ ∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧ SymbolicContext p (d + 1) [] [] v ∧
      stepQuery p failure Q d v) ↔
      ∀ x y, (∃ d < bound, (generated (p aux) failure).withStutter.ReachAt d x) →
        (generated (p aux) failure).step x y → Q x y := by
  constructor
  · rintro none x y ⟨d, hd, hx⟩ st
    exact Classical.byContradiction fun bad =>
      none d hd ((step_query_iff p failure stay Q aux d).mpr ⟨x, y, hx, st, bad⟩)
  · intro all d hd found
    obtain ⟨x, y, hx, st, bad⟩ := (step_query_iff p failure stay Q aux d).mp found
    exact bad (all x y ⟨d, hd, hx⟩ st)

theorem step_query_all_iff (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop)
    (stay : FailuresStay p failure) (Q : S → S → Prop) (aux : Aux) :
    (∀ d, ¬ ∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧ SymbolicContext p (d + 1) [] [] v ∧
      stepQuery p failure Q d v) ↔ EveryStepJob (generated (p aux) failure) Q := by
  rw [everyStepJob_iff]
  constructor
  · intro none x y hx st
    obtain ⟨d, hd⟩ := reach_iff_stutter_reachAt.mp hx
    exact Classical.byContradiction fun bad =>
      none d ((step_query_iff p failure stay Q aux d).mpr ⟨x, y, hd, st, bad⟩)
  · intro job d found
    obtain ⟨x, y, hx, st, bad⟩ := (step_query_iff p failure stay Q aux d).mp found
    exact bad (job x y (reach_iff_stutter_reachAt.mpr ⟨d, hx⟩) st)

theorem unsat_longer (p : Aux → SymbolicProgram P S) {n m : Nat} (hm : n ≤ m)
    {e : SymbolicValuation S Aux → Prop}
    (unsat : ¬ ∃ v : SymbolicValuation S Aux, SymbolicContext p n [] [] v ∧ e v) :
    ¬ ∃ v : SymbolicValuation S Aux, SymbolicContext p m [] [] v ∧ e v :=
  fun ⟨v, h, he⟩ => unsat ⟨v, ⟨⟨h.1.1, fun i hi => h.1.2 i (by omega)⟩, by simp, by simp⟩, he⟩

theorem context_shorter (p : Aux → SymbolicProgram P S) {m n : Nat} (hm : m ≤ n)
    {constraints retained : List (SymbolicValuation S Aux → Prop)} {v : SymbolicValuation S Aux}
    (h : SymbolicContext p n constraints retained v) : SymbolicContext p m constraints retained v :=
  ⟨⟨h.1.1, fun i hi => h.1.2 i (by omega)⟩, h.2.1, h.2.2⟩

def CheckedInOrder (p : Aux → SymbolicProgram P S) (n : Nat) (retained : List (SymbolicValuation S Aux → Prop)) :
    Prop :=
  ∀ pre e post, retained = pre ++ e :: post →
    ∃ m ≤ n, ¬ ∃ v : SymbolicValuation S Aux, SymbolicContext p m [] pre v ∧ e v

theorem checked_in_order_iff (p : Aux → SymbolicProgram P S) (n : Nat)
    (retained : List (SymbolicValuation S Aux → Prop)) (checked : CheckedInOrder p n retained)
    (v : SymbolicValuation S Aux) :
    SymbolicContext p n [] retained v ↔ SymbolicContext p n [] [] v := by
  have step : ∀ k, SymbolicContext p n [] (retained.take k) v ↔ SymbolicContext p n [] [] v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.take_succ]
      cases hk : retained[k]? with
      | none => simpa using ih
      | some e =>
        have split : retained = retained.take k ++ e :: retained.drop (k + 1) := by
          have := List.take_append_drop k retained
          obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp hk
          rw [List.drop_eq_getElem_cons h, he] at this
          exact this.symm
        obtain ⟨m, hm, unsat⟩ := checked _ e _ split
        have unsat' : ¬ ∃ w : SymbolicValuation S Aux, SymbolicContext p n [] (retained.take k) w ∧
            ∃ e' ∈ [e], e' w :=
          fun ⟨w, hw, e', he', bad⟩ => unsat ⟨w, context_shorter p hm hw, by
            rw [List.mem_singleton.mp he'] at bad
            exact bad⟩
        rw [← ih]
        exact (FiniteKeys.checked_error_context p n [] _ [e] unsat' v).symm
  simpa using step retained.length

theorem step_query_retained_iff (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop)
    (Q : S → S → Prop) (aux : Aux) (d : Nat) (retained : List (SymbolicValuation S Aux → Prop))
    (checked : CheckedInOrder p (d + 1) retained) :
    (∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧ SymbolicContext p (d + 1) [] retained v ∧
      stepQuery p failure Q d v) ↔
    (∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧ SymbolicContext p (d + 1) [] [] v ∧
      stepQuery p failure Q d v) := by
  have same := checked_in_order_iff p (d + 1) retained checked
  exact ⟨fun ⟨v, hv, h, q⟩ => ⟨v, hv, (same v).mp h, q⟩, fun ⟨v, hv, h, q⟩ => ⟨v, hv, (same v).mpr h, q⟩⟩

end Bounded

section Terms

open EncoderSimplifications

variable {P S Aux K T : Type} [DecidableEq K]

def mappedTerms (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop) (obs : S → T)
    (calls : T → K → Prop) (a : Action K T) (d : Nat) (ks : List (SymbolicValuation S Aux → K)) :
    List (SymbolicValuation S Aux → Prop) :=
  writtenSites (realStepAt p failure d) ks (fun _ _ => True)
    (fun _ => [fun v k => calls (obs (v.state d)) k ∧ a.fits k (obs (v.state d)) (obs (v.state (d + 1))) ∧
      ¬ a.cond k (obs (v.state d))])

theorem mapped_terms_iff (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop) (obs : S → T)
    (calls : T → K → Prop) (a : Action K T) (d : Nat) (ks : List (SymbolicValuation S Aux → K))
    (v : SymbolicValuation S Aux)
    (holds : ∀ k, calls (obs (v.state d)) k → a.fits k (obs (v.state d)) (obs (v.state (d + 1))) →
      k ∈ ks.map (· v)) :
    (∃ e ∈ mappedTerms p failure obs calls a d ks, e v) ↔ stepQuery p failure (assertStep obs calls a) d v := by
  have guard : ItemsGuard (fun k => decide (k ∈ ks.map (· v))) (ks.map (· v)) (fun _ => True) :=
    ⟨fun k h => by simpa using h, fun k hk => ⟨fun _ => by simpa using hk, fun _ => trivial⟩⟩
  rw [mappedTerms, written_sites_error_iff (domain := fun w k => decide (k ∈ ks.map (· w)))
    (error := fun w k => calls (obs (w.state d)) k ∧ a.fits k (obs (w.state d)) (obs (w.state (d + 1))) ∧
      ¬ a.cond k (obs (w.state d)))
    guard (fun t _ _ => ⟨fun ⟨c, hc, h⟩ => by simp only [List.mem_singleton] at hc; subst hc; exact h,
      fun h => ⟨_, List.mem_singleton_self _, h⟩⟩)]
  unfold stepQuery assertStep
  constructor
  · rintro ⟨step, k, _, hc, fits, bad⟩
    exact ⟨step, fun all => bad (all k hc fits)⟩
  · rintro ⟨step, bad⟩
    refine ⟨step, ?_⟩
    apply Classical.byContradiction
    intro none
    apply bad
    intro k hc fits
    exact Classical.byContradiction fun c =>
      none ⟨k, by simpa using holds k hc fits, hc, fits, c⟩

theorem mapped_query_iff (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop)
    (stay : FailuresStay p failure) (obs : S → T) (calls : T → K → Prop) (a : Action K T) (aux : Aux)
    (d : Nat) (ks : List (SymbolicValuation S Aux → K))
    (holds : ∀ v : SymbolicValuation S Aux, ∀ k, calls (obs (v.state d)) k →
      a.fits k (obs (v.state d)) (obs (v.state (d + 1))) → k ∈ ks.map (· v)) :
    (∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧ SymbolicContext p (d + 1) [] [] v ∧
      ∃ e ∈ mappedTerms p failure obs calls a d ks, e v) ↔
      ∃ x y, (generated (p aux) failure).withStutter.ReachAt d x ∧ (generated (p aux) failure).step x y ∧
        ¬ assertStep obs calls a x y := by
  rw [← step_query_iff p failure stay (assertStep obs calls a) aux d]
  exact ⟨fun ⟨v, hv, h, s⟩ => ⟨v, hv, h, (mapped_terms_iff p failure obs calls a d ks v (holds v)).mp s⟩,
    fun ⟨v, hv, h, s⟩ => ⟨v, hv, h, (mapped_terms_iff p failure obs calls a d ks v (holds v)).mpr s⟩⟩

theorem mapped_bounded_all_iff (p : Aux → SymbolicProgram P S) (failure : SymbolicAction S → Prop)
    (stay : FailuresStay p failure) (obs : S → T) (calls : T → K → Prop) (a : Action K T) (aux : Aux)
    (ks : Nat → List (SymbolicValuation S Aux → K))
    (holds : ∀ d, ∀ v : SymbolicValuation S Aux, ∀ k, calls (obs (v.state d)) k →
      a.fits k (obs (v.state d)) (obs (v.state (d + 1))) → k ∈ (ks d).map (· v)) :
    (∀ d, ¬ ∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧ SymbolicContext p (d + 1) [] [] v ∧
      ∃ e ∈ mappedTerms p failure obs calls a d (ks d), e v) ↔
      assertMapped (generated (p aux) failure) obs calls a := by
  rw [assertMapped_iff, ← step_query_all_iff p failure stay (assertStep obs calls a) aux]
  refine forall_congr' fun d => not_congr ?_
  rw [mapped_query_iff p failure stay obs calls a aux d (ks d) (holds d), step_query_iff p failure stay]

end Terms

end Talia
