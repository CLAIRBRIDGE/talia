import Talia.ContextPlaces
import Talia.FixedMap

namespace Talia

open MapValue

section Pointwise

variable {K V : Type}

theorem MapValue.checked_read_direct {m : MapValue K V} {k : K} (h : m.dom k = true) (d : V) :
    (m.get? k).getD d = m.value k := by
  simp [MapValue.get?, h]

theorem MapValue.insert_eq_replace [DecidableEq K] {m : MapValue K V} {k : K}
    (h : m.dom k = true) (v : V) : insert m k v = replace m k v := by
  have hd : upd m.dom k true = m.dom := by
    funext j
    by_cases e : j = k
    · subst e; simp [upd, h]
    · simp [upd, e]
  cases m
  simp only [MapValue.insert, MapValue.replace] at hd h ⊢
  simp [hd, h]

theorem MapValue.nested_insert_eq_replace {J : Type} [DecidableEq K] [DecidableEq J]
    {m : MapValue K (MapValue J V)} {a : K} {b : J} (ha : m.dom a = true)
    (hb : (m.value a).dom b = true) (e : V) :
    insert m a (insert (m.value a) b e) = replace m a (replace (m.value a) b e) := by
  rw [MapValue.insert_eq_replace hb, MapValue.insert_eq_replace ha]

end Pointwise

section Facts

variable {S K V : Type}

theorem key_fact_dom {read : S → MapValue K V} {s : S} {keys : List K}
    (h : StateKeyFact read s keys) {k : K} (hk : k ∈ keys) : (read s).dom k = true :=
  (h k).mpr hk

theorem row_fact_dom {J W : Type} {read : S → MapValue K (MapValue J W)} {s : S}
    {outer : List K} {rows : K → List J} (hr : StateRowFacts read s outer rows)
    {i : K} (hi : i ∈ outer) {j : J} (hj : j ∈ rows i) : ((read s).value i).dom j = true :=
  (hr i hi j).mpr hj

theorem key_fact_no_access_error {read : S → MapValue K V} {s : S} {keys : List K}
    (h : StateKeyFact read s keys) {k : K} (hk : k ∈ keys) (active : Prop) :
    ¬ (read s).fixedAccessError active k := by
  intro bad
  have present := key_fact_dom h hk
  rw [bad.2] at present
  cases present

theorem row_fact_no_access_error {J W : Type} {read : S → MapValue K (MapValue J W)} {s : S}
    {outer : List K} {rows : K → List J} (hr : StateRowFacts read s outer rows)
    {i : K} (hi : i ∈ outer) {j : J} (hj : j ∈ rows i) (active : Prop) :
    ¬ ((read s).value i).fixedAccessError active j := by
  intro bad
  have present := row_fact_dom hr hi hj
  rw [bad.2] at present
  cases present

end Facts

section Rewrite

variable {S : Type}

theorem checked_read_hole {K V X Z : Type} {M : Sys S} {read : S → MapValue K V}
    {keys : List K} {key : S → X → K} {dflt : S → X → V} {scope : S → X → Prop}
    {around : (X → V) → S → Z} (reads : ReadsOn around scope)
    (fact : StateJob M (fun s => StateKeyFact read s keys))
    (member : ∀ s, M.Reach s → ∀ x, scope s x → key s x ∈ keys) :
    ∀ s, M.Reach s →
      around (fun x => ((read s).get? (key s x)).getD (dflt s x)) s =
        around (fun x => (read s).value (key s x)) s :=
  fun s hs => reads s _ _ fun x hx =>
    MapValue.checked_read_direct (key_fact_dom (fact s hs) (member s hs x hx)) _

theorem checked_write_hole {K V X Z : Type} [DecidableEq K] {M : Sys S}
    {read : S → MapValue K V} {keys : List K} {key : S → X → K} {value : S → X → V}
    {scope : S → X → Prop} {around : (X → MapValue K V) → S → Z} (reads : ReadsOn around scope)
    (fact : StateJob M (fun s => StateKeyFact read s keys))
    (member : ∀ s, M.Reach s → ∀ x, scope s x → key s x ∈ keys) :
    ∀ s, M.Reach s →
      around (fun x => insert (read s) (key s x) (value s x)) s =
        around (fun x => replace (read s) (key s x) (value s x)) s :=
  fun s hs => reads s _ _ fun x hx =>
    MapValue.insert_eq_replace (key_fact_dom (fact s hs) (member s hs x hx)) _

theorem checked_row_read_hole {K J V X Z : Type} {M : Sys S}
    {read : S → MapValue K (MapValue J V)} {outer : List K} {rows : K → List J}
    {i : S → X → K} {j : S → X → J} {dflt : S → X → V} {scope : S → X → Prop}
    {around : (X → V) → S → Z} (reads : ReadsOn around scope)
    (fact : StateJob M (fun s => StateRowFacts read s outer rows))
    (member : ∀ s, M.Reach s → ∀ x, scope s x → i s x ∈ outer ∧ j s x ∈ rows (i s x)) :
    ∀ s, M.Reach s →
      around (fun x => (((read s).value (i s x)).get? (j s x)).getD (dflt s x)) s =
        around (fun x => ((read s).value (i s x)).value (j s x)) s :=
  fun s hs => reads s _ _ fun x hx =>
    MapValue.checked_read_direct
      (row_fact_dom (fact s hs) (member s hs x hx).1 (member s hs x hx).2) _

end Rewrite

section Flags

open Classical

variable {P S : Type}

noncomputable def SymbolicAction.withCheckFlag (failStep failState : S → Prop)
    (a : SymbolicAction S) : SymbolicAction (S × Bool) :=
  ⟨a.id, fun x => failStep x.1 ∨ a.guard x.1,
    fun x => if failStep x.1 then (x.1, true)
      else (a.next x.1, x.2 || decide (failState (a.next x.1)))⟩

noncomputable def SymbolicProgram.withCheckFlag (p : SymbolicProgram P S)
    (failStep : SymbolicAction S → S → Prop) (failState : S → Prop) :
    SymbolicProgram P (S × Bool) :=
  ⟨p.paths, p.guard, fun b => (p.written b, decide (failState (p.written b))),
    p.actions.map fun a => a.withCheckFlag (failStep a) failState⟩

def SymbolicProgram.ChecksPass (p : SymbolicProgram P S)
    (failStep : SymbolicAction S → S → Prop) (failState : S → Prop) : Prop :=
  ∀ x, (p.withCheckFlag failStep failState).system.toSys.Reach x →
    ¬ failState x.1 ∧ ∀ a ∈ p.actions, ¬ failStep a x.1

variable {failStep : SymbolicAction S → S → Prop} {failState : S → Prop}

private theorem flag_step_of_action (p : SymbolicProgram P S) {x : S × Bool}
    {a : SymbolicAction S} (ha : a ∈ p.actions) (nz : a.id ≠ 0) (g : a.guard x.1)
    (pass : ¬ failStep a x.1) :
    (p.withCheckFlag failStep failState).system.toSys.step x
      (a.next x.1, x.2 || decide (failState (a.next x.1))) := by
  refine ⟨(a.withCheckFlag (failStep a) failState), List.mem_map_of_mem ha, nz, Or.inr g, ?_⟩
  simp only [SymbolicAction.withCheckFlag, if_neg pass]

private theorem flag_step_cases (p : SymbolicProgram P S) {x y : S × Bool}
    (st : (p.withCheckFlag failStep failState).system.toSys.step x y)
    (pass : ∀ a ∈ p.actions, ¬ failStep a x.1) :
    ∃ a ∈ p.actions, a.id ≠ 0 ∧ a.guard x.1 ∧
      y = (a.next x.1, x.2 || decide (failState (a.next x.1))) := by
  obtain ⟨c, hc, nz, g, rfl⟩ := st
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  have nofail := pass a ha
  refine ⟨a, ha, nz, g.resolve_left nofail, ?_⟩
  simp only [SymbolicAction.withCheckFlag, if_neg nofail]

theorem SymbolicProgram.withCheckFlag_reach_iff (p : SymbolicProgram P S)
    (pass : p.ChecksPass failStep failState) (x : S × Bool) :
    (p.withCheckFlag failStep failState).system.toSys.Reach x ↔
      x.2 = false ∧ p.system.toSys.Reach x.1 := by
  constructor
  · intro hx
    refine Sys.Reach.induct (M := (p.withCheckFlag failStep failState).system.toSys)
      (motive := fun x => x.2 = false ∧ p.system.toSys.Reach x.1) ?_ ?_ x hx
    · rintro y ⟨b, hb, g, rfl⟩
      have ok := (pass _ (Sys.Reach.init ⟨b, hb, g, rfl⟩)).1
      exact ⟨decide_eq_false_iff_not.mpr ok, Sys.Reach.init ⟨b, hb, g, rfl⟩⟩
    · intro y z ry ⟨flag, reach⟩ st
      obtain ⟨a, ha, nz, g, rfl⟩ := flag_step_cases p st (pass y ry).2
      have ok := (pass _ (ry.step st)).1
      refine ⟨?_, reach.step ⟨a, ha, nz, g, rfl⟩⟩
      simp only [flag, Bool.false_or]
      exact decide_eq_false_iff_not.mpr ok
  · rintro ⟨flag, hx⟩
    obtain ⟨s, f⟩ := x
    simp only at flag hx
    subst flag
    refine Sys.Reach.induct (M := p.system.toSys)
      (motive := fun s => (p.withCheckFlag failStep failState).system.toSys.Reach (s, false))
      ?_ ?_ s hx
    · rintro y ⟨b, hb, g, rfl⟩
      have init : (p.withCheckFlag failStep failState).system.toSys.init
          (p.written b, decide (failState (p.written b))) := ⟨b, hb, g, rfl⟩
      have ok := (pass _ (Sys.Reach.init init)).1
      have zero : decide (failState (p.written b)) = false := decide_eq_false_iff_not.mpr ok
      rw [zero] at init
      exact Sys.Reach.init init
    · rintro y z _ ry ⟨a, ha, nz, g, rfl⟩
      have st := flag_step_of_action (failState := failState) p (x := (y, false)) ha nz g
        ((pass _ ry).2 a ha)
      have ok := (pass _ (ry.step st)).1
      have zero : (false || decide (failState (a.next y))) = false := by
        simp only [Bool.false_or]
        exact decide_eq_false_iff_not.mpr ok
      have target := ry.step st
      simp only at target
      rw [zero] at target
      exact target

theorem SymbolicProgram.withCheckFlag_step_iff (p : SymbolicProgram P S)
    (pass : p.ChecksPass failStep failState) {x y : S × Bool}
    (hx : (p.withCheckFlag failStep failState).system.toSys.Reach x) :
    (p.withCheckFlag failStep failState).system.toSys.step x y ↔
      y.2 = false ∧ p.system.toSys.step x.1 y.1 := by
  have flag := ((p.withCheckFlag_reach_iff pass x).mp hx).1
  constructor
  · intro st
    have hy := (p.withCheckFlag_reach_iff pass y).mp (hx.step st)
    obtain ⟨a, ha, nz, g, rfl⟩ := flag_step_cases p st (pass x hx).2
    exact ⟨hy.1, a, ha, nz, g, rfl⟩
  · rintro ⟨yflag, a, ha, nz, g, ynext⟩
    have st := flag_step_of_action (failState := failState) p (x := x) ha nz g ((pass x hx).2 a ha)
    have ok := (pass _ (hx.step st)).1
    have same : (a.next x.1, x.2 || decide (failState (a.next x.1))) = y := by
      obtain ⟨y1, y2⟩ := y
      simp only at yflag ynext
      subst yflag ynext
      simp only [flag, Bool.false_or]
      exact congrArg _ (decide_eq_false_iff_not.mpr ok)
    exact same ▸ st

theorem SymbolicProgram.withCheckFlag_flag_job (p : SymbolicProgram P S)
    (pass : p.ChecksPass failStep failState) :
    StateJob (p.withCheckFlag failStep failState).system.toSys (fun x => x.2 = false) ∧
      ¬ ReachJob (p.withCheckFlag failStep failState).system.toSys (fun x => x.2 = true) := by
  refine ⟨fun x hx => ((p.withCheckFlag_reach_iff pass x).mp hx).1, ?_⟩
  rintro ⟨x, hx, set⟩
  rw [((p.withCheckFlag_reach_iff pass x).mp hx).1] at set
  cases set

theorem SymbolicProgram.withCheckFlag_flag_job_iff (p : SymbolicProgram P S)
    (ids : ∀ a ∈ p.actions, a.id ≠ 0) :
    p.ChecksPass failStep failState ↔
      StateJob (p.withCheckFlag failStep failState).system.toSys (fun x => x.2 = false) := by
  refine ⟨fun pass => (p.withCheckFlag_flag_job pass).1, fun clear => ?_⟩
  have marked : ∀ x, (p.withCheckFlag failStep failState).system.toSys.Reach x →
      failState x.1 → x.2 = true := by
    intro x hx
    refine Sys.Reach.induct (M := (p.withCheckFlag failStep failState).system.toSys)
      (motive := fun x => failState x.1 → x.2 = true) ?_ ?_ x hx
    · rintro y ⟨b, _, _, rfl⟩ bad
      exact decide_eq_true bad
    · rintro y z _ _ ⟨c, hc, _, _, rfl⟩ bad
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
      by_cases e : failStep a y.1
      · simp only [SymbolicAction.withCheckFlag, if_pos e]
      · simp only [SymbolicAction.withCheckFlag, if_neg e] at bad ⊢
        simp [bad]
  intro x hx
  refine ⟨fun bad => ?_, fun a ha bad => ?_⟩
  · have h : x.2 = false := clear x hx
    rw [marked x hx bad] at h
    cases h
  · have st : (p.withCheckFlag failStep failState).system.toSys.step x (x.1, true) := by
      refine ⟨a.withCheckFlag (failStep a) failState, List.mem_map_of_mem ha, ids a ha, Or.inl bad, ?_⟩
      simp only [SymbolicAction.withCheckFlag, if_pos bad]
    have h : (x.1, true).2 = false := clear _ (hx.step st)
    cases h

theorem SymbolicProgram.withCheckFlag_jobs (p : SymbolicProgram P S)
    (pass : p.ChecksPass failStep failState) :
    let w := (p.withCheckFlag failStep failState).system.toSys
    let m := p.system.toSys
    (∀ q : S → Prop, StateJob w (fun x => q x.1) ↔ StateJob m q) ∧
    (∀ q : S → Prop, ReachJob w (fun x => q x.1) ↔ ReachJob m q) ∧
    (∀ q : S → S → Prop, StepJob w (fun x y => q x.1 y.1) ↔ StepJob m q) ∧
    (∀ fair goal : (Nat → S) → Prop,
      TemporalJob w (fun σ => fair (fun i => (σ i).1)) (fun σ => goal (fun i => (σ i).1)) ↔
        TemporalJob m fair goal) ∧
    (∀ n s, w.ReachAt n (s, false) ↔ m.ReachAt n s) := by
  intro w m
  have reach := p.withCheckFlag_reach_iff pass
  have lift : ∀ s, m.Reach s → w.Reach (s, false) := fun s hs => (reach (s, false)).mpr ⟨rfl, hs⟩
  have stepLift : ∀ s t, m.Reach s → m.step s t → w.step (s, false) (t, false) :=
    fun s t hs st => (p.withCheckFlag_step_iff pass (lift s hs)).mpr ⟨rfl, st⟩
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun fair goal => ?_, ?_⟩
  · exact ⟨fun h s hs => h _ (lift s hs), fun h x hx => h _ ((reach x).mp hx).2⟩
  · exact ⟨fun ⟨x, hx, g⟩ => ⟨x.1, ((reach x).mp hx).2, g⟩,
      fun ⟨s, hs, g⟩ => ⟨(s, false), lift s hs, g⟩⟩
  · constructor
    · intro h s t hs st d
      exact h (s, false) (t, false) (lift s hs) (stepLift s t hs st) (fun e => d (congrArg Prod.fst e))
    · intro h x y hx st d
      have fx := ((reach x).mp hx).1
      have ⟨fy, st'⟩ := (p.withCheckFlag_step_iff pass hx).mp st
      refine h x.1 y.1 ((reach x).mp hx).2 st' ?_
      intro e
      exact d (Prod.ext e (fx.trans fy.symm))
  · constructor
    · intro h σ run hf
      let τ : Nat → S × Bool := fun i => (σ i, false)
      have runτ : w.Run τ := by
        refine ⟨?_, fun i => ?_⟩
        · obtain ⟨b, hb, g, e⟩ := run.1
          have init : w.init (p.written b, decide (failState (p.written b))) := ⟨b, hb, g, rfl⟩
          have ok := (pass _ (Sys.Reach.init init)).1
          have zero : decide (failState (p.written b)) = false := decide_eq_false_iff_not.mpr ok
          rw [zero, ← e] at init
          exact init
        · rcases run.2 i with same | st
          · exact Or.inl (by simp only [τ, same])
          · exact Or.inr (stepLift _ _ (run.reach i) st)
      exact h τ runτ hf
    · intro h σ run hf
      have runm : m.Run (fun i => (σ i).1) := by
        refine ⟨?_, fun i => ?_⟩
        · exact ((reach _).mp (Sys.Reach.init run.1)).2 |> fun _ => by
            obtain ⟨b, hb, g, e⟩ := run.1
            exact ⟨b, hb, g, congrArg Prod.fst e⟩
        · rcases run.2 i with same | st
          · exact Or.inl (congrArg Prod.fst same)
          · exact Or.inr ((p.withCheckFlag_step_iff pass (run.reach i)).mp st).2
      exact h _ runm hf
  · intro n
    induction n with
    | zero =>
      intro s
      constructor
      · rintro ⟨b, hb, g, e⟩
        exact ⟨b, hb, g, congrArg Prod.fst e⟩
      · rintro ⟨b, hb, g, rfl⟩
        have init : w.init (p.written b, decide (failState (p.written b))) := ⟨b, hb, g, rfl⟩
        have ok := (pass _ (Sys.Reach.init init)).1
        have zero : decide (failState (p.written b)) = false := decide_eq_false_iff_not.mpr ok
        rw [zero] at init
        exact init
    | succ n ih =>
      intro s
      constructor
      · rintro ⟨x, hx, st⟩
        have rx := Sys.reach_of_reachAt hx
        have fx := ((reach x).mp rx).1
        obtain ⟨x1, x2⟩ := x
        simp only at fx
        subst fx
        have ⟨_, st'⟩ := (p.withCheckFlag_step_iff pass rx).mp st
        exact ⟨x1, (ih x1).mp hx, st'⟩
      · rintro ⟨x, hx, st⟩
        exact ⟨(x, false), (ih x).mpr hx, stepLift x s (Sys.reach_of_reachAt hx) st⟩

theorem SymbolicProgram.withCheckFlag_fairness (p : SymbolicProgram P S)
    (pass : p.ChecksPass failStep failState) (enabled : S → Prop) (taken : S → S → Prop)
    (goal : (Nat → S) → Prop) :
    let w := (p.withCheckFlag failStep failState).system.toSys
    (TemporalJob w (WF (fun x => enabled x.1) (fun x y => taken x.1 y.1))
        (fun σ => goal (fun i => (σ i).1)) ↔ TemporalJob p.system.toSys (WF enabled taken) goal) ∧
    (TemporalJob w (SF (fun x => enabled x.1) (fun x y => taken x.1 y.1))
        (fun σ => goal (fun i => (σ i).1)) ↔ TemporalJob p.system.toSys (SF enabled taken) goal) :=
  ⟨(p.withCheckFlag_jobs pass).2.2.2.1 (WF enabled taken) goal,
    (p.withCheckFlag_jobs pass).2.2.2.1 (SF enabled taken) goal⟩

theorem SymbolicProgram.checksPass_of_sites (p : SymbolicProgram P S)
    (stepSites : SymbolicAction S → List (S → Prop)) (stateSites : List (S → Prop))
    (absent : ∀ x, (p.withCheckFlag (fun a s => ∃ e ∈ stepSites a, e s)
        (fun s => ∃ e ∈ stateSites, e s)).system.toSys.Reach x →
      (∀ e ∈ stateSites, ¬ e x.1) ∧ ∀ a ∈ p.actions, ∀ e ∈ stepSites a, ¬ e x.1) :
    p.ChecksPass (fun a s => ∃ e ∈ stepSites a, e s) (fun s => ∃ e ∈ stateSites, e s) := by
  intro x hx
  obtain ⟨st, sp⟩ := absent x hx
  exact ⟨fun ⟨e, he, bad⟩ => st e he bad, fun a ha ⟨e, he, bad⟩ => sp a ha e he bad⟩

end Flags

section Repair

variable {P S : Type} {failStep : SymbolicAction S → S → Prop} {failState : S → Prop}

theorem apalache_direct_forms (today : SymbolicProgram P S)
    (pass : today.ChecksPass failStep failState) {f : SymbolicAction S → SymbolicAction S}
    (same : today.RewriteOnReach f) :
    let w := (today.withCheckFlag failStep failState).system.toSys
    let d := (today.rewriteActions f).system.toSys
    (∀ x, w.Reach x ↔ x.2 = false ∧ d.Reach x.1) ∧
    StateJob w (fun x => x.2 = false) ∧
    (∀ q : S → Prop, StateJob w (fun x => q x.1) ↔ StateJob d q) ∧
    (∀ q : S → Prop, ReachJob w (fun x => q x.1) ↔ ReachJob d q) ∧
    (∀ q : S → S → Prop, StepJob w (fun x y => q x.1 y.1) ↔ StepJob d q) ∧
    (∀ fair goal : (Nat → S) → Prop,
      TemporalJob w (fun σ => fair (fun i => (σ i).1)) (fun σ => goal (fun i => (σ i).1)) ↔
        TemporalJob d fair goal) ∧
    (∀ n s, w.ReachAt n (s, false) ↔ d.ReachAt n s) := by
  intro w d
  have flag := today.withCheckFlag_jobs pass
  have direct := today.rewriteActions_jobs same
  refine ⟨fun x => ?_, (today.withCheckFlag_flag_job pass).1, fun q => (flag.1 q).trans (direct.1 q),
    fun q => (flag.2.1 q).trans (direct.2.1 q), fun q => (flag.2.2.1 q).trans (direct.2.2.1 q),
    fun fair goal => (flag.2.2.2.1 fair goal).trans (direct.2.2.2.1 fair goal),
    fun n s => (flag.2.2.2.2 n s).trans (direct.2.2.2.2 n s)⟩
  rw [today.withCheckFlag_reach_iff pass x, today.rewriteActions_reach_iff same x.1]

theorem apalache_fixed_key_reads {K V X : Type} (today : SymbolicProgram P S)
    (read : S → MapValue K V) (keys : List K) (key : SymbolicAction S → S → X → K)
    (dflt : SymbolicAction S → S → X → V) (scope : SymbolicAction S → S → X → Prop)
    (around : SymbolicAction S → (X → V) → S → S)
    (written : ∀ a ∈ today.actions,
      a.next = fun s => around a (fun x => ((read s).get? (key a s x)).getD (dflt a s x)) s)
    (reads : ∀ a ∈ today.actions, ReadsOn (around a) (scope a)) :
    let failStep := fun a s => ∃ x, scope a s x ∧ (read s).dom (key a s x) = false
    let w := (today.withCheckFlag failStep (fun _ => False)).system.toSys
    let f := fun a : SymbolicAction S => (⟨a.id, a.guard,
      fun s => around a (fun x => (read s).value (key a s x)) s⟩ : SymbolicAction S)
    let d := (today.rewriteActions f).system.toSys
    StateJob w (fun x => StateKeyFact read x.1 keys) →
    (∀ x, w.Reach x → ∀ a ∈ today.actions, ∀ y, scope a x.1 y → key a x.1 y ∈ keys) →
    (∀ x, w.Reach x ↔ x.2 = false ∧ d.Reach x.1) ∧
    StateJob w (fun x => x.2 = false) ∧
    (∀ q : S → Prop, StateJob w (fun x => q x.1) ↔ StateJob d q) ∧
    (∀ q : S → Prop, ReachJob w (fun x => q x.1) ↔ ReachJob d q) ∧
    (∀ q : S → S → Prop, StepJob w (fun x y => q x.1 y.1) ↔ StepJob d q) ∧
    (∀ fair goal : (Nat → S) → Prop,
      TemporalJob w (fun σ => fair (fun i => (σ i).1)) (fun σ => goal (fun i => (σ i).1)) ↔
        TemporalJob d fair goal) ∧
    (∀ n s, w.ReachAt n (s, false) ↔ d.ReachAt n s) := by
  intro failStep w f d fact member
  have pass : today.ChecksPass failStep (fun _ => False) := by
    intro x hx
    refine ⟨fun h => h, fun a ha ⟨y, hy, bad⟩ => ?_⟩
    have present := key_fact_dom (fact x hx) (member x hx a ha y hy)
    rw [bad] at present
    cases present
  have lift : ∀ s, today.system.toSys.Reach s → w.Reach (s, false) :=
    fun s hs => (today.withCheckFlag_reach_iff pass (s, false)).mpr ⟨rfl, hs⟩
  have same : today.RewriteOnReach f := by
    intro a ha
    refine ⟨rfl, fun s hs => ⟨Iff.rfl, ?_⟩⟩
    show around a _ s = a.next s
    rw [written a ha]
    exact ((reads a ha) s _ _ fun y hy => MapValue.checked_read_direct
      (key_fact_dom (fact _ (lift s hs)) (member _ (lift s hs) a ha y hy)) _).symm
  exact apalache_direct_forms today pass same

theorem apalache_premises_on_run {K V X : Type} (today : SymbolicProgram P S)
    (read : S → MapValue K V) (keys : List K) (key : SymbolicAction S → S → X → K)
    (dflt : SymbolicAction S → S → X → V) (scope : SymbolicAction S → S → X → Prop)
    (around : SymbolicAction S → (X → V) → S → S)
    (written : ∀ a ∈ today.actions,
      a.next = fun s => around a (fun x => ((read s).get? (key a s x)).getD (dflt a s x)) s)
    (reads : ∀ a ∈ today.actions, ReadsOn (around a) (scope a)) :
    let failStep := fun a s => ∃ x, scope a s x ∧ (read s).dom (key a s x) = false
    let w := (today.withCheckFlag failStep (fun _ => False)).system.toSys
    let f := fun a : SymbolicAction S => (⟨a.id, a.guard,
      fun s => around a (fun x => (read s).value (key a s x)) s⟩ : SymbolicAction S)
    let d := (today.rewriteActions f).system.toSys
    StateJob d (fun s => StateKeyFact read s keys) →
    (∀ s, d.Reach s → ∀ a ∈ today.actions, ∀ y, scope a s y → key a s y ∈ keys) →
    StateJob w (fun x => StateKeyFact read x.1 keys) ∧
    (∀ x, w.Reach x → ∀ a ∈ today.actions, ∀ y, scope a x.1 y → key a x.1 y ∈ keys) := by
  intro failStep w f d fact member
  have present : ∀ s, d.Reach s → ∀ a ∈ today.actions, ∀ y, scope a s y →
      (read s).dom (key a s y) = true :=
    fun s hs a ha y hy => key_fact_dom (fact s hs) (member s hs a ha y hy)
  have onRun : ∀ x, w.Reach x → x.2 = false ∧ d.Reach x.1 := by
    intro x hx
    refine Sys.Reach.induct (M := w) (motive := fun x => x.2 = false ∧ d.Reach x.1) ?_ ?_ x hx
    · rintro y ⟨b, hb, g, rfl⟩
      exact ⟨decide_eq_false_iff_not.mpr not_false, Sys.Reach.init ⟨b, hb, g, rfl⟩⟩
    · rintro y z _ ⟨flag, dy⟩ ⟨c, hc, nz, g, rfl⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      have pass : ¬ failStep a y.1 := fun ⟨u, hu, bad⟩ => by
        rw [present _ dy a ha u hu] at bad
        cases bad
      have direct : a.next y.1 = (f a).next y.1 := by
        rw [written a ha]
        exact (reads a ha) y.1 _ _ fun u hu => MapValue.checked_read_direct (present _ dy a ha u hu) _
      simp only [SymbolicAction.withCheckFlag, if_neg pass]
      refine ⟨by simp [flag], ?_⟩
      rw [direct]
      exact dy.step ⟨f a, List.mem_map_of_mem ha, nz, g.resolve_left pass, rfl⟩
  exact ⟨fun x hx => fact _ (onRun x hx).2, fun x hx => member _ (onRun x hx).2⟩

theorem apalache_fixed_key_reads_on_run {K V X : Type} (today : SymbolicProgram P S)
    (read : S → MapValue K V) (keys : List K) (key : SymbolicAction S → S → X → K)
    (dflt : SymbolicAction S → S → X → V) (scope : SymbolicAction S → S → X → Prop)
    (around : SymbolicAction S → (X → V) → S → S)
    (written : ∀ a ∈ today.actions,
      a.next = fun s => around a (fun x => ((read s).get? (key a s x)).getD (dflt a s x)) s)
    (reads : ∀ a ∈ today.actions, ReadsOn (around a) (scope a)) :
    let failStep := fun a s => ∃ x, scope a s x ∧ (read s).dom (key a s x) = false
    let w := (today.withCheckFlag failStep (fun _ => False)).system.toSys
    let f := fun a : SymbolicAction S => (⟨a.id, a.guard,
      fun s => around a (fun x => (read s).value (key a s x)) s⟩ : SymbolicAction S)
    let d := (today.rewriteActions f).system.toSys
    StateJob d (fun s => StateKeyFact read s keys) →
    (∀ s, d.Reach s → ∀ a ∈ today.actions, ∀ y, scope a s y → key a s y ∈ keys) →
    (∀ x, w.Reach x ↔ x.2 = false ∧ d.Reach x.1) ∧
    StateJob w (fun x => x.2 = false) ∧
    (∀ q : S → Prop, StateJob w (fun x => q x.1) ↔ StateJob d q) ∧
    (∀ q : S → Prop, ReachJob w (fun x => q x.1) ↔ ReachJob d q) ∧
    (∀ q : S → S → Prop, StepJob w (fun x y => q x.1 y.1) ↔ StepJob d q) ∧
    (∀ fair goal : (Nat → S) → Prop,
      TemporalJob w (fun σ => fair (fun i => (σ i).1)) (fun σ => goal (fun i => (σ i).1)) ↔
        TemporalJob d fair goal) ∧
    (∀ n s, w.ReachAt n (s, false) ↔ d.ReachAt n s) := by
  intro failStep w f d fact member
  obtain ⟨fact', member'⟩ :=
    apalache_premises_on_run today read keys key dflt scope around written reads fact member
  exact apalache_fixed_key_reads today read keys key dflt scope around written reads fact' member'

theorem apalache_direct_property {M : Sys S} {old new : S → Prop}
    (agree : ∀ s, M.Reach s → old s = new s) : JobRewrite M old new :=
  job_rewrite fun s hs => by rw [agree s hs]

end Repair

section Inductive

private abbrev ExState := MapValue Int Int × Int × Int

private def exStart : ExState := (initialized [0] (fun _ => 0), 0, 0)

private def exRead : SymbolicAction ExState :=
  ⟨1, fun _ => True, fun s => (s.1, s.2.1, (s.1.get? s.2.1).getD 0)⟩

private def exProgram : SymbolicProgram Unit ExState := ⟨[()], fun _ => True, fun _ => exStart, [exRead]⟩

private def exFail : SymbolicAction ExState → ExState → Prop :=
  fun _ s => s.1.fixedAccessError True s.2.1

private theorem ex_read_start : exRead.next exStart = exStart := by
  simp [exRead, exStart, MapValue.get?, initialized, MapValue.domainArray, upd]

private theorem ex_reach (x : ExState × Bool)
    (hx : (exProgram.withCheckFlag exFail (fun _ => False)).system.toSys.Reach x) :
    x = (exStart, false) := by
  refine Sys.Reach.induct (M := (exProgram.withCheckFlag exFail (fun _ => False)).system.toSys)
    (motive := fun x => x = (exStart, false)) ?_ ?_ x hx
  · rintro y ⟨b, _, _, rfl⟩
    simp [SymbolicProgram.withCheckFlag, exProgram]
  · rintro y z _ rfl ⟨c, hc, _, _, rfl⟩
    have hc' : c = exRead.withCheckFlag (exFail exRead) (fun _ => False) := by
      simpa [SymbolicProgram.withCheckFlag, exProgram] using hc
    subst hc'
    have nofail : ¬ exFail exRead exStart := by
      simp [exFail, exStart, MapValue.fixedAccessError, initialized, MapValue.domainArray, upd]
    simp only [SymbolicAction.withCheckFlag, if_neg nofail, ex_read_start]
    simp

theorem inductive_start_breaks_key_proof :
    let w := exProgram.withCheckFlag exFail (fun _ => False)
    let start : Sys (ExState × Bool) :=
      ⟨fun x => x.1.1.dom = domainArray [0] ∧ x.2 = false, w.system.toSys.step⟩
    exProgram.ChecksPass exFail (fun _ => False) ∧
    (∀ x, w.system.toSys.Reach x → StateKeyFact (fun s : ExState => s.1) x.1 [0] ∧ x.1.2.1 ∈ [0]) ∧
    ReachJob start (fun x => x.2 = true) ∧
    ∃ m m' : MapValue Int Int, m.dom = domainArray [0] ∧ MapEq Eq m m' ∧
      ¬ (1 : Int) ∈ [0] ∧ m.value 1 ≠ m'.value 1 := by
  intro w start
  have nofail : ¬ exFail exRead exStart := by
    simp [exFail, exStart, MapValue.fixedAccessError, initialized, MapValue.domainArray, upd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [ex_reach x hx]
    refine ⟨fun h => h, fun a ha => ?_⟩
    have : a = exRead := by simpa [exProgram] using ha
    subst this
    exact nofail
  · intro x hx
    rw [ex_reach x hx]
    exact ⟨FiniteKeys.domain_array_exact [0], by simp [exStart]⟩
  · let s1 : ExState := (initialized [0] (fun _ => 0), 1, 0)
    have fails : exFail exRead s1 := by
      simp [s1, exFail, MapValue.fixedAccessError, initialized, MapValue.domainArray, upd]
    have init : start.init (s1, false) := ⟨by simp [s1, initialized], rfl⟩
    have st : start.step (s1, false) (s1, true) := by
      refine ⟨exRead.withCheckFlag (exFail exRead) (fun _ => False), ?_, by decide, Or.inl fails, ?_⟩
      · exact List.mem_map_of_mem (f := fun a => a.withCheckFlag (exFail a) (fun _ => False))
          (List.mem_singleton_self exRead)
      · simp only [SymbolicAction.withCheckFlag, if_pos fails]
    exact ⟨(s1, true), (Sys.Reach.init init).step st, rfl⟩
  · refine ⟨initialized [0] (fun _ => 0), initialized [0] (fun k => if k = 1 then 1 else 0),
      rfl, ?_, by decide, by simp [initialized]⟩
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using (MapValue.domainArray_mem [0] k).mp hk
    subst hk0
    simp [initialized]

end Inductive

end Talia
