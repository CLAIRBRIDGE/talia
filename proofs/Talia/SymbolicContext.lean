import Talia.MapValues

namespace Talia

def InitPathTaken {P S : Type} (guard : P → Prop) (written : P → S) (p : P) (s : S) : Prop :=
  guard p ∧ s = written p

def InitPathsCover {P S : Type} (M : Sys S) (paths : List P) (guard : P → Prop)
    (written : P → S) : Prop :=
  ∀ s, M.init s → ∃ p ∈ paths, InitPathTaken guard written p s

def StateKeyFact {S K V : Type} (read : S → MapValue K V) (s : S) (keys : List K) : Prop :=
  MapValue.Exact (read s).dom keys

def StateSlotFact {S K : Type} (dom : S → K → Bool) (s : S) (slots : List (K × Bool)) : Prop :=
  MapValue.SlotFact (dom s) slots

def StateRowFacts {S K J V : Type} (read : S → MapValue K (MapValue J V)) (s : S)
    (outer : List K) (rows : K → List J) : Prop :=
  ∀ i ∈ outer, StateKeyFact (fun x => (read x).value i) s (rows i)

structure SymbolicAction (S : Type) where
  id : Nat
  guard : S → Prop
  next : S → S

structure SymbolicProgram (P S : Type) where
  paths : List P
  guard : P → Prop
  written : P → S
  actions : List (SymbolicAction S)

def SymbolicProgram.system {P S : Type} (p : SymbolicProgram P S) : LSys S (SymbolicAction S) where
  init s := ∃ branch ∈ p.paths, InitPathTaken p.guard p.written branch s
  step s a t := a ∈ p.actions ∧ a.id ≠ 0 ∧ a.guard s ∧ t = a.next s

theorem SymbolicProgram.init_cover {P S : Type} (p : SymbolicProgram P S) :
    InitPathsCover p.system.toSys p.paths p.guard p.written :=
  fun _ h => h

def SymbolicAction.mapWrite {K V E : Type} (id : Nat) (guard : MapValue K V × E → Prop)
    (write : MapValue K V × E → MapValue K V) (rest : MapValue K V × E → E) :
    SymbolicAction (MapValue K V × E) :=
  ⟨id, guard, fun s => (write s, rest s)⟩

theorem SymbolicProgram.map_write_read {P K V E : Type}
    {p : SymbolicProgram P (MapValue K V × E)} {s t : MapValue K V × E}
    {id : Nat} {guard : MapValue K V × E → Prop}
    {write : MapValue K V × E → MapValue K V} {rest : MapValue K V × E → E}
    (step : p.system.step s (SymbolicAction.mapWrite id guard write rest) t) :
    t.1 = write s :=
  congrArg Prod.fst step.2.2.2

def SymbolicProgram.mapInit {P K V E : Type} [DecidableEq K] (paths : List P)
    (guard : P → Prop) (keys : List K) (values : P → K → V) (rest : P → E)
    (actions : List (SymbolicAction (MapValue K V × E))) :
    SymbolicProgram P (MapValue K V × E) :=
  ⟨paths, guard, fun p => (MapValue.initialized keys (values p), rest p), actions⟩

structure SymbolicValuation (S Aux : Type) where
  state : Nat → S
  selector : Nat → Nat
  auxiliary : Aux

def SymbolicProgram.stepAssertion {P S : Type} (p : SymbolicProgram P S)
    (selector : Nat) (s t : S) : Prop :=
  (selector = 0 ∧ t = s) ∨ ∃ a, selector = a.id ∧ p.system.step s a t

theorem SymbolicProgram.stepAssertion_zero {P S : Type} (p : SymbolicProgram P S) (s t : S) :
    p.stepAssertion 0 s t ↔ t = s := by
  constructor
  · rintro (⟨_, same⟩ | ⟨a, hid, step⟩)
    · exact same
    · exact (step.2.1 hid.symm).elim
  · exact fun same => Or.inl ⟨rfl, same⟩

theorem SymbolicProgram.stepAssertion_iff {P S : Type} (p : SymbolicProgram P S) (s t : S) :
    (∃ id, p.stepAssertion id s t) ↔ p.system.toSys.withStutter.step s t := by
  constructor
  · rintro ⟨_, ⟨_, same⟩ | ⟨a, _, step⟩⟩
    · exact Or.inl same
    · exact Or.inr ⟨a, step⟩
  · intro step
    rcases step with same | ⟨a, ha⟩
    · exact ⟨0, Or.inl ⟨rfl, same⟩⟩
    · exact ⟨a.id, Or.inr ⟨a, rfl, ha⟩⟩

def SymbolicProgram.pathAssertions {P S : Type} (p : SymbolicProgram P S)
    (depth : Nat) (state : Nat → S) (selector : Nat → Nat) : Prop :=
  p.system.init (state 0) ∧ ∀ i, i < depth → p.stepAssertion (selector i) (state i) (state (i + 1))

theorem SymbolicProgram.stutter_prefix {P S : Type} (p : SymbolicProgram P S) (depth : Nat)
    {s : S} (initial : p.system.init s) :
    p.pathAssertions depth (fun _ => s) (fun _ => 0) :=
  ⟨initial, fun _ _ => (p.stepAssertion_zero s s).mpr rfl⟩

theorem SymbolicProgram.pathAssertions_iff_prefix {P S : Type} (p : SymbolicProgram P S)
    (depth : Nat) (state : Nat → S) :
    (∃ selector, p.pathAssertions depth state selector) ↔ p.system.toSys.withStutter.Prefix depth state := by
  constructor
  · rintro ⟨id, initial, steps⟩
    exact ⟨initial, fun i hi => (p.stepAssertion_iff _ _).mp ⟨id i, steps i hi⟩⟩
  · rintro ⟨initial, steps⟩
    classical
    let chooseId i := if hi : i < depth then
      Classical.choose ((p.stepAssertion_iff _ _).mpr (steps i hi)) else 0
    refine ⟨chooseId, initial, fun i hi => ?_⟩
    simpa only [chooseId, dif_pos hi] using
      Classical.choose_spec ((p.stepAssertion_iff _ _).mpr (steps i hi))

theorem SymbolicProgram.pathAssertions_iff_reachAt {P S : Type} (p : SymbolicProgram P S)
    (depth : Nat) (s : S) :
    (∃ state selector, p.pathAssertions depth state selector ∧ state depth = s) ↔
      p.system.toSys.withStutter.ReachAt depth s := by
  rw [Sys.reachAt_iff_prefix]
  constructor
  · rintro ⟨state, id, h, last⟩
    exact ⟨state, (p.pathAssertions_iff_prefix depth state).mp ⟨id, h⟩, last⟩
  · rintro ⟨state, h, last⟩
    obtain ⟨id, path⟩ := (p.pathAssertions_iff_prefix depth state).mpr h
    exact ⟨state, id, path, last⟩

def SymbolicContext {P S Aux : Type} (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints retainedErrors : List (SymbolicValuation S Aux → Prop))
    (v : SymbolicValuation S Aux) : Prop :=
  (p v.auxiliary).pathAssertions depth v.state v.selector ∧
    (∀ c ∈ constraints, c v) ∧ ∀ e ∈ retainedErrors, ¬ e v

theorem symbolicContext_prefix {P S Aux : Type} {p : Aux → SymbolicProgram P S}
    {depth : Nat} {constraints retained : List (SymbolicValuation S Aux → Prop)}
    {v : SymbolicValuation S Aux} (h : SymbolicContext p depth constraints retained v) :
    (p v.auxiliary).system.toSys.withStutter.Prefix depth v.state :=
  ((p v.auxiliary).pathAssertions_iff_prefix depth v.state).mp ⟨v.selector, h.1⟩

theorem symbolicContext_exists_iff_prefix {P S Aux : Type} (p : Aux → SymbolicProgram P S)
    (depth : Nat) (constraints retained : List (SymbolicValuation S Aux → Prop))
    (state : Nat → S) (aux : Aux)
    (independent : ∀ a b : Nat → Nat,
      ((∀ c ∈ constraints, c ⟨state, a, aux⟩) ∧ ∀ e ∈ retained, ¬ e ⟨state, a, aux⟩) ↔
      ((∀ c ∈ constraints, c ⟨state, b, aux⟩) ∧ ∀ e ∈ retained, ¬ e ⟨state, b, aux⟩)) :
    (∃ id, SymbolicContext p depth constraints retained ⟨state, id, aux⟩) ↔
      (p aux).system.toSys.withStutter.Prefix depth state ∧
      (∀ c ∈ constraints, c ⟨state, fun _ => 0, aux⟩) ∧
      ∀ e ∈ retained, ¬ e ⟨state, fun _ => 0, aux⟩ := by
  constructor
  · rintro ⟨id, h⟩
    exact ⟨symbolicContext_prefix h, (independent id _).mp h.2⟩
  · rintro ⟨hp, filters⟩
    obtain ⟨id, asserts⟩ := ((p aux).pathAssertions_iff_prefix depth state).mpr hp
    exact ⟨id, asserts, (independent id _).mpr filters⟩

theorem symbolicContext_iff_reachAt {P S Aux : Type} (p : Aux → SymbolicProgram P S)
    (depth : Nat) (s : S) (aux : Aux) :
    (∃ v : SymbolicValuation S Aux, SymbolicContext p depth [] [] v ∧
      v.state depth = s ∧ v.auxiliary = aux) ↔ (p aux).system.toSys.withStutter.ReachAt depth s := by
  rw [← (p aux).pathAssertions_iff_reachAt]
  constructor
  · rintro ⟨v, h, last, same⟩
    exact ⟨v.state, v.selector, same ▸ h.1, last⟩
  · rintro ⟨state, id, h, last⟩
    exact ⟨⟨state, id, aux⟩, ⟨h, by simp, by simp⟩, last, rfl⟩

def SymbolicValuation.AgreesThrough {S Aux : Type} (depth : Nat)
    (x y : SymbolicValuation S Aux) : Prop :=
  x.selector = y.selector ∧ x.auxiliary = y.auxiliary ∧ ∀ i ≤ depth, x.state i = y.state i

def SymbolicValuation.PrefixLocal {S Aux : Type} (depth : Nat)
    (test : SymbolicValuation S Aux → Prop) : Prop :=
  ∀ x y, x.AgreesThrough depth y → (test x ↔ test y)

theorem symbolicContext_transport {P S Aux : Type} (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    (localC : ∀ c ∈ constraints, SymbolicValuation.PrefixLocal depth c)
    (localE : ∀ e ∈ retained, SymbolicValuation.PrefixLocal depth e)
    {x y : SymbolicValuation S Aux} (same : x.AgreesThrough depth y)
    (h : SymbolicContext p depth constraints retained x) :
    SymbolicContext p depth constraints retained y := by
  refine ⟨⟨?_, ?_⟩, fun c hc => (localC c hc x y same).mp (h.2.1 c hc),
    fun e he bad => h.2.2 e he ((localE e he x y same).mpr bad)⟩
  · rw [← same.2.1, ← same.2.2 0 (Nat.zero_le _)]
    exact h.1.1
  · intro i hi
    rw [← same.2.1, ← same.1, ← same.2.2 i (by omega), ← same.2.2 (i + 1) (by omega)]
    exact h.1.2 i hi

end Talia
