import Talia.FixedMap

namespace Talia

open FiniteKeys

structure FixedWriteErrors (P S : Type) where
  initial : P → Prop
  step : SymbolicAction S → S → Prop

namespace FixedStateRep

variable {Raw Built P : Type}
variable (d : FixedStateRep Raw Built)
variable (p : SymbolicProgram P Raw)
variable (errors : FixedWriteErrors P Raw)

def WriteErrorsExact : Prop :=
  (∀ b ∈ p.paths, p.guard b → (errors.initial b ↔ ¬ d.Asserts (p.written b))) ∧
  ∀ a ∈ p.actions, a.id ≠ 0 → ∀ s, d.Asserts s → a.guard s →
    (errors.step a s ↔ ¬ d.Asserts (a.next s))

def assertAction (a : SymbolicAction Raw) : SymbolicAction Raw :=
  ⟨a.id, fun s => a.guard s ∧ d.Asserts (a.next s), a.next⟩

def asserted : SymbolicProgram P Raw :=
  ⟨p.paths, fun b => p.guard b ∧ d.Asserts (p.written b), p.written, p.actions.map d.assertAction⟩

def buildAction (a : SymbolicAction Raw) : SymbolicAction Built :=
  ⟨a.id, fun s => a.guard (d.decode s) ∧ ¬ errors.step a (d.decode s),
    fun s => d.encode (a.next (d.decode s))⟩

def built : SymbolicProgram P Built :=
  ⟨p.paths, fun b => p.guard b ∧ ¬ errors.initial b,
    fun b => d.encode (p.written b), p.actions.map (d.buildAction errors)⟩

theorem asserted_init {s : Raw} :
    (d.asserted p).system.init s ↔ p.system.init s ∧ d.Asserts s := by
  constructor
  · rintro ⟨b, hb, ⟨hg, valid⟩, same⟩
    exact ⟨⟨b, hb, hg, same⟩, same.symm ▸ valid⟩
  · rintro ⟨⟨b, hb, hg, same⟩, valid⟩
    exact ⟨b, hb, ⟨hg, same ▸ valid⟩, same⟩

theorem asserted_selector {id : Nat} {s t : Raw} (valid : d.Asserts s) :
    (d.asserted p).stepAssertion id s t ↔ p.stepAssertion id s t ∧ d.Asserts t := by
  constructor
  · rintro (⟨h, same⟩ | ⟨b, hid, hb, nonzero, guard, ht⟩)
    · exact ⟨Or.inl ⟨h, same⟩, same.symm ▸ valid⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hg, good⟩ := guard
      exact ⟨Or.inr ⟨a, hid, ha, nonzero, hg, ht⟩, ht.symm ▸ good⟩
  · rintro ⟨⟨zero, same⟩ | ⟨a, hid, ha, nz, hg, ht⟩, good⟩
    · exact Or.inl ⟨zero, same⟩
    · exact Or.inr ⟨d.assertAction a, hid, List.mem_map_of_mem ha, nz, ⟨hg, ht ▸ good⟩, ht⟩

theorem built_init (contract : d.WriteErrorsExact p errors) (s : Built) :
    (d.asserted p).system.init (d.decode s) ↔ (d.built p errors).system.init s := by
  classical
  constructor
  · rintro ⟨b, hb, ⟨hg, good⟩, same⟩
    have he : ¬ errors.initial b := fun h => ((contract.1 b hb hg).mp h) good
    exact ⟨b, hb, ⟨hg, he⟩, by simpa only [d.encode_decode] using congrArg d.encode same⟩
  · rintro ⟨b, hb, ⟨hg, noError⟩, same⟩
    have good : d.Asserts (p.written b) :=
      Classical.byContradiction fun bad => noError ((contract.1 b hb hg).mpr bad)
    exact ⟨b, hb, ⟨hg, good⟩, (congrArg d.decode same).trans (d.decode_encode good)⟩

theorem built_selector (contract : d.WriteErrorsExact p errors) (id : Nat) (s t : Built) :
    (d.asserted p).stepAssertion id (d.decode s) (d.decode t) ↔
      (d.built p errors).stepAssertion id s t := by
  classical
  constructor
  · rintro (⟨zero, same⟩ | ⟨b, hid, hb, nz, guard, ht⟩)
    · exact Or.inl ⟨zero, d.decode_injective same⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hg, good⟩ := guard
      have noError : ¬ errors.step a (d.decode s) := fun he =>
        ((contract.2 a ha nz _ (d.decode_asserts s) hg).mp he) good
      exact Or.inr ⟨d.buildAction errors a, hid, List.mem_map_of_mem ha, nz, ⟨hg, noError⟩,
        by simpa only [d.encode_decode] using congrArg d.encode ht⟩
  · rintro (⟨zero, same⟩ | ⟨b, hid, hb, nz, guard, ht⟩)
    · exact Or.inl ⟨zero, congrArg d.decode same⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hg, noError⟩ := guard
      have good : d.Asserts (a.next (d.decode s)) :=
        Classical.byContradiction fun bad => noError ((contract.2 a ha nz _ (d.decode_asserts s) hg).mpr bad)
      exact Or.inr ⟨d.assertAction a, hid, List.mem_map_of_mem ha, nz, ⟨hg, good⟩,
        (congrArg d.decode ht).trans (d.decode_encode good)⟩

theorem built_step (contract : d.WriteErrorsExact p errors) (s t : Built) :
    (d.asserted p).system.toSys.step (d.decode s) (d.decode t) ↔
      (d.built p errors).system.toSys.step s t := by
  constructor
  · rintro ⟨a, ha⟩
    have encoded := (d.built_selector p errors contract a.id s t).mp (Or.inr ⟨a, rfl, ha⟩)
    rcases encoded with ⟨zero, _⟩ | ⟨b, _, hb⟩
    · exact (ha.2.1 zero).elim
    · exact ⟨b, hb⟩
  · rintro ⟨a, ha⟩
    have encoded := (d.built_selector p errors contract a.id s t).mpr (Or.inr ⟨a, rfl, ha⟩)
    rcases encoded with ⟨zero, _⟩ | ⟨b, _, hb⟩
    · exact (ha.2.1 zero).elim
    · exact ⟨b, hb⟩

theorem asserted_reachable {s : Raw} (hs : (d.asserted p).system.toSys.Reach s) : d.Asserts s := by
  apply Sys.Reach.induct (motive := d.Asserts) (M := (d.asserted p).system.toSys) _ _ s hs
  · exact fun _ init => (d.asserted_init p).mp init |>.2
  · rintro s t _ good ⟨a, ha⟩
    exact ((d.asserted_selector p (id := a.id) good).mp (Or.inr ⟨a, rfl, ha⟩)).2

theorem built_reach (contract : d.WriteErrorsExact p errors) (s : Built) :
    (d.asserted p).system.toSys.Reach (d.decode s) ↔
      (d.built p errors).system.toSys.Reach s := by
  constructor
  · intro hs
    have encoded : ∀ t : Raw, (d.asserted p).system.toSys.Reach t →
        (d.built p errors).system.toSys.Reach (d.encode t) := by
      apply Sys.Reach.induct
      · intro t init
        have good := (d.asserted_init p).mp init |>.2
        apply Sys.Reach.init
        exact (d.built_init p errors contract _).mp (by simpa only [d.decode_encode good] using init)
      · intro a b reach ih step
        have ga := d.asserted_reachable p reach
        have gb := d.asserted_reachable p (reach.step step)
        exact ih.step ((d.built_step p errors contract _ _).mp
          (by simpa only [d.decode_encode ga, d.decode_encode gb] using step))
    simpa only [d.encode_decode] using encoded _ hs
  · intro hs
    exact Sys.Reach.induct
      (fun t init => Sys.Reach.init ((d.built_init p errors contract t).mpr init))
      (fun a b _ ih step => ih.step ((d.built_step p errors contract a b).mpr step)) s hs

theorem stateJob_built (contract : d.WriteErrorsExact p errors) (q : Raw → Prop) :
    StateJob (d.asserted p).system.toSys q ↔
      StateJob (d.built p errors).system.toSys (fun s => q (d.decode s)) := by
  constructor
  · exact fun job s hs => job _ ((d.built_reach p errors contract s).mpr hs)
  · intro job s hs
    have same := d.decode_encode (d.asserted_reachable p hs)
    have h := job (d.encode s) ((d.built_reach p errors contract _).mp (same.symm ▸ hs))
    exact same ▸ h

theorem reachJob_built (contract : d.WriteErrorsExact p errors) (q : Raw → Prop) :
    ReachJob (d.asserted p).system.toSys q ↔
      ReachJob (d.built p errors).system.toSys (fun s => q (d.decode s)) := by
  constructor
  · rintro ⟨s, hs, h⟩
    have same := d.decode_encode (d.asserted_reachable p hs)
    exact ⟨d.encode s, (d.built_reach p errors contract _).mp (same.symm ▸ hs),
      by simpa only [same] using h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨d.decode s, (d.built_reach p errors contract _).mpr hs, h⟩

theorem stepJob_built (contract : d.WriteErrorsExact p errors) (q : Raw → Raw → Prop) :
    StepJob (d.asserted p).system.toSys q ↔
      StepJob (d.built p errors).system.toSys (fun s t => q (d.decode s) (d.decode t)) := by
  constructor
  · intro job s t reach step different
    exact job _ _ ((d.built_reach p errors contract s).mpr reach)
      ((d.built_step p errors contract s t).mpr step) (fun same => different (d.decode_injective same))
  · intro job s t reach step different
    have a := d.decode_encode (d.asserted_reachable p reach)
    have b := d.decode_encode (d.asserted_reachable p (reach.step step))
    have hs := (d.built_reach p errors contract (d.encode s)).mp (a.symm ▸ reach)
    have ht := (d.built_step p errors contract (d.encode s) (d.encode t)).mp
      (by simpa only [a, b] using step)
    have distinct : d.encode s ≠ d.encode t :=
      fun same => different (a.symm.trans ((congrArg d.decode same).trans b))
    simpa only [a, b] using job _ _ hs ht distinct

theorem run_built (contract : d.WriteErrorsExact p errors) (σ : Nat → Built) :
    (d.asserted p).system.toSys.Run (fun i => d.decode (σ i)) ↔ (d.built p errors).system.toSys.Run σ := by
  constructor
  · intro run
    refine ⟨(d.built_init p errors contract _).mp run.1, fun i => ?_⟩
    rcases run.2 i with same | step
    · exact Or.inl (d.decode_injective same)
    · exact Or.inr ((d.built_step p errors contract _ _).mp step)
  · intro run
    refine ⟨(d.built_init p errors contract _).mpr run.1, fun i => ?_⟩
    rcases run.2 i with same | step
    · exact Or.inl (congrArg d.decode same)
    · exact Or.inr ((d.built_step p errors contract _ _).mpr step)

theorem temporalJob_built (contract : d.WriteErrorsExact p errors) (fair goal : (Nat → Raw) → Prop) :
    TemporalJob (d.asserted p).system.toSys fair goal ↔
      TemporalJob (d.built p errors).system.toSys (fun σ => fair (fun i => d.decode (σ i)))
        (fun σ => goal (fun i => d.decode (σ i))) := by
  constructor
  · exact fun job σ run h => job _ ((d.run_built p errors contract σ).mpr run) h
  · intro job σ run h
    let τ i := d.encode (σ i)
    have same : (fun i => d.decode (τ i)) = σ :=
      funext fun i => d.decode_encode (d.asserted_reachable p (run.reach i))
    have builtRun := (d.run_built p errors contract τ).mp (same.symm ▸ run)
    have fh : fair (fun i => d.decode (τ i)) := same.symm ▸ h
    have done : goal (fun i => d.decode (τ i)) := job τ builtRun fh
    exact same ▸ done

theorem fairnessJobs_built (contract : d.WriteErrorsExact p errors) (enabled : Raw → Prop)
    (taken : Raw → Raw → Prop) (goal : (Nat → Raw) → Prop) :
    (TemporalJob (d.asserted p).system.toSys (WF enabled taken) goal ↔
      TemporalJob (d.built p errors).system.toSys (WF (fun s => enabled (d.decode s))
        (fun s t => taken (d.decode s) (d.decode t))) (fun σ => goal (fun i => d.decode (σ i)))) ∧
    (TemporalJob (d.asserted p).system.toSys (SF enabled taken) goal ↔
      TemporalJob (d.built p errors).system.toSys (SF (fun s => enabled (d.decode s))
        (fun s t => taken (d.decode s) (d.decode t))) (fun σ => goal (fun i => d.decode (σ i)))) :=
  ⟨d.temporalJob_built p errors contract (WF enabled taken) goal,
   d.temporalJob_built p errors contract (SF enabled taken) goal⟩

theorem asserted_paths (depth : Nat) (state : Nat → Raw) (selector : Nat → Nat) :
    (d.asserted p).pathAssertions depth state selector ↔
      p.pathAssertions depth state selector ∧ ∀ i ≤ depth, d.Asserts (state i) := by
  constructor
  · intro h
    have valid : ∀ i ≤ depth, d.Asserts (state i) := by
      intro i
      induction i with
      | zero => intro _; exact ((d.asserted_init p).mp h.1).2
      | succ i ih =>
        intro hi
        exact ((d.asserted_selector p (ih (by omega))).mp (h.2 i (by omega))).2
    exact ⟨⟨((d.asserted_init p).mp h.1).1,
      fun i hi => ((d.asserted_selector p (valid i (by omega))).mp (h.2 i hi)).1⟩, valid⟩
  · rintro ⟨path, valid⟩
    exact ⟨(d.asserted_init p).mpr ⟨path.1, valid 0 (Nat.zero_le _)⟩, fun i hi =>
      (d.asserted_selector p (valid i (by omega))).mpr ⟨path.2 i hi, valid (i + 1) (by omega)⟩⟩

variable {Aux : Type}
local notation "Val" => SymbolicValuation Raw Aux
local notation "ValBuilt" => SymbolicValuation Built Aux
variable (program : Aux → SymbolicProgram P Raw)
variable (sites : Aux → FixedWriteErrors P Raw)

def decodeValuation (v : ValBuilt) : Val :=
  ⟨fun i => d.decode (v.state i), v.selector, v.auxiliary⟩

def encodeValuation (v : Val) : ValBuilt :=
  ⟨fun i => d.encode (v.state i), v.selector, v.auxiliary⟩

def assertedContext (depth : Nat) (constraints retained : List (Val → Prop)) (v : Val) : Prop :=
  SymbolicContext (fun aux => d.asserted (program aux)) depth constraints retained v

def builtContext (depth : Nat) (constraints retained : List (Val → Prop)) (v : ValBuilt) : Prop :=
  SymbolicContext (fun aux => d.built (program aux) (sites aux)) depth
    (constraints.map fun c => c ∘ d.decodeValuation) (retained.map fun e => e ∘ d.decodeValuation) v

theorem assertedContext_iff (depth : Nat) (constraints retained : List (Val → Prop)) (v : Val) :
    d.assertedContext program depth constraints retained v ↔
    SymbolicContext program depth constraints retained v ∧ ∀ i ≤ depth, d.Asserts (v.state i) := by
  constructor
  · intro h
    have path := (d.asserted_paths (program v.auxiliary) depth v.state v.selector).mp h.1
    exact ⟨⟨path.1, h.2⟩, path.2⟩
  · rintro ⟨h, frames⟩
    exact ⟨(d.asserted_paths (program v.auxiliary) depth v.state v.selector).mpr ⟨h.1, frames⟩, h.2⟩

theorem builtContext_iff (contract : ∀ aux, d.WriteErrorsExact (program aux) (sites aux))
    (depth : Nat) (constraints retained : List (Val → Prop)) (v : ValBuilt) :
    d.assertedContext program depth constraints retained (d.decodeValuation v) ↔
      d.builtContext program sites depth constraints retained v := by
  have hi := d.built_init (program v.auxiliary) (sites v.auxiliary) (contract v.auxiliary) (v.state 0)
  have step i := d.built_selector (program v.auxiliary) (sites v.auxiliary) (contract v.auxiliary)
    (v.selector i) (v.state i) (v.state (i + 1))
  constructor
  · intro h
    refine ⟨⟨hi.mp h.1.1, fun i hi => (step i).mp (h.1.2 i hi)⟩, ?_, ?_⟩
    · intro c hc
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
      exact h.2.1 f hf
    · intro e he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact h.2.2 f hf
  · intro h
    exact ⟨⟨hi.mpr h.1.1, fun i hi => (step i).mpr (h.1.2 i hi)⟩,
      fun c hc => h.2.1 _ (List.mem_map_of_mem hc),
      fun e he => h.2.2 _ (List.mem_map_of_mem he)⟩

theorem encode_bounded_run (contract : ∀ aux, d.WriteErrorsExact (program aux) (sites aux))
    (depth : Nat) (constraints retained : List (Val → Prop))
    (localC : ∀ c ∈ constraints, SymbolicValuation.PrefixLocal depth c)
    (localE : ∀ e ∈ retained, SymbolicValuation.PrefixLocal depth e)
    (v : Val) (path : d.assertedContext program depth constraints retained v) :
    v.AgreesThrough depth (d.decodeValuation (d.encodeValuation v)) ∧
      d.builtContext program sites depth constraints retained (d.encodeValuation v) := by
  have valid := ((d.assertedContext_iff program depth constraints retained v).mp path).2
  have same : v.AgreesThrough depth (d.decodeValuation (d.encodeValuation v)) :=
    ⟨rfl, rfl, fun i hi => (d.decode_encode (valid i hi)).symm⟩
  exact ⟨same, (d.builtContext_iff program sites contract depth constraints retained _).mp
    (symbolicContext_transport _ depth constraints retained localC localE same path)⟩

theorem bounded_check_built (contract : ∀ aux, d.WriteErrorsExact (program aux) (sites aux))
    (depth : Nat) (constraints retained : List (Val → Prop)) (question : Val → Prop)
    (localC : ∀ c ∈ constraints, SymbolicValuation.PrefixLocal depth c)
    (localE : ∀ e ∈ retained, SymbolicValuation.PrefixLocal depth e)
    (localQ : SymbolicValuation.PrefixLocal depth question) :
    (∃ v, d.assertedContext program depth constraints retained v ∧ question v) ↔
    (∃ v, d.builtContext program sites depth constraints retained v ∧ question (d.decodeValuation v)) := by
  constructor
  · rintro ⟨v, path, target⟩
    obtain ⟨same, run⟩ := d.encode_bounded_run program sites contract depth constraints retained localC localE v path
    exact ⟨d.encodeValuation v, run, (localQ _ _ same).mp target⟩
  · rintro ⟨v, path, target⟩
    exact ⟨d.decodeValuation v, (d.builtContext_iff program sites contract depth constraints retained _).mpr path, target⟩

def initialDomainError (eligible : P → Prop) : Prop :=
  ∃ b ∈ p.paths, p.guard b ∧ eligible b ∧ ¬ d.Asserts (p.written b)

def initialReportedError (eligible : P → Prop) : Prop :=
  ∃ b ∈ p.paths, p.guard b ∧ eligible b ∧ errors.initial b

theorem initial_error_built (contract : d.WriteErrorsExact p errors) (eligible : P → Prop) :
    d.initialDomainError p eligible ↔ initialReportedError p errors eligible := by
  constructor
  · rintro ⟨b, hb, guard, active, err⟩
    exact ⟨b, hb, guard, active, (contract.1 b hb guard).mpr err⟩
  · rintro ⟨b, hb, guard, active, err⟩
    exact ⟨b, hb, guard, active, (contract.1 b hb guard).mp err⟩

theorem initial_error_query_built (contract : ∀ aux, d.WriteErrorsExact (program aux) (sites aux))
    (parameters : Aux → Prop) (eligible : Aux → P → Prop) :
    (∃ aux, parameters aux ∧ d.initialDomainError (program aux) (eligible aux)) ↔
    (∃ aux, parameters aux ∧ initialReportedError (program aux) (sites aux) (eligible aux)) :=
  ⟨fun ⟨aux, h, he⟩ => ⟨aux, h, (d.initial_error_built _ _ (contract aux) _).mp he⟩,
   fun ⟨aux, h, he⟩ => ⟨aux, h, (d.initial_error_built _ _ (contract aux) _).mpr he⟩⟩

def stepDomainError (s : Raw) (eligible : SymbolicAction Raw → Prop) : Prop :=
  ∃ a ∈ p.actions, a.id ≠ 0 ∧ a.guard s ∧ eligible a ∧ ¬ d.Asserts (a.next s)

def stepReportedError (s : Raw) (eligible : SymbolicAction Raw → Prop) : Prop :=
  ∃ a ∈ p.actions, a.id ≠ 0 ∧ a.guard s ∧ eligible a ∧ errors.step a s

theorem step_error_built (contract : d.WriteErrorsExact p errors) (s : Built)
    (eligible : SymbolicAction Raw → Prop) :
    d.stepDomainError p (d.decode s) eligible ↔ stepReportedError p errors (d.decode s) eligible := by
  constructor
  · rintro ⟨a, ha, id, guard, active, err⟩
    exact ⟨a, ha, id, guard, active, (contract.2 a ha id _ (d.decode_asserts s) guard).mpr err⟩
  · rintro ⟨a, ha, id, guard, active, err⟩
    exact ⟨a, ha, id, guard, active, (contract.2 a ha id _ (d.decode_asserts s) guard).mp err⟩

theorem bounded_step_error_built (contract : ∀ aux, d.WriteErrorsExact (program aux) (sites aux))
    (depth : Nat) (constraints retained : List (Val → Prop))
    (eligible : Aux → SymbolicAction Raw → Prop)
    (localC : ∀ c ∈ constraints, SymbolicValuation.PrefixLocal depth c)
    (localE : ∀ e ∈ retained, SymbolicValuation.PrefixLocal depth e) :
    (∃ v, d.assertedContext program depth constraints retained v ∧
      d.stepDomainError (program v.auxiliary) (v.state depth) (eligible v.auxiliary)) ↔
    (∃ v, d.builtContext program sites depth constraints retained v ∧
      stepReportedError (program v.auxiliary) (sites v.auxiliary) (d.decode (v.state depth)) (eligible v.auxiliary)) := by
  have localQ : SymbolicValuation.PrefixLocal depth (fun v =>
      d.stepDomainError (program v.auxiliary) (v.state depth) (eligible v.auxiliary)) := by
    intro x y same
    dsimp only
    rw [same.2.1, same.2.2 depth (Nat.le_refl _)]
  rw [d.bounded_check_built program sites contract depth constraints retained _ localC localE localQ]
  constructor
  · rintro ⟨v, h, err⟩
    exact ⟨v, h, (d.step_error_built _ _ (contract v.auxiliary) _ _).mp err⟩
  · rintro ⟨v, h, err⟩
    exact ⟨v, h, (d.step_error_built _ _ (contract v.auxiliary) _ _).mpr err⟩

end FixedStateRep

namespace FixedMapDecl

variable {Name K V E P : Type} [DecidableEq Name] [DecidableEq K]
variable (d : FixedMapDecl Name K)
variable (p : SymbolicProgram P (NamedMapState Name K V E))
variable (errors : FixedWriteErrors P (NamedMapState Name K V E))
local notation "rep" => d.representation (V := V) (E := E)
local notation "rawRep" =>
  @FixedMapDecl.representation Name K V E (Classical.typeDecidableEq Name) inferInstance d

noncomputable abbrev WriteErrorsExact := FixedStateRep.WriteErrorsExact rawRep p errors
noncomputable abbrev assertAction := FixedStateRep.assertAction rawRep
noncomputable abbrev asserted := FixedStateRep.asserted rawRep p
abbrev buildAction := FixedStateRep.buildAction rep errors
abbrev built := FixedStateRep.built rep p errors
abbrev decodeValuation {Aux : Type} := @FixedStateRep.decodeValuation _ _ rep Aux
abbrev encodeValuation {Aux : Type} (v : SymbolicValuation (NamedMapState Name K V E) Aux) :
    SymbolicValuation (d.ValueState V E) Aux :=
  ⟨fun i => d.encode (v.state i), v.selector, v.auxiliary⟩

omit [DecidableEq Name] in
theorem asserted_init : type_of% (@FixedStateRep.asserted_init _ _ _ rawRep p) :=
  @FixedStateRep.asserted_init _ _ _ rawRep p
omit [DecidableEq Name] in
theorem asserted_selector : type_of% (@FixedStateRep.asserted_selector _ _ _ rawRep p) :=
  @FixedStateRep.asserted_selector _ _ _ rawRep p
theorem built_init : type_of% (FixedStateRep.built_init rep p errors) :=
  FixedStateRep.built_init rep p errors
theorem built_selector : type_of% (FixedStateRep.built_selector rep p errors) :=
  FixedStateRep.built_selector rep p errors
theorem built_step : type_of% (FixedStateRep.built_step rep p errors) :=
  FixedStateRep.built_step rep p errors
omit [DecidableEq Name] in
theorem asserted_reachable : type_of% (@FixedStateRep.asserted_reachable _ _ _ rawRep p) :=
  @FixedStateRep.asserted_reachable _ _ _ rawRep p
theorem built_reach : type_of% (FixedStateRep.built_reach rep p errors) :=
  FixedStateRep.built_reach rep p errors
theorem stateJob_built : type_of% (FixedStateRep.stateJob_built rep p errors) :=
  FixedStateRep.stateJob_built rep p errors
theorem reachJob_built : type_of% (FixedStateRep.reachJob_built rep p errors) :=
  FixedStateRep.reachJob_built rep p errors
theorem stepJob_built : type_of% (FixedStateRep.stepJob_built rep p errors) :=
  FixedStateRep.stepJob_built rep p errors
theorem run_built : type_of% (FixedStateRep.run_built rep p errors) :=
  FixedStateRep.run_built rep p errors
theorem temporalJob_built : type_of% (FixedStateRep.temporalJob_built rep p errors) :=
  FixedStateRep.temporalJob_built rep p errors
theorem fairnessJobs_built : type_of% (FixedStateRep.fairnessJobs_built rep p errors) :=
  FixedStateRep.fairnessJobs_built rep p errors
omit [DecidableEq Name] in
theorem asserted_paths : type_of% (FixedStateRep.asserted_paths rawRep p) :=
  FixedStateRep.asserted_paths rawRep p

variable {Aux : Type}
variable (program : Aux → SymbolicProgram P (NamedMapState Name K V E))
variable (sites : Aux → FixedWriteErrors P (NamedMapState Name K V E))

noncomputable abbrev assertedContext := FixedStateRep.assertedContext rawRep program
abbrev builtContext := FixedStateRep.builtContext rep program sites

omit [DecidableEq Name] in
theorem assertedContext_iff : type_of% (FixedStateRep.assertedContext_iff rawRep program) :=
  FixedStateRep.assertedContext_iff rawRep program
theorem builtContext_iff : type_of% (FixedStateRep.builtContext_iff rep program sites) :=
  FixedStateRep.builtContext_iff rep program sites
theorem encode_bounded_run : type_of% (FixedStateRep.encode_bounded_run rep program sites) :=
  FixedStateRep.encode_bounded_run rep program sites
theorem bounded_check_built : type_of% (FixedStateRep.bounded_check_built rep program sites) :=
  FixedStateRep.bounded_check_built rep program sites

noncomputable abbrev initialDomainError := FixedStateRep.initialDomainError rawRep p
abbrev initialReportedError := FixedStateRep.initialReportedError p errors
noncomputable abbrev stepDomainError := FixedStateRep.stepDomainError rawRep p
abbrev stepReportedError := FixedStateRep.stepReportedError p errors

omit [DecidableEq Name] in
theorem initial_error_built : type_of% (FixedStateRep.initial_error_built rawRep p errors) :=
  FixedStateRep.initial_error_built rawRep p errors
omit [DecidableEq Name] in
theorem initial_error_query_built : type_of% (FixedStateRep.initial_error_query_built rawRep program sites) :=
  FixedStateRep.initial_error_query_built rawRep program sites
theorem step_error_built : type_of% (FixedStateRep.step_error_built rep p errors) :=
  FixedStateRep.step_error_built rep p errors
theorem bounded_step_error_built : type_of% (FixedStateRep.bounded_step_error_built rep program sites) :=
  FixedStateRep.bounded_step_error_built rep program sites

end FixedMapDecl

private def testDecl : FixedMapDecl Unit Bool := ⟨(), []⟩
private def goodState : NamedMapState Unit Bool Unit Bool :=
  (fun _ => MapValue.initialized [] (fun _ => ()), false)

private def badState : NamedMapState Unit Bool Unit Bool :=
  (fun _ => MapValue.initialized [true] (fun _ => ()), true)

private def badWrite : SymbolicAction (NamedMapState Unit Bool Unit Bool) :=
  ⟨1, fun _ => True, fun _ => badState⟩

private def testProgram : SymbolicProgram Unit (NamedMapState Unit Bool Unit Bool) :=
  ⟨[()], fun _ => True, fun _ => goodState, [badWrite]⟩

private def ignoredErrors : FixedWriteErrors Unit (NamedMapState Unit Bool Unit Bool) :=
  ⟨fun _ => False, fun _ _ => False⟩

theorem fixed_write_without_error_changes_jobs :
    let s := testDecl.encode goodState
    let old := (testDecl.asserted testProgram).system.toSys
    let new := (testDecl.built testProgram ignoredErrors).system.toSys
    ¬ ReachJob old (fun x => x.2 = true) ∧ ReachJob new (fun x => x.2.2 = true) ∧
    testDecl.stepDomainError testProgram (testDecl.decode s) (fun _ => True) ∧
    ¬ FixedMapDecl.stepReportedError testProgram ignoredErrors (testDecl.decode s) (fun _ => True) := by
  have invalid : ¬ testDecl.Asserts badState := by
    intro h
    have hd := (fixed_domain_array _ _).mp h |>.1
    have : true = false := congrFun hd true
    cases this
  have noStep : ∀ s t, ¬ (testDecl.asserted testProgram).system.toSys.step s t := by
    intro s t h
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb, same⟩ := List.mem_map.mp ha.1
    have eq : b = badWrite := List.mem_singleton.mp hb
    subst b
    have guard := ha.2.2.1
    rw [← same] at guard
    exact invalid guard.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨s, reach, ht⟩
    have hf : s.2 = false := Sys.Reach.induct (M := (testDecl.asserted testProgram).system.toSys)
      (motive := fun x => x.2 = false) (fun _ ⟨_, _, _, eq⟩ => congrArg Prod.snd eq)
        (fun _ _ _ _ step => (noStep _ _ step).elim) s reach
    exact Bool.noConfusion (ht.symm.trans hf)
  · let new := (testDecl.built testProgram ignoredErrors).system.toSys
    have initial : new.init (testDecl.encode goodState) :=
      ⟨(), by simp [FixedMapDecl.built, FixedStateRep.built, testProgram], ⟨trivial, not_false⟩, rfl⟩
    have step : new.step (testDecl.encode goodState) (testDecl.encode badState) :=
      ⟨testDecl.buildAction ignoredErrors badWrite, List.mem_map_of_mem (by simp [testProgram]),
        by decide, ⟨trivial, not_false⟩, rfl⟩
    exact ⟨testDecl.encode badState, (Sys.Reach.init initial).step step, rfl⟩
  · exact ⟨badWrite, by simp [testProgram], by decide, trivial, trivial, invalid⟩
  · rintro ⟨_, _, _, _, _, h⟩
    exact h

end Talia
