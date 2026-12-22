import Talia.FixedDomain

namespace Talia

inductive ContextDefinitions : Type → Type 1 where
  | empty : ContextDefinitions Unit
  | define {Earlier Value : Type} (earlier : ContextDefinitions Earlier)
      (rhs : Earlier → Value) : ContextDefinitions (Earlier × Value)

namespace ContextDefinitions

def value : {Bindings : Type} → ContextDefinitions Bindings → Bindings
  | _, .empty => ()
  | _, .define earlier rhs => (earlier.value, rhs earlier.value)

def Equations : {Bindings : Type} → ContextDefinitions Bindings → Bindings → Prop
  | _, .empty, _ => True
  | _, .define earlier rhs, (env, x) => earlier.Equations env ∧ x = rhs env

theorem equations_iff {Bindings : Type} (defs : ContextDefinitions Bindings) (env : Bindings) :
    defs.Equations env ↔ env = defs.value := by
  induction defs with
  | empty => cases env; simp [Equations, value]
  | define earlier rhs ih =>
    obtain ⟨env, x⟩ := env
    change earlier.Equations env ∧ x = rhs env ↔ (env, x) = (earlier.value, rhs earlier.value)
    rw [ih]
    constructor
    · rintro ⟨rfl, rfl⟩
      rfl
    · intro same
      cases same
      exact ⟨rfl, rfl⟩

variable {Bindings Free : Type} (defs : ContextDefinitions Bindings)

theorem exists_iff (query : Free → Bindings → Prop) :
    (∃ free env, defs.Equations env ∧ query free env) ↔ ∃ free, query free defs.value := by
  constructor
  · rintro ⟨free, env, eqs, answer⟩
    exact ⟨free, (defs.equations_iff env).mp eqs ▸ answer⟩
  · rintro ⟨free, answer⟩
    exact ⟨free, defs.value, (defs.equations_iff _).mpr rfl, answer⟩

theorem forall_iff (job : Free → Bindings → Prop) :
    (∀ free env, defs.Equations env → job free env) ↔ ∀ free, job free defs.value := by
  constructor
  · exact fun h free => h free defs.value ((defs.equations_iff _).mpr rfl)
  · intro h free env eqs
    rw [(defs.equations_iff env).mp eqs]
    exact h free

theorem exists_iff_of_scope (query : Free → Bindings → Prop)
    (scope : ∀ free env, query free env → defs.Equations env) :
    (∃ free env, query free env) ↔ ∃ free, query free defs.value := by
  rw [← defs.exists_iff query]
  exact ⟨fun ⟨free, env, h⟩ => ⟨free, env, scope free env h, h⟩,
    fun ⟨free, env, _, h⟩ => ⟨free, env, h⟩⟩

section Bounded

variable {P S : Type}

local notation "RawVal" => SymbolicValuation S (Free × Bindings)
local notation "DefVal" => SymbolicValuation S Free

def restore (v : DefVal) : RawVal :=
  ⟨v.state, v.selector, (v.auxiliary, defs.value)⟩

def equationConstraint (v : RawVal) : Prop :=
  defs.Equations v.auxiliary.2

variable (program : Free × Bindings → SymbolicProgram P S)

theorem bounded_context_iff (depth : Nat) (constraints retained : List (RawVal → Prop))
    (v : DefVal) :
    SymbolicContext program depth (defs.equationConstraint :: constraints) retained (defs.restore v) ↔
      SymbolicContext (fun free => program (free, defs.value)) depth
        (constraints.map fun c => c ∘ defs.restore)
        (retained.map fun e => e ∘ defs.restore) v := by
  constructor
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · intro c hc
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
      exact h.2.1 f (List.mem_cons_of_mem _ hf)
    · intro e he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact h.2.2 f hf
  · intro h
    refine ⟨h.1, ?_, fun e he => h.2.2 _ (List.mem_map_of_mem he)⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (defs.equations_iff _).mpr rfl
    · exact h.2.1 _ (List.mem_map_of_mem hc)

theorem bounded_run_iff (depth : Nat) (constraints retained : List (RawVal → Prop))
    (question : RawVal → Prop) (state : Nat → S) (selector : Nat → Nat) (free : Free) :
    (∃ env, let v : RawVal := ⟨state, selector, (free, env)⟩
      SymbolicContext program depth (defs.equationConstraint :: constraints) retained v ∧ question v) ↔
      (SymbolicContext (fun free => program (free, defs.value)) depth
        (constraints.map fun c => c ∘ defs.restore)
        (retained.map fun e => e ∘ defs.restore) ⟨state, selector, free⟩ ∧
        question (defs.restore ⟨state, selector, free⟩)) := by
  rw [← defs.bounded_context_iff program]
  constructor
  · rintro ⟨env, path, answer⟩
    have eqs : defs.Equations env := path.2.1 _ (List.mem_cons_self ..)
    cases (defs.equations_iff env).mp eqs
    exact ⟨path, answer⟩
  · exact fun h => ⟨defs.value, h⟩

theorem bounded_check_iff (depth : Nat) (constraints retained : List (RawVal → Prop))
    (question : RawVal → Prop) :
    (∃ v, SymbolicContext program depth (defs.equationConstraint :: constraints) retained v ∧ question v) ↔
      ∃ v, SymbolicContext (fun free => program (free, defs.value)) depth
        (constraints.map fun c => c ∘ defs.restore)
        (retained.map fun e => e ∘ defs.restore) v ∧ question (defs.restore v) := by
  constructor
  · rintro ⟨⟨state, selector, free, env⟩, path, answer⟩
    exact ⟨⟨state, selector, free⟩,
      (defs.bounded_run_iff program depth constraints retained question state selector free).mp ⟨env, path, answer⟩⟩
  · rintro ⟨⟨state, selector, free⟩, h⟩
    obtain ⟨env, path, answer⟩ :=
      (defs.bounded_run_iff program depth constraints retained question state selector free).mpr h
    exact ⟨⟨state, selector, (free, env)⟩, path, answer⟩

theorem bounded_step_error_iff (depth : Nat) (constraints retained : List (RawVal → Prop))
    (sites : Free × Bindings → FixedWriteErrors P S)
    (eligible : Free × Bindings → SymbolicAction S → Prop) :
    let error := fun (v : RawVal) =>
      FixedStateRep.stepReportedError (program v.auxiliary) (sites v.auxiliary)
        (v.state depth) (eligible v.auxiliary)
    (∃ v, SymbolicContext program depth (defs.equationConstraint :: constraints) retained v ∧ error v) ↔
      ∃ v, SymbolicContext (fun free => program (free, defs.value)) depth
        (constraints.map fun c => c ∘ defs.restore)
        (retained.map fun e => e ∘ defs.restore) v ∧ error (defs.restore v) :=
  defs.bounded_check_iff program depth constraints retained _

end Bounded

theorem initial_error_iff {P S : Type} (program : Free × Bindings → SymbolicProgram P S)
    (sites : Free × Bindings → FixedWriteErrors P S)
    (parameters : Free × Bindings → Prop) (eligible : Free × Bindings → P → Prop) :
    let error := fun aux => FixedStateRep.initialReportedError (program aux) (sites aux) (eligible aux)
    (∃ free env, defs.Equations env ∧ parameters (free, env) ∧ error (free, env)) ↔
      ∃ free, parameters (free, defs.value) ∧ error (free, defs.value) :=
  defs.exists_iff _

theorem range_error_iff (eligible inRange : Free → Bindings → Prop) :
    (∃ free env, defs.Equations env ∧ eligible free env ∧ ¬ inRange free env) ↔
      ∃ free, eligible free defs.value ∧ ¬ inRange free defs.value :=
  defs.exists_iff _

theorem out_of_range_retained (eligible inRange : Free → Bindings → Prop) (free : Free)
    (active : eligible free defs.value) (bad : ¬ inRange free defs.value) :
    ∃ env, defs.Equations env ∧ eligible free env ∧ ¬ inRange free env :=
  ⟨defs.value, (defs.equations_iff _).mpr rfl, active, bad⟩

section Jobs

variable {S : Type} (system : Free → Bindings → Sys S)

theorem stateJob_iff (goal : Free → Bindings → S → Prop) :
    (∀ free env, defs.Equations env → StateJob (system free env) (goal free env)) ↔
      ∀ free, StateJob (system free defs.value) (goal free defs.value) :=
  defs.forall_iff _

theorem reachJob_iff (goal : Free → Bindings → S → Prop) :
    (∃ free env, defs.Equations env ∧ ReachJob (system free env) (goal free env)) ↔
      ∃ free, ReachJob (system free defs.value) (goal free defs.value) :=
  defs.exists_iff _

theorem stepJob_iff (goal : Free → Bindings → S → S → Prop) :
    (∀ free env, defs.Equations env → StepJob (system free env) (goal free env)) ↔
      ∀ free, StepJob (system free defs.value) (goal free defs.value) :=
  defs.forall_iff _

theorem temporalJob_iff (fair goal : Free → Bindings → (Nat → S) → Prop) :
    (∀ free env, defs.Equations env → TemporalJob (system free env) (fair free env) (goal free env)) ↔
      ∀ free, TemporalJob (system free defs.value) (fair free defs.value) (goal free defs.value) :=
  defs.forall_iff _

end Jobs

theorem collection_and_record_bindings {K V Record : Type} (key : K) (set : K → Bool)
    (sets : (K → Bool) → Bool) (map : MapValue K V) (record : Record) :
    let defs := (((ContextDefinitions.empty.define (fun _ => set)).define (fun earlier =>
      fun candidate => sets candidate || (earlier.2 key && candidate key))).define (fun _ => map)).define
      (fun _ => record)
    defs.value = (((((), set), fun candidate => sets candidate || (set key && candidate key)), map), record) :=
  rfl

theorem unscoped_definition_can_change_answer :
    let defs := ContextDefinitions.empty.define (fun _ => false)
    (∃ env : Unit × Bool, env.2 = true) ∧ ¬ (defs.value.2 = true) :=
  ⟨⟨((), true), rfl⟩, Bool.noConfusion⟩

theorem free_dependency_can_change_answer :
    (∃ free : Bool, ∃ x : Bool, x = free ∧ free = true ∧ x = true) ∧
      ¬ (∃ free : Bool, free = true ∧ (false : Bool) = true) :=
  ⟨⟨true, true, rfl, rfl, rfl⟩, fun ⟨_, _, h⟩ => Bool.noConfusion h⟩

end ContextDefinitions
end Talia
