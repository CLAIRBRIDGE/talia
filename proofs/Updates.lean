import Std

/- A semantic pilot, not a proof of the TypeScript compiler or TLA+ parser.
   Updates have distinct targets by construction. Expressions are total and pure.
   Maps, guards, errors, and temporal behavior are outside this theorem. -/
namespace Talia

abbrev State (Key Value : Type) := Key → Value
abbrev Expr (Key Value : Type) := State Key Value → Value
abbrev Updates (Key Value : Type) := Key → Option (Expr Key Value)

-- Evaluate every written expression against the same incoming state.
def applyUpdates (updates : Updates Key Value) (before : State Key Value) :
    State Key Value := fun key =>
  match updates key with
  | none => before key
  | some expression => expression before

-- The conjunction of old/new-state equalities that the backend must express.
def UpdateRelation (updates : Updates Key Value)
    (before after : State Key Value) : Prop :=
  (∀ key expression, updates key = some expression → after key = expression before) ∧
  (∀ key, updates key = none → after key = before key)

theorem updates_sound (updates : Updates Key Value) (before : State Key Value) :
    UpdateRelation updates before (applyUpdates updates before) := by
  constructor
  · intro key expression written
    simp [applyUpdates, written]
  · intro key omitted
    simp [applyUpdates, omitted]

theorem updates_complete (updates : Updates Key Value) (before after : State Key Value)
    (satisfies : UpdateRelation updates before after) :
    after = applyUpdates updates before := by
  funext key
  cases written : updates key with
  | none => simpa [applyUpdates, written] using satisfies.2 key written
  | some expression =>
    simpa [applyUpdates, written] using satisfies.1 key expression written

theorem update_equivalence (updates : Updates Key Value) (before after : State Key Value) :
    UpdateRelation updates before after ↔ after = applyUpdates updates before := by
  constructor
  · exact updates_complete updates before after
  · intro equality
    subst after
    exact updates_sound updates before

theorem omitted_preserved (updates : Updates Key Value) (before : State Key Value)
    (key : Key) (omitted : updates key = none) :
    applyUpdates updates before key = before key := by
  simp [applyUpdates, omitted]

theorem empty_update (before : State Key Value) :
    applyUpdates (fun _ => none) before = before := by
  rfl

inductive Cell where
  | x | y | untouched
  deriving DecidableEq

def swap : Updates Cell Value
  | .x => some (fun before => before .y)
  | .y => some (fun before => before .x)
  | .untouched => none

theorem swap_reads_old_state (before : State Cell Value) :
    applyUpdates swap before .x = before .y ∧
    applyUpdates swap before .y = before .x ∧
    applyUpdates swap before .untouched = before .untouched := by
  exact ⟨rfl, rfl, rfl⟩

theorem swap_twice (before : State Cell Value) :
    applyUpdates swap (applyUpdates swap before) = before := by
  funext key
  cases key <;> rfl

end Talia

#print axioms Talia.update_equivalence
#print axioms Talia.omitted_preserved
#print axioms Talia.empty_update
#print axioms Talia.swap_reads_old_state
#print axioms Talia.swap_twice
