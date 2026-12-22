import Lean

/- Translation-validation pilot for scalar next blocks with literal/reference RHSs.
   The theorem quantifies over all before/after states. The actual ISLE output is
   supplied as data; neither the ISLE compiler nor Rust helpers are assumed correct. -/
namespace Talia.ScalarNext

abbrev State (Value : Type) := Nat → Value

inductive Rhs (Value : Type) where
  | literal : Value → Rhs Value
  | read : Nat → Rhs Value
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

structure Slot (Value : Type) where
  key : Nat
  rhs : Option (Rhs Value)
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

inductive Term (Value : Type) where
  | literal : Value → Term Value
  | before : Nat → Term Value
  | after : Nat → Term Value
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

inductive Clause (Value : Type) where
  | equal : Term Value → Term Value → Clause Value
  | unchanged : Nat → Clause Value
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

inductive Formula (Value : Type) where
  | truth : Formula Value
  | atom : Clause Value → Formula Value
  | both : Formula Value → Formula Value → Formula Value
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

def evalRhs (before : State Value) : Rhs Value → Value
  | .literal value => value
  | .read key => before key

def slotMeaning (slot : Slot Value) (before after : State Value) : Prop :=
  after slot.key = match slot.rhs with
    | none => before slot.key
    | some rhs => evalRhs before rhs

def sourceMeaning : List (Slot Value) → State Value → State Value → Prop
  | [], _, _ => True
  | slot :: rest, before, after =>
      slotMeaning slot before after ∧ sourceMeaning rest before after

def evalTerm (before after : State Value) : Term Value → Value
  | .literal value => value
  | .before key => before key
  | .after key => after key

def clauseMeaning (clause : Clause Value) (before after : State Value) : Prop :=
  match clause with
  | .equal left right => evalTerm before after left = evalTerm before after right
  | .unchanged key => after key = before key

def targetMeaning : Formula Value → State Value → State Value → Prop
  | .truth, _, _ => True
  | .atom clause, before, after => clauseMeaning clause before after
  | .both left right, before, after =>
      targetMeaning left before after ∧ targetMeaning right before after

def clausesMeaning : List (Clause Value) → State Value → State Value → Prop
  | [], _, _ => True
  | clause :: rest, before, after =>
      clauseMeaning clause before after ∧ clausesMeaning rest before after

def flatten : Formula Value → List (Clause Value)
  | .truth => []
  | .atom clause => [clause]
  | .both left right => flatten left ++ flatten right

def expectedRhs : Rhs Value → Term Value
  | .literal value => .literal value
  | .read key => .before key

def expectedClause (slot : Slot Value) : Clause Value :=
  match slot.rhs with
  | none => .unchanged slot.key
  | some rhs => .equal (.after slot.key) (expectedRhs rhs)

def validates [DecidableEq Value] (input : List (Slot Value))
    (output : Formula Value) : Bool :=
  decide (flatten output = input.map expectedClause)

theorem expectedRhs_correct (rhs : Rhs Value) (before after : State Value) :
    evalTerm before after (expectedRhs rhs) = evalRhs before rhs := by
  cases rhs <;> rfl

theorem expectedClause_correct (slot : Slot Value) (before after : State Value) :
    clauseMeaning (expectedClause slot) before after ↔ slotMeaning slot before after := by
  cases slot with
  | mk key rhs =>
    cases rhs with
    | none => rfl
    | some rhs => cases rhs <;> rfl

theorem clauses_append (left right : List (Clause Value)) (before after : State Value) :
    clausesMeaning (left ++ right) before after ↔
      clausesMeaning left before after ∧ clausesMeaning right before after := by
  induction left with
  | nil => simp [clausesMeaning]
  | cons clause rest ih => simp [clausesMeaning, ih, and_assoc]

theorem flatten_correct (formula : Formula Value) (before after : State Value) :
    clausesMeaning (flatten formula) before after ↔ targetMeaning formula before after := by
  induction formula with
  | truth => rfl
  | atom clause => simp [flatten, clausesMeaning, targetMeaning]
  | both left right ihLeft ihRight =>
    simp [flatten, targetMeaning, clauses_append, ihLeft, ihRight]

theorem expectedClauses_correct (input : List (Slot Value)) (before after : State Value) :
    clausesMeaning (input.map expectedClause) before after ↔ sourceMeaning input before after := by
  induction input with
  | nil => rfl
  | cons slot rest ih =>
    simp [clausesMeaning, sourceMeaning, expectedClause_correct, ih]

-- The accepted output denotes exactly the source transition relation, for every
-- state and every value type. This is independent of how Rust/ISLE built it.
theorem validation_sound [DecidableEq Value] (input : List (Slot Value))
    (output : Formula Value) (accepted : validates input output = true)
    (before after : State Value) :
    targetMeaning output before after ↔ sourceMeaning input before after := by
  have identical : flatten output = input.map expectedClause := of_decide_eq_true accepted
  rw [← flatten_correct, identical, expectedClauses_correct]

inductive Scalar where
  | boolean : Bool → Scalar
  | integer : Int → Scalar
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

end Talia.ScalarNext

#print axioms Talia.ScalarNext.validation_sound
