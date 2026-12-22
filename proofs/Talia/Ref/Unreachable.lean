import Talia.Ref.Inst

/-!
# The reference: `unreachable("text")`

`unreachable("text")` is an expression of any
type. It has no value. A state that reaches it stops the run with a located error; a place
that no state reaches has no effect. The reference models the stop as an evaluation fault
(`unreachableFault`, `Sem.lean`), the outcome that a division by zero has: a job whose
reading reaches it gets the verdict `refused(fault: reached unreachable: text)`, and a fault
in the initial state or in a step makes the whole run that failure.

1. Reached: the value of the term is the fault, at each depth that is no failure for depth
   (`eval_unreachable`); the fault is no failure for depth (`unreachable_not_depth`), so its
   verdict is a refusal with a reason (`unreachable_refusal`).
2. Not reached: the side of `&&`, `||`, `=>` that is not read and the arm of an `if` that is
   not taken have no effect on the value (`and_skips`, `or_skips`, `imp_skips`, `ite_then`,
   `ite_else`).
3. The place: the term needs no value of the type of its place. At an operand of each
   operator, the condition or a taken arm of an `if`, the value of a `let`, a bound of a
   range, an item of a set and the domain of a quantifier, the value is the fault, never a
   fault of a wrong type (`at_place_first`, `at_place_after`).
4. The jobs: a state invariant or a reach whose table fails with the fault has the verdict
   of that fault (`inv_fault`, `reach_fault`); an initial state that fails with it makes the
   model and the whole run that fault (`init_fault`).

The facts on whole projects (an invariant, a `fn`, a `derived`, a temporal property, the
initial state and a step, reached and not reached) are the acceptance models
`tests/generated/reference/r9_unreachable/`, run on the program `talia-ref`.
-/

namespace Talia.Ref

/-! ## Reached -/

/-- A REACHED `unreachable("text")` IS THE FAULT: each depth that can read a term reads it as
the evaluation fault with its text. -/
theorem eval_unreachable (o : Order) (D : Decls) (n : Nat) (sc : Scope) (s t : St)
    (msg : String) :
    eval o D (n + 1) sc s t (.unreachable msg) = .error (unreachableFault msg) := rfl

/-- THE FAULT IS NO FAILURE FOR DEPTH: its text starts with `f`, each failure for depth with
`d` (`deep_front`). -/
theorem unreachable_not_depth (msg : String) : unreachableFault msg ∉ deepMsgs := by
  intro h
  have hd : (unreachableFault msg).data.head? = some 'd' := by
    simp only [deepMsgs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h <;> rw [h] <;> rfl
  have e1 : (unreachableFault msg).data =
      'f' :: ("ault: reached unreachable: ".data ++ msg.data) := by
    show ("fault: reached unreachable: " ++ msg).data = _
    rw [String.data_append]
    rfl
  rw [e1] at hd
  simp at hd

/-- THE VERDICT OF THE FAULT IS A REFUSAL WITH A REASON, never the verdict `depth`. -/
theorem unreachable_refusal (msg : String) :
    ∃ r, refusal (unreachableFault msg) = .refused r := by
  unfold refusal
  split
  · rename_i h
    exact absurd (by simpa using h) (unreachable_not_depth msg)
  · exact ⟨_, rfl⟩

/-! ## Not reached -/

/-- THE RIGHT SIDE OF `&&` IS NOT READ WHEN THE LEFT SIDE IS FALSE: any term there, an
`unreachable` too, gives one value. -/
theorem and_skips (o : Order) (D : Decls) (n : Nat) (sc : Scope) (s t : St) (a b b' : Term)
    (h : eval o D n sc s t a = .ok (.bool false)) :
    eval o D (n + 1) sc s t (.bin .and a b) = eval o D (n + 1) sc s t (.bin .and a b') := by
  simp only [eval, h]
  rfl

/-- THE RIGHT SIDE OF `||` IS NOT READ WHEN THE LEFT SIDE IS TRUE. -/
theorem or_skips (o : Order) (D : Decls) (n : Nat) (sc : Scope) (s t : St) (a b b' : Term)
    (h : eval o D n sc s t a = .ok (.bool true)) :
    eval o D (n + 1) sc s t (.bin .or a b) = eval o D (n + 1) sc s t (.bin .or a b') := by
  simp only [eval, h]
  rfl

/-- THE RIGHT SIDE OF `=>` IS NOT READ WHEN THE LEFT SIDE IS FALSE. -/
theorem imp_skips (o : Order) (D : Decls) (n : Nat) (sc : Scope) (s t : St) (a b b' : Term)
    (h : eval o D n sc s t a = .ok (.bool false)) :
    eval o D (n + 1) sc s t (.bin .imp a b) = eval o D (n + 1) sc s t (.bin .imp a b') := by
  simp only [eval, h]
  rfl

/-- THE `else` ARM IS NOT READ WHEN THE CONDITION IS TRUE. -/
theorem ite_then (o : Order) (D : Decls) (n : Nat) (sc : Scope) (s t : St) (c a b b' : Term)
    (h : eval o D n sc s t c = .ok (.bool true)) :
    eval o D (n + 1) sc s t (.ite c a b) = eval o D (n + 1) sc s t (.ite c a b') := by
  simp only [eval, h]
  rfl

/-- THE `then` ARM IS NOT READ WHEN THE CONDITION IS FALSE. -/
theorem ite_else (o : Order) (D : Decls) (n : Nat) (sc : Scope) (s t : St) (c a a' b : Term)
    (h : eval o D n sc s t c = .ok (.bool false)) :
    eval o D (n + 1) sc s t (.ite c a b) = eval o D (n + 1) sc s t (.ite c a' b) := by
  simp only [eval, h]
  rfl

/-! ## The place -/

/-- THE TERM TAKES THE TYPE OF ITS PLACE, FIRST PART: at a place that is read first (the left
operand of each operator, the operand of `!` and of unary `-`, the condition of an `if`, the
value of a `let`, the low bound of a range, the first item of a set, the domain of a
quantifier) the value is its fault, and no fault of a wrong type comes first. Owner,
2026-11-13 (verdict V7). -/
theorem at_place_first (o : Order) (D : Decls) (n : Nat) (sc : Scope) (s t : St)
    (msg : String) (a b : Term) (x : String) (all : Bool) (op1 : Op1) (op : Op2) :
    eval o D (n + 2) sc s t (.bin op (.unreachable msg) b) = .error (unreachableFault msg) ∧
    eval o D (n + 2) sc s t (.un op1 (.unreachable msg)) = .error (unreachableFault msg) ∧
    eval o D (n + 2) sc s t (.ite (.unreachable msg) a b) = .error (unreachableFault msg) ∧
    eval o D (n + 2) sc s t (.letE x (.unreachable msg) b) = .error (unreachableFault msg) ∧
    eval o D (n + 2) sc s t (.range (.unreachable msg) b) = .error (unreachableFault msg) ∧
    eval o D (n + 2) sc s t (.setCons (.unreachable msg) b) = .error (unreachableFault msg) ∧
    eval o D (n + 2) sc s t (.quant all x (.unreachable msg) b) =
      .error (unreachableFault msg) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases op <;> rfl

/-- THE TERM TAKES THE TYPE OF ITS PLACE, SECOND PART: at a place that is read after a part
with a value (the right operand of an arithmetic operator, of a comparison, of `in`; the
right side of `&&` and `=>` after True and of `||` after False; the arm of an `if` that the
condition takes) the value is its fault, and no fault of a wrong type comes first. Owner,
2026-11-13 (verdict V7). -/
theorem at_place_after (o : Order) (D : Decls) (n : Nat) (sc : Scope) (s t : St)
    (msg : String) (a b : Term) (op : Op2) (v : Val)
    (ha : eval o D (n + 1) sc s t a = .ok v) :
    (op ≠ .and → op ≠ .or → op ≠ .imp →
      eval o D (n + 2) sc s t (.bin op a (.unreachable msg)) = .error (unreachableFault msg)) ∧
    (v = .bool true →
      eval o D (n + 2) sc s t (.bin .and a (.unreachable msg)) = .error (unreachableFault msg)) ∧
    (v = .bool false →
      eval o D (n + 2) sc s t (.bin .or a (.unreachable msg)) = .error (unreachableFault msg)) ∧
    (v = .bool true →
      eval o D (n + 2) sc s t (.bin .imp a (.unreachable msg)) = .error (unreachableFault msg)) ∧
    (v = .bool true →
      eval o D (n + 2) sc s t (.ite a (.unreachable msg) b) = .error (unreachableFault msg)) ∧
    (v = .bool false →
      eval o D (n + 2) sc s t (.ite a b (.unreachable msg)) = .error (unreachableFault msg)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2 h3
    have e : eval o D (n + 2) sc s t (.bin op a (.unreachable msg)) =
        (eval o D (n + 1) sc s t a >>= fun x =>
          eval o D (n + 1) sc s t (.unreachable msg) >>= fun y => op2 op x y) := by
      cases op <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl
    rw [e, ha]
    rfl
  · intro hv
    subst hv
    have e : eval o D (n + 2) sc s t (.bin .and a (.unreachable msg)) =
        ((eval o D (n + 1) sc s t a >>= asBool) >>= fun x =>
          if x then (eval o D (n + 1) sc s t (.unreachable msg) >>= asBool) >>= fun y =>
            pure (.bool y)
          else pure (.bool false)) := rfl
    rw [e, ha]
    rfl
  · intro hv
    subst hv
    have e : eval o D (n + 2) sc s t (.bin .or a (.unreachable msg)) =
        ((eval o D (n + 1) sc s t a >>= asBool) >>= fun x =>
          if x then pure (.bool true)
          else (eval o D (n + 1) sc s t (.unreachable msg) >>= asBool) >>= fun y =>
            pure (.bool y)) := rfl
    rw [e, ha]
    rfl
  · intro hv
    subst hv
    have e : eval o D (n + 2) sc s t (.bin .imp a (.unreachable msg)) =
        ((eval o D (n + 1) sc s t a >>= asBool) >>= fun x =>
          if x then (eval o D (n + 1) sc s t (.unreachable msg) >>= asBool) >>= fun y =>
            pure (.bool y)
          else pure (.bool true)) := rfl
    rw [e, ha]
    rfl
  · intro hv
    subst hv
    have e : eval o D (n + 2) sc s t (.ite a (.unreachable msg) b) =
        ((eval o D (n + 1) sc s t a >>= asBool) >>= fun x =>
          if x then eval o D (n + 1) sc s t (.unreachable msg)
          else eval o D (n + 1) sc s t b) := rfl
    rw [e, ha]
    rfl
  · intro hv
    subst hv
    have e : eval o D (n + 2) sc s t (.ite a b (.unreachable msg)) =
        ((eval o D (n + 1) sc s t a >>= asBool) >>= fun x =>
          if x then eval o D (n + 1) sc s t b
          else eval o D (n + 1) sc s t (.unreachable msg)) := rfl
    rw [e, ha]
    rfl

/-! ## The jobs -/

/-- AN INVARIANT WHOSE READING REACHES THE TERM: when the table of a state invariant fails
with the fault (a state reached `unreachable("text")`), the verdict of its job is the
refusal of that fault, `refused(fault: reached unreachable: text)`; with no fault of depth. -/
theorem inv_fault (m : Model) (goalStep : Bool) (rf rfg : RF) (msg : String)
    (h : stateTable m rf = .error (unreachableFault msg)) :
    verdictOf m .invariant false goalStep rf rfg = refusal (unreachableFault msg) := by
  simp only [verdictOf, h]
  rfl

/-- A REACH WHOSE READING REACHES THE TERM: the same for a `reach`. -/
theorem reach_fault (m : Model) (goalStep : Bool) (rf rfg : RF) (msg : String)
    (h : stateTable m rf = .error (unreachableFault msg)) :
    verdictOf m .reach false goalStep rf rfg = refusal (unreachableFault msg) := by
  simp only [verdictOf, h]
  rfl

/-- THE INITIAL STATE REACHES THE TERM: when the initial state of a project fails with the
fault (`init { n = unreachable("text") }`), the model and the whole run are that fault: no
job is decided. -/
theorem init_fault (p : Project) (budget : Nat) (lay : Layout) (msg : String)
    (h1 : projectRefusals p = []) (h2 : layoutOf p = .ok lay)
    (h3 : initState { proj := p, lay := lay } = .error (unreachableFault msg)) :
    checkModel p budget = .error (unreachableFault msg) ∧
      check p budget = .error (unreachableFault msg) := by
  have hm : checkModel p budget = .error (unreachableFault msg) := by
    simp only [checkModel, h1, h2, bind, Except.bind, pure, Except.pure]
    rw [h3]
  refine ⟨hm, ?_⟩
  simp only [check, hm]
  rfl

end Talia.Ref
