import Facts

set_option linter.unusedSimpArgs false
set_option autoImplicit false

/-!
# R7, R9, R15, R6, R14, R1

- R7 (passes/simplify/rules.rs:5-25, 91-108): `CASE g -> TRUE [] OTHER -> FALSE` is `g`.
- R9 (passes/simplify/lets.rs): a `LET` value that is a name or a literal, that has no use, or
  that has one use.
- R15 (passes/simplify/rules.rs:171-214, rewrite.rs:158-171): `Len(SubSeq(s, 1, n)) > 0` is
  `n > 0`.
- R6 (strict_args.rs:113-125, 139-162): the force `{c} # {}` in place of `c = c`.
- R14 (sharing/above_binders.rs): a value below a binder that does not read it moves to a `LET`
  above the binder.
- R1 (passes/inline_args.rs): a call becomes the body of the operator with the argument in place
  of the parameter.

The model evaluates a `LET` value and an operator argument at each read (`thunk`), with the state
of the read. TLC keeps the value of a `LazyValue` after the first read where the context allows
(LazyValue.java). The model does not include that cache: as noted in `Semantics.lean`, a cached
map can have different laziness. The rules here do not prove the cache correspondence.
-/

namespace Emitter

/-! ## R7 -/

/-- A form that gives a Boolean or fails (`is_comparison`, rules.rs:6-25). -/
def isComparison : Expr → Bool
  | .eq _ _ | .ne _ _ | .lt _ _ | .gt _ _ | .le _ _ | .ge _ _ | .mem _ _ | .notMem _ _
  | .subseteq _ _ | .not _ | .all _ _ _ | .ex _ _ _ | .lit (.bool _) => true
  | _ => false

theorem boolV_ok {r : Except Failure Bool} {v : Value} (h : boolV r = .ok v) : ∃ b, v = .bool b := by
  cases r with
  | error f => simp [boolV, andThen] at h
  | ok b => simp [boolV, andThen] at h; exact ⟨b, h.symm⟩

theorem intOp_ok_bool {a b : Result} {k : Int → Int → Result} {v : Value}
    (hk : ∀ m n w, k m n = .ok w → ∃ t, w = .bool t) (h : intOp a b k = .ok v) :
    ∃ t, v = .bool t := by
  simp only [intOp] at h
  obtain ⟨x, _, h⟩ := andThen_ok_inv h
  obtain ⟨y, _, h⟩ := andThen_ok_inv h
  cases x <;> cases y <;> simp at h
  exact hk _ _ _ h

/-- A comparison gives a Boolean when it gives a value. -/
theorem comparison_bool (env : Env) (g : Expr) (hg : isComparison g = true) (v : Value)
    (h : eval env g = .ok v) : ∃ b, v = .bool b := by
  cases g with
  | eq a b | ne a b | mem a b | notMem a b | subseteq a b =>
    simp only [eval] at h
    obtain ⟨x, _, h⟩ := andThen_ok_inv h
    obtain ⟨y, _, h⟩ := andThen_ok_inv h
    exact boolV_ok h
  | lt a b | gt a b | le a b | ge a b =>
    simp only [eval] at h
    exact intOp_ok_bool (fun m n w hw => ⟨_, by simpa using hw.symm⟩) h
  | not a => simp only [eval] at h; exact boolV_ok h
  | all x s p | ex x s p =>
    simp only [eval] at h
    obtain ⟨t, _, h⟩ := andThen_ok_inv h
    obtain ⟨xs, _, h⟩ := andThen_ok_inv h
    exact boolV_ok h
  | lit w =>
    cases w with
    | bool b => simp [eval] at h; exact ⟨b, h.symm⟩
    | _ => simp [isComparison] at hg
  | _ => simp [isComparison] at hg

/-- R7: `CASE g -> TRUE [] OTHER -> FALSE` is `g` when `g` is a comparison. -/
theorem rule_R7 (env : Env) (g : Expr) (hg : isComparison g = true) :
    eval env (.case g (.lit (.bool true)) (.other (.lit (.bool false)))) = eval env g := by
  cases h : eval env g with
  | error f => simp [eval, h, asBool, andThen]
  | ok v =>
    obtain ⟨b, rfl⟩ := comparison_bool env g hg v h
    cases b <;> simp [eval, h, asBool, andThen]

/-- R7, the other form (rules.rs:102-108): `CASE g -> FALSE [] OTHER -> TRUE` is `~g`. -/
theorem rule_R7_not (env : Env) (g : Expr) (hg : isComparison g = true) :
    eval env (.case g (.lit (.bool false)) (.other (.lit (.bool true)))) = eval env (.not g) := by
  cases h : eval env g with
  | error f => simp [eval, h, asBool, andThen, boolV]
  | ok v =>
    obtain ⟨b, rfl⟩ := comparison_bool env g hg v h
    cases b <;> simp [eval, h, asBool, andThen, boolV]

/-! ## R9 -/

/-- R9: a `LET` value put in place of its name (`substitute_tla`, lets.rs:24-28, 45-62). The
Rust names are unique symbols, so no binder of `e` captures a name of `z`. -/
theorem rule_R9 (env : Env) (y : String) (z e : Expr) (hcap : ∀ x ∈ e.binders, x ∉ z.fv) :
    eval env (.letIn y z e) = eval env (substE y z e) := by
  rw [eval_subst y z e env hcap]
  rfl

/-- R9: a `LET` value with no use goes (lets.rs:41-44). -/
theorem rule_R9_unused (env : Env) (y : String) (z e : Expr) (hy : y ∉ e.fv) :
    eval env (.letIn y z e) = eval env e := by
  simp only [eval]
  exact eval_push_fresh e env y _ hy

/-- R9: `LET y == e IN y` is `e`. -/
theorem rule_R9_self (env : Env) (y : String) (e : Expr) :
    eval env (.letIn y e (.var y)) = eval env e := by
  simp [eval, lookupVar, Env.push, find?, Binding.force, env_at_self]

/-! ## R14 -/

/-- R14: `B(e)`, a binder form whose places of `y` hold `e`, is
`LET y == e IN B(y)`, when no binder of `B` is a name of `e` (`e` does not read `x` or a name
bound below). This covers `\A`, `\E`, a filter and a map. -/
theorem rule_R14 (env : Env) (y : String) (e B : Expr) (hcap : ∀ x ∈ B.binders, x ∉ e.fv) :
    eval env (substE y e B) = eval env (.letIn y e B) :=
  (rule_R9 env y e B hcap).symm

/-! ## R1 -/

/-- The operator `f` of the module is `f(p) == b`: its body sees the parameter and the names of
the module (`defOp`). -/
def DefinedAs (env : Env) (f p : String) (b : Expr) : Prop :=
  ∃ op, find? f env.ops = some op ∧
    ∀ bs c k, op bs c k = eval { env with locals := [p].zip bs, ctx := c, keepLazy := k } b

/-- The side condition of R1 that the model needs. A free name of `b` is not a binder of the
caller, and no binder of `b` captures a name of `a`: the Rust names are unique symbols. -/
def R1Side (env : Env) (p : String) (a b : Expr) : Prop :=
  (∀ z ∈ b.fv, z ≠ p → find? z env.locals = none) ∧ ∀ y ∈ b.binders, y ∉ a.fv

/-- R1: `f(a)` is `b[p := a]`. -/
theorem rule_R1 (env : Env) (f p : String) (a b : Expr) (hdef : DefinedAs env f p b)
    (h : R1Side env p a b) : eval env (.call f a) = eval env (substE p a b) := by
  obtain ⟨op, hf, hop⟩ := hdef
  rw [eval_subst p a b env h.2]
  simp only [eval, hf, hop]
  apply eval_agree'
  · rfl
  · rfl
  · rfl
  · rfl
  · intro z hz
    by_cases hzp : z = p
    · subst hzp
      simp [lookupB, Env.push, find?, thunk]
    · simp only [lookupB, Env.push, List.zip_cons_cons, List.zip_nil_right, find?, if_neg hzp,
        h.1 z hz hzp]

/-! ## R6 -/

/-- R6 (strict_args.rs:113-125): when TLC equality of the value of `c` with itself is `TRUE`,
the force `{c} # {}` and the force `c = c` give the same result. The Rust uses `{c} # {}` when
the type of `c` is a scalar, a tuple or a record of such types (`fully_evaluated`). -/
theorem rule_R6 (env : Env) (c r d : Expr)
    (hrefl : ∀ v, eval env c = .ok v → veq v v = .ok true) :
    eval env (.ite (.ne (.setCons c .setNil) .setNil) r d) = eval env (.ite (.eq c c) r d) := by
  cases h : eval env c with
  | error f => simp [eval, h, asBool, andThen, boolV]
  | ok v =>
    have hv := hrefl v h
    simp [eval, h, hv, asBool, andThen, boolV, veq, cmpElems, inclAll, anyF]

theorem veq_refl_int (n : Int) : veq (.int n) (.int n) = .ok true := by simp [veq, veqInt]
theorem veq_refl_bool (b : Bool) : veq (.bool b) (.bool b) = .ok true := by simp [veq]
theorem veq_refl_str (s : String) : veq (.str s) (.str s) = .ok true := by simp [veq]

/-! ## R15 -/

/-- The entries of `<<x1, ..., xn>>` from key `k + 1`. -/
def seqEntries : Nat → List Value → List (Value × Value)
  | _, [] => []
  | k, x :: xs => (.int ((k + 1 : Nat) : Int), x) :: seqEntries (k + 1) xs

theorem seqEntries_length (k : Nat) (xs : List Value) : (seqEntries k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [seqEntries, ih]

theorem seqOf_entries (xs : List Value) :
    seqOf xs = .fn ((seqEntries 0 xs).map fun p => (p.1, .ok p.2)) := by
  have key : ∀ (k : Nat) (ys : List Value),
      ((List.range' k ys.length).zip ys).map
          (fun p => ((Value.int ((p.1 + 1 : Nat) : Int)), (Except.ok p.2 : Result))) =
        (seqEntries k ys).map fun p => (p.1, .ok p.2) := by
    intro k ys
    induction ys generalizing k with
    | nil => simp [seqEntries]
    | cons y ys ih =>
      simp only [List.length_cons, List.range', List.zip_cons_cons, List.map_cons, seqEntries]
      rw [ih (k + 1)]
  simp only [seqOf, List.range_eq_range']
  rw [key 0 xs]

theorem forceAll_okMap (es : List (Value × Value)) :
    forceAll (es.map fun p => (p.1, .ok p.2)) = .ok es := by
  induction es with
  | nil => rfl
  | cons p es ih => simp [forceAll, ih, andThen]

theorem seqEntries_find (xs : List Value) : ∀ (k i : Nat) (hi : i < xs.length),
    (seqEntries k xs).find? (keyIs (k + i + 1)) = some (.int ((k + i + 1 : Nat) : Int), xs[i]) := by
  induction xs with
  | nil => intro k i hi; simp at hi
  | cons x xs ih =>
    intro k i hi
    cases i with
    | zero => simp [seqEntries, keyIs]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hb : keyIs (k + (i + 1) + 1) (.int ((k + 1 : Nat) : Int), x) = false := by
        simp [keyIs]; omega
      have e : k + 1 + i + 1 = k + (i + 1) + 1 := by omega
      have := ih (k + 1) i hi'
      rw [e] at this
      simp only [seqEntries, List.find?_cons, hb, List.getElem_cons_succ]
      exact this

theorem seqValues_entries (xs : List Value) : ∀ m, m ≤ xs.length →
    seqValues (seqEntries 0 xs) m = some (xs.take m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hlt : m < xs.length := by omega
    have hf := seqEntries_find xs 0 m hlt
    simp only [Nat.zero_add] at hf
    simp only [seqValues, ih (by omega), hf, List.take_succ, List.getElem?_eq_getElem hlt,
      Option.toList_some]

theorem asSeq_seqOf (xs : List Value) : asSeq (seqOf xs) = .ok xs := by
  rw [seqOf_entries]
  simp only [asSeq, forceAll_okMap, andThen_ok, seqEntries_length,
    seqValues_entries xs xs.length (Nat.le_refl _), List.take_length]

/-- `n` in R15: `IF a > Len(s) THEN Len(s) ELSE a`. -/
def sliceStop (s : String) (a : Expr) : Expr := .ite (.gt a (.len (.var s))) (.len (.var s)) a

/-- R15: `Len(SubSeq(s, 1, n)) > 0` is `n > 0`, where `s` gives a value. -/
theorem rule_R15 (env : Env) (s : String) (a : Expr) (sv : Value)
    (hs : eval env (.var s) = .ok sv) :
    eval env (.gt (.len (.subseq (.var s) (.lit (.int 1)) (sliceStop s a))) (.lit (.int 0))) =
      eval env (.gt (sliceStop s a) (.lit (.int 0))) := by
  have hs' : lookupVar env s = .ok sv := by simpa [eval] using hs
  cases hn : eval env (sliceStop s a) with
  | error f => simp [eval, hs', hn, andThen, intOp]
  | ok nv =>
    cases ha : eval env a with
    | error f => simp [sliceStop, eval, ha, intOp, andThen, asBool] at hn
    | ok av =>
      cases hq : asSeq sv with
      | error f => simp [sliceStop, eval, ha, hs', hq, intOp, andThen, asBool] at hn
      | ok vs =>
        cases av with
        | int A =>
          have hN : eval env (sliceStop s a) =
              .ok (.int (if A > vs.length then (vs.length : Int) else A)) := by
            by_cases hA : A > (vs.length : Int)
            · simp [sliceStop, eval, ha, hs', hq, intOp, andThen, asBool, hA]
            · simp [sliceStop, eval, ha, hs', hq, intOp, andThen, asBool, hA]
          have hle : (if A > vs.length then (vs.length : Int) else A) ≤ vs.length := by
            split <;> omega
          generalize hNv : (if A > vs.length then (vs.length : Int) else A) = N at hN hle
          rw [hn] at hN
          cases hN
          simp only [eval, hs', hn, andThen_ok, hq, intOp]
          by_cases h1 : (1 : Int) > N
          · simp only [h1, if_true, asSeq, forceAll, andThen_ok]
            (try simp [seqValues])
            omega
          · have hL : ¬ ((1 : Int) < 1 ∨ (1 : Int) > vs.length) := by omega
            have hR : ¬ (N < 1 ∨ N > (vs.length : Int)) := by omega
            simp only [h1, if_false, hL, hR, asSeq_seqOf, andThen_ok, List.length_take,
              List.drop_zero]
            clear hNv
            have hm : min (N - 1 + 1).toNat vs.length = N.toNat := by
              have : N - 1 + 1 = N := by omega
              rw [this]
              have : N.toNat ≤ vs.length := by omega
              exact Nat.min_eq_left this
            have hR' : ¬ (False ∨ N > (vs.length : Int)) := by
              intro h
              rcases h with h | h
              · exact h
              · exact absurd hle (Int.not_le.mpr h)
            have h10 : Int.toNat 1 - 1 = 0 := rfl
            simp only [hR', if_false, h10, List.drop_zero, andThen_ok, asSeq_seqOf, List.length_take,
              hm]
            have hpos : (N.toNat : Int) = N := Int.toNat_of_nonneg (by omega)
            simp only [hpos]
        | _ => simp [sliceStop, eval, ha, hs', hq, intOp, andThen, asBool] at hn

/-- R15 when `s` fails: both sides fail. The failure can differ: the left reads `s` first, the
right reads `a` first. -/
theorem rule_R15_fail (env : Env) (s : String) (a : Expr) (f : Failure)
    (hs : eval env (.var s) = .error f) :
    eval env (.gt (.len (.subseq (.var s) (.lit (.int 1)) (sliceStop s a))) (.lit (.int 0))) =
        .error f ∧
      ∃ g, eval env (.gt (sliceStop s a) (.lit (.int 0))) = .error g := by
  have hs' : lookupVar env s = .error f := by simpa [eval] using hs
  refine ⟨by simp [eval, hs', andThen, intOp], ?_⟩
  cases ha : eval env a with
  | error g => exact ⟨g, by simp [sliceStop, eval, ha, andThen, intOp, asBool]⟩
  | ok av => exact ⟨f, by simp [sliceStop, eval, ha, hs', andThen, intOp, asBool]⟩

end Emitter
