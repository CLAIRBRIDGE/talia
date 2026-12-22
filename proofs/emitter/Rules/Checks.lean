import Lemmas

set_option linter.unusedSimpArgs false
set_option autoImplicit false

/-!
# Check removal: R12, R13, `TaliaTypeOK`, the subset rule, the fixed-key rules

Each rule removes a runtime check (`Assert`) that cannot fail.
`rule_R12` is the general form: the check goes when the checked value is in the range and the
check fails exactly when the value fails. The lemmas after it prove that side condition for
each bullet of the `range-proof` rule. `rule_R13`, `typeOK_range_holds`, `rule_subset_*` and
`rule_fixed_key_read` are the other rules of check removal.

A range here has value bounds (`Shape.range lo hi`). The Rust bounds are constant expressions, so the model and the Rust differ here.
-/

namespace Emitter

/-! ## Range predicates (src/backend/lower/refinements/predicates.rs) -/

/-- The range of a refinement, with value bounds: `lo..hi`, a set of such integers, or a map
whose values are such integers. Deeper shapes are not modelled. -/
inductive Shape where
  | range (lo hi : Int)
  | setOf (b : String) (lo hi : Int)
  | mapOf (b : String) (lo hi : Int)

/-- `low <= v /\ v <= high` (predicates.rs:15-21). -/
def rangeExpr (lo hi : Int) (v : Expr) : Expr :=
  .and (.le (.lit (.int lo)) v) (.le v (.lit (.int hi)))

/-- `range_predicate` (predicates.rs:15-39, 94-169): a set reads each element, a map each value
by its key. -/
def rangePred : Shape → Expr → Expr
  | .range lo hi, v => rangeExpr lo hi v
  | .setOf b lo hi, v => .all b v (rangeExpr lo hi (.var b))
  | .mapOf b lo hi, v => .all b (.domain v) (rangeExpr lo hi (.apply v (.var b)))

/-- An integer in `lo..hi`. -/
def IntIn (lo hi : Int) (x : Value) : Prop := ∃ n, x = .int n ∧ lo ≤ n ∧ n ≤ hi

/-- The value that the range predicate accepts. -/
def InRange (ord : String → Nat) : Shape → Value → Prop
  | .range lo hi, x => IntIn lo hi x
  | .setOf _ lo hi, x => ∃ xs, enumOf ord x = .ok xs ∧ ∀ y ∈ xs, IntIn lo hi y
  | .mapOf _ lo hi, x => ∃ es, x = .fn es ∧ ∀ p ∈ es, ∃ y, p.2 = .ok y ∧ IntIn lo hi y

/-- The checked value of `checked_value` (refinements/checks.rs:60-81). -/
def checked (P v d : Expr) (m : String) : Expr := .ite (.assert P m) v d

/-- `range-proof`: "A check goes when the value is in the range and the
check forces nothing that can fail." The check gives `TRUE` when the value has one, and it fails
with the failure of the value when the value fails. -/
def R12Side (env : Env) (P v : Expr) : Prop :=
  (∀ x, eval env v = .ok x → eval env P = .ok (.bool true)) ∧
  (∀ f, eval env v = .error f → eval env P = .error f)

/-- R12: `IF Assert(range(v)) THEN v ELSE d` is `v`. -/
theorem rule_R12 (env : Env) (P v d : Expr) (m : String) (h : R12Side env P v) :
    eval env (checked P v d m) = eval env v := by
  unfold checked
  cases hv : eval env v with
  | error f => simp [eval, h.2 f hv, asBool, andThen]
  | ok x => simp [eval, h.1 x hv, asBool, andThen, hv]

/-! ### The range predicate on a value -/

theorem eval_range (env : Env) (lo hi : Int) (v : Expr) (n : Int) (hv : eval env v = .ok (.int n)) :
    eval env (rangePred (.range lo hi) v) = .ok (.bool (decide (lo ≤ n) && decide (n ≤ hi))) := by
  simp only [rangePred, rangeExpr, eval, hv, intOp, andThen, asBool, boolV]
  cases decide (lo ≤ n) <;> rfl

theorem eval_rangeExpr (env : Env) (lo hi : Int) (v : Expr) (n : Int) (hv : eval env v = .ok (.int n)) :
    eval env (rangeExpr lo hi v) = .ok (.bool (decide (lo ≤ n) && decide (n ≤ hi))) :=
  eval_range env lo hi v n hv

theorem eval_range_true (env : Env) (lo hi : Int) (v : Expr) (x : Value) (hv : eval env v = .ok x)
    (hx : IntIn lo hi x) : eval env (rangePred (.range lo hi) v) = .ok (.bool true) := by
  obtain ⟨n, rfl, h1, h2⟩ := hx
  rw [eval_range env lo hi v n hv]
  simp [h1, h2]

theorem eval_range_sound (env : Env) (lo hi : Int) (v : Expr)
    (h : eval env (rangePred (.range lo hi) v) = .ok (.bool true)) :
    ∃ x, eval env v = .ok x ∧ IntIn lo hi x := by
  cases hv : eval env v with
  | error f => simp [rangePred, rangeExpr, eval, hv, intOp, andThen, asBool, boolV] at h
  | ok x =>
    refine ⟨x, rfl, ?_⟩
    cases x with
    | int n =>
      rw [eval_range env lo hi v n hv] at h
      simp at h
      exact ⟨n, rfl, h.1, h.2⟩
    | _ => simp [rangePred, rangeExpr, eval, hv, intOp, andThen, asBool, boolV] at h

theorem eval_range_strict (env : Env) (lo hi : Int) (v : Expr) (f : Failure)
    (hv : eval env v = .error f) : eval env (rangePred (.range lo hi) v) = .error f := by
  simp [rangePred, rangeExpr, eval, hv, intOp, andThen, asBool, boolV]

/-- A range check on a value of `lo..hi`: the side condition of R12 holds. -/
theorem r12_range (env : Env) (lo hi : Int) (v : Expr)
    (hin : ∀ x, eval env v = .ok x → IntIn lo hi x) :
    R12Side env (rangePred (.range lo hi) v) v :=
  ⟨fun x hx => eval_range_true env lo hi v x hx (hin x hx),
   fun f hf => eval_range_strict env lo hi v f hf⟩

/-- A narrower range is inside a wider one: the refinement test of `refines`. -/
theorem intIn_widen {lo hi lo' hi' : Int} (x : Value) (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
    (hx : IntIn lo hi x) : IntIn lo' hi' x := by
  obtain ⟨n, rfl, a, b⟩ := hx
  exact ⟨n, rfl, Int.le_trans h1 a, Int.le_trans b h2⟩

/-! ### The bullets of `range-proof`

Each bullet gives `IntIn lo hi` for the value; `r12_range` then gives the side condition. -/

/-- "a binder whose every domain is inside the range": a binder bound to an element of its
domain, when each element of the domain is in the range. -/
theorem bullet_binder (env : Env) (b : String) (y : Value) (lo hi : Int) (xs : List Value)
    (hy : y ∈ xs) (hxs : ∀ z ∈ xs, IntIn lo hi z) :
    ∀ x, eval (env.push b (.val y)) (.var b) = .ok x → IntIn lo hi x := by
  intro x hx
  simp [eval, lookupVar, Env.push, find?, Binding.force] at hx
  subst hx; exact hxs y hy

/-- "an integer with known bounds": an interval `a..c` inside the range has its elements there. -/
theorem bullet_interval (lo hi a c : Int) (h1 : lo ≤ a) (h2 : c ≤ hi) :
    ∀ z ∈ intervalElems a c, IntIn lo hi z := by
  intro z hz
  unfold intervalElems at hz
  suffices ∀ (k : Nat) (s : Int), a ≤ s → ((k : Int) + s ≤ c + 1 ∨ k = 0) →
      ∀ z ∈ intsFrom s k, IntIn lo hi z by
    have hm : (((c - a + 1).toNat : Nat) : Int) = max (c - a + 1) 0 := Int.toNat_eq_max _
    exact this _ a (Int.le_refl a) (by omega) z hz
  intro k
  induction k with
  | zero => intro s _ _ z hz; simp [intsFrom] at hz
  | succ k ih =>
    intro s hs hk z hz
    simp only [intsFrom, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨s, rfl, by omega, by omega⟩
    · exact ih (s + 1) (by omega) (by omega) z hz

/-- "an `if`": both branches in the range. -/
theorem bullet_ite (env : Env) (c a b : Expr) (lo hi : Int)
    (ha : ∀ x, eval env a = .ok x → IntIn lo hi x) (hb : ∀ x, eval env b = .ok x → IntIn lo hi x) :
    ∀ x, eval env (.ite c a b) = .ok x → IntIn lo hi x := by
  intro x hx
  simp only [eval] at hx
  cases hc : asBool (eval env c) with
  | error f => rw [hc] at hx; simp [andThen] at hx
  | ok t =>
    rw [hc] at hx
    cases t
    · exact hb x (by simpa [andThen] using hx)
    · exact ha x (by simpa [andThen] using hx)

/-- "a model parameter with its assumption": TLC checks each `ASSUME` before the search, so a
constant whose range assumption held is in the range in every state. The constant is a global
value. -/
theorem bullet_parameter (env : Env) (c : String) (lo hi : Int) (x : Value)
    (hl : find? c env.locals = none) (hg : find? c env.globals = some (.val x))
    (hassume : IntIn lo hi x) :
    ∀ y, eval env (.var c) = .ok y → IntIn lo hi y := by
  intro y hy
  simp [eval, lookupVar, hl, hg, Binding.force] at hy
  subst hy; exact hassume

/-- "a field of a record: each constructor checks it": a record whose field holds a checked
value has that field in the range. -/
theorem bullet_record_field (env : Env) (f : String) (e d rest : Expr) (m : String)
    (lo hi : Int) (es : List (Value × Except Failure Value))
    (hrest : eval env rest = .ok (.fn es)) :
    ∀ x, eval env (.field (.recCons f (checked (rangePred (.range lo hi) e) e d m) rest) f) = .ok x →
      IntIn lo hi x := by
  intro x hx
  simp only [eval] at hx
  cases hc : eval env (checked (rangePred (.range lo hi) e) e d m) with
  | error g => simp [hc, andThen] at hx
  | ok v =>
    simp [hc, hrest, andThen, fieldV, findBy, veq] at hx
    subst hx
    unfold checked at hc
    simp only [eval] at hc
    cases hp : eval env (rangePred (.range lo hi) e) with
    | error g => simp [hp, andThen, asBool] at hc
    | ok w =>
      cases w with
      | bool t =>
        cases t
        · simp [hp, andThen, asBool] at hc
        · obtain ⟨y, hy, hin⟩ := eval_range_sound env lo hi e hp
          simp [hp, andThen, asBool, hy] at hc
          subst hc; exact hin
      | _ => simp [hp, andThen, asBool] at hc

/-- "a function argument with all calls proved": the parameter of an operator is its lazy
argument, so it has the value of the argument at the call. -/
theorem bullet_argument (G env : Env) (p : String) (a : Expr) (lo hi : Int)
    (ha : ∀ x, eval env a = .ok x → IntIn lo hi x) (x : Value)
    (hx : eval { G with locals := [(p, thunk env a)], ctx := env.ctx, keepLazy := env.keepLazy }
      (.var p) = .ok x) : IntIn lo hi x := by
  simp [eval, lookupVar, find?, Binding.force, thunk] at hx
  exact ha x (by rw [← hx, env_at_self])

/-- "a map `{k in D |-> v}` only when `D` and `v` cannot fail": when the domain is reducible
and the control is not `KeepLazy`, TLC makes the map a table and each entry is in the range;
then the map passes its range check. -/
theorem bullet_map (env : Env) (k : String) (D v : Expr) (lo hi : Int) (dv : Value)
    (xs : List Value) (hD : eval env D = .ok dv) (hxs : enumOf env.ord dv = .ok xs)
    (hred : reducible dv = true) (hk : env.keepLazy = false)
    (hv : ∀ y ∈ xs, ∃ z, eval (env.push k (.val y)) v = .ok z ∧ IntIn lo hi z) :
    ∃ es, eval env (.fnCons k D v) = .ok (.fn es) ∧
      ∀ p ∈ es, ∃ y, p.2 = .ok y ∧ IntIn lo hi y := by
  have hforce : ∀ (ys : List Value), (∀ y ∈ ys, ∃ z, eval (env.push k (.val y)) v = .ok z ∧ IntIn lo hi z) →
      ∃ gs, forceAll (ys.map fun y => (y, eval (env.push k (.val y)) v)) = .ok gs ∧
        ∀ p ∈ gs, IntIn lo hi p.2 := by
    intro ys
    induction ys with
    | nil => intro _; exact ⟨[], rfl, by simp⟩
    | cons y ys ih =>
      intro h
      obtain ⟨z, hz, hin⟩ := h y (by simp)
      obtain ⟨gs, hgs, hall⟩ := ih (fun w hw => h w (by simp [hw]))
      refine ⟨(y, z) :: gs, ?_, ?_⟩
      · simp [forceAll, hz, hgs, andThen]
      · intro p hp
        simp at hp
        rcases hp with rfl | hp
        · exact hin
        · exact hall p hp
  obtain ⟨gs, hgs, hall⟩ := hforce xs hv
  refine ⟨gs.map fun p => (p.1, .ok p.2), ?_, ?_⟩
  · simp [eval, hD, hxs, hred, hk, hgs, andThen]
  · intro p hp
    simp at hp
    obtain ⟨a, b, hab, rfl⟩ := hp
    exact ⟨b, rfl, hall (a, b) hab⟩

/-! ## `TaliaTypeOK` on TLC (lower/module.rs:443-458) -/

/-- A specification: `Init` with the current state, `Next` with a pair of states. -/
structure Spec where
  init : Expr
  next : Expr

/-- The states that TLC reaches: `Init` and each step evaluate to `TRUE` (Limits, point 10). A
failure stops TLC, so a state after a failure is not reached. -/
inductive Reach (G : Env) (sp : Spec) : State → Prop
  | init (s : State) : eval (G.at ⟨s, none⟩ false) sp.init = .ok (.bool true) → Reach G sp s
  | step (s t : State) : Reach G sp s →
      eval (G.at ⟨s, some t⟩ false) sp.next = .ok (.bool true) → Reach G sp t

/-- `e` cannot be `TRUE` unless `Q` was asserted on its path: `Assert(Q)` is a conjunct, and
each disjunct, each `IF` branch, each `\E` body and each `LET` body asserts it. This is the
form of Talia's writes: `x' = e /\ Assert(range(x'))` (lower/actions.rs:208-257). -/
inductive Asserts (Q : Expr) : Expr → Prop
  | here (m : String) : Asserts Q (.assert Q m)
  | andL (a b : Expr) : Asserts Q a → Asserts Q (.and a b)
  | andR (a b : Expr) : Asserts Q b → Asserts Q (.and a b)
  | or (a b : Expr) : Asserts Q a → Asserts Q b → Asserts Q (.or a b)
  | ite (c a b : Expr) : Asserts Q a → Asserts Q b → Asserts Q (.ite c a b)
  | ex (x : String) (s p : Expr) : Asserts Q p → x ∉ Q.fv → Asserts Q (.ex x s p)
  | letIn (x : String) (e b : Expr) : Asserts Q b → x ∉ Q.fv → Asserts Q (.letIn x e b)

theorem asBool_ok_true {r : Result} (h : asBool r = .ok true) : r = .ok (.bool true) := by
  cases r with
  | error f => simp [asBool, andThen] at h
  | ok v => cases v with
    | bool b => cases b <;> simp_all [asBool, andThen]
    | _ => simp [asBool, andThen] at h

theorem and_true_left {env : Env} {a b : Expr} (h : eval env (.and a b) = .ok (.bool true)) :
    eval env a = .ok (.bool true) ∧ eval env b = .ok (.bool true) := by
  simp only [eval, boolV] at h
  cases ha : asBool (eval env a) with
  | error f => simp [ha, andThen] at h
  | ok x =>
    cases x
    · simp [ha, andThen] at h
    · refine ⟨asBool_ok_true ha, ?_⟩
      cases hb : asBool (eval env b) with
      | error f => simp [ha, hb, andThen] at h
      | ok y =>
        cases y
        · simp [ha, hb, andThen] at h
        · exact asBool_ok_true hb

theorem anyF_true {α : Type} {f : α → Except Failure Bool} {xs : List α}
    (h : anyF f xs = .ok true) : ∃ x ∈ xs, f x = .ok true := by
  induction xs with
  | nil => simp [anyF] at h
  | cons x xs ih =>
    simp only [anyF] at h
    cases hx : f x with
    | error e => simp [hx, andThen] at h
    | ok b =>
      cases b
      · obtain ⟨y, hy, hfy⟩ := ih (by simpa [hx, andThen] using h)
        exact ⟨y, by simp [hy], hfy⟩
      · exact ⟨x, by simp, hx⟩

theorem allF_true {α : Type} {f : α → Except Failure Bool} {xs : List α}
    (h : allF f xs = .ok true) : ∀ x ∈ xs, f x = .ok true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [allF] at h
    cases hx : f x with
    | error e => simp [hx, andThen] at h
    | ok b =>
      cases b
      · simp [hx, andThen] at h
      · intro y hy
        simp at hy
        rcases hy with rfl | hy
        · exact hx
        · exact ih (by simpa [hx, andThen] using h) y hy

/-- An expression that asserts `Q` gives `TRUE` only where `Q` gives `TRUE`. -/
theorem asserts_sound {Q e : Expr} (h : Asserts Q e) : ∀ (env : Env),
    eval env e = .ok (.bool true) → eval env Q = .ok (.bool true) := by
  induction h with
  | here m =>
    intro env he
    simp only [eval] at he
    cases hq : eval env Q with
    | error f => simp [hq, andThen] at he
    | ok v =>
      cases v with
      | bool b => cases b <;> simp_all [andThen]
      | _ => simp [hq, andThen] at he
  | andL a b _ ih => intro env he; exact ih env (and_true_left he).1
  | andR a b _ ih => intro env he; exact ih env (and_true_left he).2
  | or a b _ _ iha ihb =>
    intro env he
    simp only [eval, boolV] at he
    cases ha : asBool (eval env a) with
    | error f => simp [ha, andThen] at he
    | ok x =>
      cases x
      · apply ihb env
        cases hb : asBool (eval env b) with
        | error f => simp [ha, hb, andThen] at he
        | ok y => cases y <;> simp_all [andThen]; exact asBool_ok_true hb
      · exact iha env (asBool_ok_true ha)
  | ite c a b _ _ iha ihb =>
    intro env he
    simp only [eval] at he
    cases hc : asBool (eval env c) with
    | error f => simp [hc, andThen] at he
    | ok x =>
      cases x
      · exact ihb env (by simpa [hc, andThen] using he)
      · exact iha env (by simpa [hc, andThen] using he)
  | ex x s p _ hx ih =>
    intro env he
    simp only [eval] at he
    cases hs : eval env s with
    | error f => simp [hs, andThen] at he
    | ok sv =>
      cases hxs : enumOf env.ord sv with
      | error f => simp [hs, hxs, andThen] at he
      | ok xs =>
        simp only [hs, hxs, andThen, boolV] at he
        cases hany : anyF (fun v => asBool (eval (env.push x (.val v)) p)) xs with
        | error f => simp [hany, andThen] at he
        | ok t =>
          cases t
          · simp [hany, andThen] at he
          · obtain ⟨v, _, hv⟩ := anyF_true hany
            have := ih (env.push x (.val v)) (asBool_ok_true hv)
            rwa [eval_push_fresh Q env x _ hx] at this
  | letIn x e b _ hx ih =>
    intro env he
    simp only [eval] at he
    have := ih _ he
    rwa [eval_push_fresh Q env x _ hx] at this

/-- The range predicate of a state variable read in the next state is the range predicate of
the variable in that state. The variable is neither a local nor a global name. -/
theorem range_prime (G : Env) (x : String) (lo hi : Int) (s t : State) (k : Bool)
    (hl : find? x G.locals = none) (hg : find? x G.globals = none) :
    eval (G.at ⟨s, some t⟩ k) (rangePred (.range lo hi) (.prime x)) =
      eval (G.at ⟨t, none⟩ k) (rangePred (.range lo hi) (.var x)) := by
  simp [rangePred, rangeExpr, eval, lookupVar, Env.at, hl, hg]

/-- `TaliaTypeOK` on TLC: `Init` and each step assert the range of a state
variable when they write it, so the range holds in each reachable state. -/
theorem typeOK_range_holds (G : Env) (sp : Spec) (x : String) (lo hi : Int)
    (hl : find? x G.locals = none) (hg : find? x G.globals = none)
    (hinit : Asserts (rangePred (.range lo hi) (.var x)) sp.init)
    (hnext : Asserts (rangePred (.range lo hi) (.prime x)) sp.next) :
    ∀ s, Reach G sp s → eval (G.at ⟨s, none⟩ false) (rangePred (.range lo hi) (.var x)) =
      .ok (.bool true) := by
  intro s hs
  induction hs with
  | init s h => exact asserts_sound hinit _ h
  | step s t _ h _ =>
    have := asserts_sound hnext _ h
    rwa [range_prime G x lo hi s t false hl hg] at this

/-- `TaliaTypeOK` keeps its other conjuncts: a conjunct that holds can go from a conjunction of
Booleans. The definition becomes `TRUE` when no conjunct is left. -/
theorem typeOK_drop (env : Env) (I R : Expr) (hR : eval env R = .ok (.bool true))
    (hI : ∀ v, eval env I = .ok v → ∃ b, v = .bool b) :
    eval env (.and I R) = eval env I := by
  cases hi : eval env I with
  | error f => simp [eval, hi, asBool, andThen, boolV]
  | ok v =>
    obtain ⟨b, rfl⟩ := hI v hi
    cases b <;> simp [eval, hi, hR, asBool, andThen, boolV]

/-! ## R13: the written entries of a map (refinements/checks.rs:6-58) -/

/-! ## R13: the written entries of a map (refinements/checks.rs:6-58) -/

/-- Integer keys that differ: the keys of a Talia map with an integer key type. -/
def IntKeys (es : List (Value × Except Failure Value)) : Prop :=
  (∀ p ∈ es, ∃ n, p.1 = .int n) ∧ ∀ p ∈ es, ∀ q ∈ es, p.1 = q.1 → p = q

theorem findBy_intKey (es : List (Value × Except Failure Value)) (n : Int)
    (r : Except Failure Value) (hk : IntKeys es) (hmem : (.int n, r) ∈ es) :
    findBy (fun k' => veq k' (.int n)) es = .ok (some r) := by
  induction es with
  | nil => simp at hmem
  | cons p es ih =>
    obtain ⟨m, hm⟩ := hk.1 p (by simp)
    obtain ⟨k, rp⟩ := p
    simp only at hm; subst hm
    simp only [findBy, veq, veqInt, andThen]
    by_cases hmn : m = n
    · subst hmn
      have : ((Value.int m), rp) = (Value.int m, r) := hk.2 _ (by simp) _ (by simp [hmem]) rfl
      simp at this; subst this; simp
    · simp only [hmn, decide_false, Bool.false_eq_true, if_false]
      have hmem' : (Value.int n, r) ∈ es := by
        simp at hmem; rcases hmem with h | h
        · exact absurd h.1.symm (by simpa using hmn)
        · exact h
      exact ih ⟨fun q hq => hk.1 q (by simp [hq]),
        fun q hq q' hq' h => hk.2 q (by simp [hq]) q' (by simp [hq']) h⟩ hmem'

theorem findBy_intKey_none (es : List (Value × Except Failure Value)) (n : Int)
    (hk : ∀ p ∈ es, ∃ m, p.1 = .int m) (habs : ∀ p ∈ es, p.1 ≠ .int n) :
    findBy (fun k' => veq k' (.int n)) es = .ok none := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    obtain ⟨m, hm⟩ := hk p (by simp)
    obtain ⟨k, rp⟩ := p
    simp only at hm; subst hm
    have hmn : m ≠ n := fun h => habs (Value.int m, rp) (by simp) (by simp [h])
    simp only [findBy, veq, veqInt, andThen, hmn, decide_false, Bool.false_eq_true, if_false]
    exact ih (fun q hq => hk q (by simp [hq])) (fun q hq => habs q (by simp [hq]))

/-- Two results that are Booleans and are `TRUE` together are equal. -/
theorem bool_results_eq {r₁ r₂ : Result} (h₁ : ∃ b, r₁ = .ok (.bool b)) (h₂ : ∃ b, r₂ = .ok (.bool b))
    (h : r₁ = .ok (.bool true) ↔ r₂ = .ok (.bool true)) : r₁ = r₂ := by
  obtain ⟨b₁, rfl⟩ := h₁
  obtain ⟨b₂, rfl⟩ := h₂
  cases b₁ <;> cases b₂ <;> simp_all

theorem allF_ok_bool {α : Type} (f : α → Except Failure Bool) (xs : List α)
    (h : ∀ x ∈ xs, ∃ b, f x = .ok b) : ∃ b, allF f xs = .ok b := by
  induction xs with
  | nil => exact ⟨true, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := h x (by simp)
    cases b
    · exact ⟨false, by simp [allF, hb, andThen]⟩
    · obtain ⟨c, hc⟩ := ih (fun y hy => h y (by simp [hy]))
      exact ⟨c, by simp [allF, hb, andThen, hc]⟩

theorem allF_true_iff {α : Type} (f : α → Except Failure Bool) (xs : List α)
    (h : ∀ x ∈ xs, ∃ b, f x = .ok b) : allF f xs = .ok true ↔ ∀ x ∈ xs, f x = .ok true := by
  constructor
  · exact allF_true
  · intro hall
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [allF, hall x (by simp), andThen]
      exact ih (fun y hy => h y (by simp [hy])) (fun y hy => hall y (by simp [hy]))

/-- The entry check of one written entry: `guard => range(x'[k])` (checks.rs:44-51). -/
def entryCheck (x : String) (lo hi : Int) (w : Expr × Expr) : Expr :=
  .implies w.1 (rangeExpr lo hi (.apply (.prime x) w.2))

/-- The check of the written entries: one clause, or the conjunction (checks.rs:54-57). -/
def writtenCheck (x : String) (lo hi : Int) : List (Expr × Expr) → Expr
  | [] => .lit (.bool true)
  | [w] => entryCheck x lo hi w
  | w :: ws => .and (entryCheck x lo hi w) (writtenCheck x lo hi ws)

/-- A written entry whose guard held, with its key value. -/
def Written (env : Env) (ws : List (Expr × Expr)) (q : Value) : Prop :=
  ∃ w ∈ ws, eval env w.1 = .ok (.bool true) ∧ eval env w.2 = .ok q

/-- R13: "A step writes some entries of a map, and the state before the step
passed its check. So the check of the write reads only the written entries, under the guard of
each entry." The new map `es'` is the value of `x'`; each of its entries is an entry of the old
map `es` or a written entry; each written entry whose guard held is in the new map. -/
structure R13Side (env : Env) (x : String) (lo hi : Int) (ws : List (Expr × Expr))
    (es es' : List (Value × Except Failure Value)) : Prop where
  next : ∃ t, env.ctx.nxt = some t ∧ find? x t.vals = some (.fn es')
  old : ∀ p ∈ es, ∃ y, p.2 = .ok y ∧ IntIn lo hi y
  frame : ∀ p ∈ es', p ∈ es ∨ Written env ws p.1
  present : ∀ w ∈ ws, eval env w.1 = .ok (.bool true) → ∃ q r, eval env w.2 = .ok q ∧ (q, r) ∈ es'
  guards : ∀ w ∈ ws, (∃ b, eval env w.1 = .ok (.bool b)) ∧ ∃ n, eval env w.2 = .ok (.int n)
  values : ∀ p ∈ es', ∃ n, p.2 = .ok (.int n)
  keys : IntKeys es'

theorem eval_prime_of (env : Env) (x : String) (es' : List (Value × Except Failure Value))
    (h : ∃ t, env.ctx.nxt = some t ∧ find? x t.vals = some (.fn es')) :
    eval env (.prime x) = .ok (.fn es') := by
  obtain ⟨t, ht, hx⟩ := h
  simp [eval, ht, hx]

theorem eval_lookup_entry (env : Env) (x : String) (k : Expr) (es' : List (Value × Except Failure Value))
    (n : Int) (r : Except Failure Value) (hx : ∃ t, env.ctx.nxt = some t ∧ find? x t.vals = some (.fn es'))
    (hk : eval env k = .ok (.int n)) (hkeys : IntKeys es') (hmem : (.int n, r) ∈ es') :
    eval env (.apply (.prime x) k) = r := by
  have hp : eval { env with keepLazy := true } (.prime x) = .ok (.fn es') :=
    eval_prime_of { env with keepLazy := true } x es' hx
  simp only [eval] at hp ⊢
  simp only [hp, hk, andThen, applyV, findBy_intKey es' n r hkeys hmem]

theorem entryCheck_ok_bool (env : Env) (x : String) (lo hi : Int) (w : Expr × Expr)
    (es' : List (Value × Except Failure Value))
    (hx : ∃ t, env.ctx.nxt = some t ∧ find? x t.vals = some (.fn es'))
    (hg : ∃ b, eval env w.1 = .ok (.bool b)) (hk : ∃ n, eval env w.2 = .ok (.int n))
    (hpres : eval env w.1 = .ok (.bool true) → ∃ q r, eval env w.2 = .ok q ∧ (q, r) ∈ es')
    (hvals : ∀ p ∈ es', ∃ n, p.2 = .ok (.int n)) (hkeys : IntKeys es') :
    ∃ b, eval env (entryCheck x lo hi w) = .ok (.bool b) ∧
      (b = true ↔ (eval env w.1 = .ok (.bool true) →
        ∃ y, eval env (.apply (.prime x) w.2) = .ok y ∧ IntIn lo hi y)) := by
  obtain ⟨g, hg⟩ := hg
  cases g
  · refine ⟨true, by simp [entryCheck, eval, hg, asBool, andThen, boolV], ?_⟩
    simp [hg]
  · obtain ⟨q, r, hq, hqr⟩ := hpres hg
    obtain ⟨m, hm⟩ := hvals _ hqr
    simp only at hm
    subst hm
    obtain ⟨n, hn⟩ := hk
    rw [hq] at hn
    cases hn
    have happ : eval env (.apply (.prime x) w.2) = .ok (.int m) :=
      eval_lookup_entry env x w.2 es' n _ hx hq hkeys hqr
    have hr : eval env (rangeExpr lo hi (.apply (.prime x) w.2)) =
        .ok (.bool (decide (lo ≤ m) && decide (m ≤ hi))) := eval_range env lo hi _ m happ
    refine ⟨decide (lo ≤ m) && decide (m ≤ hi), ?_, ?_⟩
    · simp only [entryCheck, eval, hg, hr, asBool, andThen, boolV, if_true]
    · simp [hg, happ, IntIn]

theorem writtenCheck_eval (env : Env) (x : String) (lo hi : Int) (P : Expr × Expr → Prop)
    (ws : List (Expr × Expr)) (hne : ws ≠ [])
    (h : ∀ w ∈ ws, ∃ b, eval env (entryCheck x lo hi w) = .ok (.bool b) ∧ (b = true ↔ P w)) :
    ∃ b, eval env (writtenCheck x lo hi ws) = .ok (.bool b) ∧ (b = true ↔ ∀ w ∈ ws, P w) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w ws ih =>
    cases ws with
    | nil =>
      obtain ⟨b, hb, hiff⟩ := h w (by simp)
      exact ⟨b, hb, by simp [hiff]⟩
    | cons w' ws' =>
      obtain ⟨b, hb, hiff⟩ := h w (by simp)
      obtain ⟨c, hc, hciff⟩ := ih (by simp) (fun v hv => h v (by simp_all))
      refine ⟨b && c, ?_, ?_⟩
      · cases b <;> simp [writtenCheck, eval, hb, hc, asBool, andThen, boolV]
      · rw [Bool.and_eq_true, hiff, hciff]
        constructor
        · rintro ⟨h1, h2⟩ v hv
          simp at hv
          rcases hv with rfl | hv
          · exact h1
          · exact h2 v (by simp [hv])
        · intro hall
          exact ⟨hall w (by simp), fun v hv => hall v (by simp_all)⟩

/-- R13: the range check of a map after a step, `\A k \in DOMAIN x':
range(x'[k])`, is the check of the written entries. -/
theorem rule_R13 (env : Env) (x b : String) (lo hi : Int) (ws : List (Expr × Expr))
    (es es' : List (Value × Except Failure Value)) (hne : ws ≠ [])
    (h : R13Side env x lo hi ws es es') :
    eval env (rangePred (.mapOf b lo hi) (.prime x)) = eval env (writtenCheck x lo hi ws) := by
  have hkeysInt := h.keys.1
  -- The full check, one key at a time.
  let f : Value → Except Failure Bool := fun q =>
    asBool (eval (env.push b (.val q)) (rangeExpr lo hi (.apply (.prime x) (.var b))))
  have hpush : ∀ q, ∃ t, (env.push b (.val q)).ctx.nxt = some t ∧ find? x t.vals = some (.fn es') :=
    fun _ => h.next
  have hfq : ∀ p ∈ es', ∃ m, p.2 = .ok (.int m) ∧
      f p.1 = .ok (decide (lo ≤ m) && decide (m ≤ hi)) := by
    intro p hp
    obtain ⟨m, hm⟩ := h.values p hp
    obtain ⟨n, hn⟩ := hkeysInt p hp
    refine ⟨m, hm, ?_⟩
    have hvar : eval (env.push b (.val p.1)) (.var b) = .ok (.int n) := by
      simp [eval, lookupVar, Env.push, find?, Binding.force, hn]
    have hmem : (Value.int n, p.2) ∈ es' := by rw [← hn]; exact hp
    have happ := eval_lookup_entry (env.push b (.val p.1)) x (.var b) es' n p.2 (hpush _) hvar
      h.keys hmem
    rw [hm] at happ
    simp only [f, eval_rangeExpr _ lo hi _ m happ, asBool, andThen]
  have hfull : eval env (rangePred (.mapOf b lo hi) (.prime x)) =
      boolV (allF f (es'.map Prod.fst)) := by
    obtain ⟨t, ht, hxt⟩ := h.next
    simp only [rangePred, eval, ht, hxt, andThen, enumOf]
    rfl
  have hfull_ok : ∃ c, allF f (es'.map Prod.fst) = .ok c := by
    apply allF_ok_bool
    intro q hq
    simp at hq
    obtain ⟨r, hr⟩ := hq
    obtain ⟨m, _, hm⟩ := hfq (q, r) hr
    exact ⟨_, hm⟩
  -- The check of the written entries.
  have hw : ∀ w ∈ ws, ∃ c, eval env (entryCheck x lo hi w) = .ok (.bool c) ∧
      (c = true ↔ (eval env w.1 = .ok (.bool true) →
        ∃ y, eval env (.apply (.prime x) w.2) = .ok y ∧ IntIn lo hi y)) := by
    intro w hwm
    exact entryCheck_ok_bool env x lo hi w es' h.next (h.guards w hwm).1 (h.guards w hwm).2
      (h.present w hwm) h.values h.keys
  obtain ⟨c, hc, hciff⟩ := writtenCheck_eval env x lo hi _ ws hne hw
  obtain ⟨d, hd⟩ := hfull_ok
  have hok : ∀ q ∈ es'.map Prod.fst, ∃ c, f q = .ok c := fun q hq => by
    simp at hq; obtain ⟨r, hr⟩ := hq; obtain ⟨m, _, hm⟩ := hfq (q, r) hr; exact ⟨_, hm⟩
  have hdiff : d = true ↔ ∀ q ∈ es'.map Prod.fst, f q = .ok true := by
    rw [← allF_true_iff f _ hok, hd]; simp
  rw [hfull, hd, hc]
  simp only [boolV, andThen]
  congr 2
  apply Bool.eq_iff_iff.mpr
  rw [hciff, hdiff]
  constructor
  · intro hall w hwm hg
    obtain ⟨q, r, hq, hqr⟩ := h.present w hwm hg
    obtain ⟨m, hm, hfm⟩ := hfq (q, r) hqr
    have hT := hall q (by simp; exact ⟨r, hqr⟩)
    rw [hfm] at hT
    obtain ⟨n, hn⟩ := hkeysInt (q, r) hqr
    simp only at hn hm
    subst hn
    refine ⟨.int m, ?_, ?_⟩
    · rw [eval_lookup_entry env x w.2 es' n r h.next hq h.keys hqr, hm]
    · simp at hT; exact ⟨m, rfl, hT.1, hT.2⟩
  · intro hall q hq
    simp at hq
    obtain ⟨r, hqr⟩ := hq
    obtain ⟨m, hm, hfm⟩ := hfq (q, r) hqr
    rw [hfm]
    rcases h.frame (q, r) hqr with hold | ⟨w, hwm, hg, hk⟩
    · obtain ⟨y, hy, hin⟩ := h.old (q, r) hold
      simp only at hy hm
      rw [hm] at hy; cases hy
      obtain ⟨n', hn', h1, h2⟩ := hin
      cases hn'
      simp [h1, h2]
    · obtain ⟨y, hy, hin⟩ := hall w hwm hg
      obtain ⟨n, hn⟩ := hkeysInt (q, r) hqr
      simp only at hn hk hm
      subst hn
      rw [eval_lookup_entry env x w.2 es' n r h.next hk h.keys hqr, hm] at hy
      cases hy
      obtain ⟨n', hn', h1, h2⟩ := hin
      cases hn'
      simp [h1, h2]

/-! ## The subset rule (fixed_keys.rs:275-305, fixed_keys/rows.rs:63-135, ranges.rs:289-312) -/

/-- Each element of a set value has property `P`. -/
def ElemsIn (ord : String → Nat) (s : Value) (P : Value → Prop) : Prop :=
  ∃ xs, enumOf ord s = .ok xs ∧ ∀ y ∈ xs, P y

theorem mem_sublists {α : Type} (xs ys : List α) (h : ys ∈ sublists xs) : ∀ y ∈ ys, y ∈ xs := by
  induction xs generalizing ys with
  | nil => simp [sublists] at h; subst h; simp
  | cons x xs ih =>
    simp only [sublists, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨zs, hz, rfl⟩
    · intro y hy; exact List.mem_cons_of_mem x (ih ys h y hy)
    · intro y hy
      simp at hy
      rcases hy with rfl | hy
      · simp
      · exact List.mem_cons_of_mem x (ih zs hz y hy)

/-- "A binder over `SUBSET X` is a subset of `X`": each value of the binder holds only elements
of `X`, so each element has each property that all elements of `X` have. -/
theorem subset_binder (ord : String → Nat) (X v : Value) (P : Value → Prop) (vs : List Value)
    (hvs : enumOf ord (.powerset X) = .ok vs) (hv : v ∈ vs) (hX : ElemsIn ord X P) :
    ElemsIn ord v P := by
  obtain ⟨xs, hxs, hall⟩ := hX
  simp only [enumOf, hxs, andThen] at hvs
  cases hvs
  simp only [List.mem_map] at hv
  obtain ⟨ys, hys, rfl⟩ := hv
  exact ⟨ys, rfl, fun y hy => hall y (mem_sublists xs ys hys y hy)⟩

theorem filterF_sub {α : Type} (f : α → Except Failure Bool) (xs ys : List α)
    (h : filterF f xs = .ok ys) : ∀ y ∈ ys, y ∈ xs := by
  induction xs generalizing ys with
  | nil => simp [filterF] at h; subst h; simp
  | cons x xs ih =>
    simp only [filterF] at h
    cases hx : f x with
    | error e => simp [hx, andThen] at h
    | ok b =>
      cases hr : filterF f xs with
      | error e => simp [hx, hr, andThen] at h
      | ok zs =>
        simp [hx, hr, andThen] at h
        subst h
        intro y hy
        cases b
        · exact List.mem_cons_of_mem x (ih zs hr y (by simpa using hy))
        · simp at hy; rcases hy with rfl | hy
          · simp
          · exact List.mem_cons_of_mem x (ih zs hr y hy)

/-- "or a filter of it": a filter keeps only elements of its domain. -/
theorem subset_filter (env : Env) (b : String) (S p : Expr) (sv : Value) (P : Value → Prop)
    (hS : eval env S = .ok sv) (hin : ElemsIn env.ord sv P) (r : Value)
    (hr : eval env (.filter b S p) = .ok r) : ElemsIn env.ord r P := by
  obtain ⟨xs, hxs, hall⟩ := hin
  simp only [eval, hS, hxs, andThen] at hr
  cases hf : filterF (fun v => asBool (eval (env.push b (.val v)) p)) xs with
  | error e => simp [hf, andThen] at hr
  | ok ys =>
    simp [hf, andThen] at hr
    subst hr
    exact ⟨ys, rfl, fun y hy => hall y (filterF_sub _ xs ys hf y hy)⟩

/-- A set state whose `Init` value and each step keep property `P` for its elements keeps it in
each reachable state. `hinit` and `hstep` are the facts that `only_gains` (rows.rs:104-135)
proves for each write; `subset_write_*` below prove them for its forms. -/
theorem subset_state (G : Env) (sp : Spec) (x : String) (P : Value → Prop)
    (Inv : State → Prop) (hInv : ∀ s, Inv s → ∃ sv, find? x s.vals = some sv ∧ ElemsIn G.ord sv P)
    (hinit : ∀ s, eval (G.at ⟨s, none⟩ false) sp.init = .ok (.bool true) → Inv s)
    (hstep : ∀ s t, Inv s → eval (G.at ⟨s, some t⟩ false) sp.next = .ok (.bool true) → Inv t) :
    ∀ s, Reach G sp s → ∃ sv, find? x s.vals = some sv ∧ ElemsIn G.ord sv P := by
  intro s hs
  apply hInv
  induction hs with
  | init s h => exact hinit s h
  | step s t _ h ih => exact hstep s t ih h

/-- A write `S' = S \cup {e}` keeps the property when `e` has it. -/
theorem subset_write_insert (ord : String → Nat) (xs : List Value) (e : Value) (P : Value → Prop)
    (hxs : ∀ y ∈ xs, P y) (he : P e) (r : Value) (hr : cupV ord (.set xs) (.set [e]) = .ok r) :
    ElemsIn ord r P := by
  simp only [cupV, reducibleCup, reducible, enumOf, andThen_ok, ↓reduceIte] at hr
  by_cases hnil : xs.isEmpty = true
  · simp only [hnil, ↓reduceIte] at hr; cases hr; exact ⟨[e], rfl, by simp [he]⟩
  · simp only [hnil, Bool.false_eq_true, ↓reduceIte] at hr
    cases hf : filterF (fun y => andThen (member ord y (.set xs)) fun m => .ok (!m)) [e] with
    | error f => rw [hf] at hr; cases hr
    | ok zs =>
      rw [hf] at hr; cases hr
      refine ⟨xs ++ zs, rfl, fun y hy => ?_⟩
      simp at hy
      rcases hy with hy | hy
      · exact hxs y hy
      · have := filterF_sub _ [e] zs hf y hy; simp at this; subst this; exact he

/-- A write `S' = S \ T` keeps the property. -/
theorem subset_write_remove (ord : String → Nat) (xs : List Value) (t : Value) (P : Value → Prop)
    (hxs : ∀ y ∈ xs, P y) (r : Value) (hr : diffV ord (.set xs) t = .ok r) : ElemsIn ord r P := by
  simp only [diffV, reducible, enumOf, andThen_ok, ↓reduceIte] at hr
  cases hf : filterF (fun x => andThen (member ord x t) fun m => .ok (!m)) xs with
  | error f => rw [hf] at hr; cases hr
  | ok ys =>
    rw [hf] at hr; cases hr
    exact ⟨ys, rfl, fun y hy => hxs y (filterF_sub _ xs ys hf y hy)⟩

/-- "then a member of the state is in each range that holds `X`": an element of a set with
the property has it. -/
theorem subset_member (ord : String → Nat) (sv : Value) (P : Value → Prop) (h : ElemsIn ord sv P)
    (xs : List Value) (hxs : enumOf ord sv = .ok xs) : ∀ y ∈ xs, P y := by
  obtain ⟨ys, hys, hall⟩ := h
  rw [hxs] at hys; cases hys; exact hall

/-! ## The fixed-key rules (fixed_keys.rs:437-475, special_maps.rs:9-36) -/

/-- The checked lookup of a map that is not a plain name (special_maps.rs:21-35):
`LET s == m IN IF Assert(k \in DOMAIN s) THEN s[k] ELSE d`. -/
def checkedLookup (s : String) (m k d : Expr) (msg : String) : Expr :=
  .letIn s m (.ite (.assert (.mem k (.domain (.var s))) msg) (.apply (.var s) k) d)

/-- A state variable: not a local or a global name, with a function value in the current state. -/
def StateFn (env : Env) (x : String) (es : List (Value × Except Failure Value)) : Prop :=
  find? x env.locals = none ∧ find? x env.globals = none ∧ find? x env.ctx.cur.vals = some (.fn es)

theorem eval_stateFn (env : Env) (x : String) (es : List (Value × Except Failure Value))
    (h : StateFn env x es) (l : List (String × Binding)) (hl : find? x l = none) (k : Bool) :
    eval { env with locals := l, keepLazy := k } (.var x) = .ok (.fn es) := by
  simp [eval, lookupVar, hl, h.2.1, h.2.2]

/-- The fixed-key rule: a key that is in the domain of the map gives the plain lookup. The key proof
(`fixed_read_key`, `member`) and the declared domain that each write keeps give `hkey`. -/
theorem rule_fixed_key_read (env : Env) (x s : String) (k d : Expr) (msg : String)
    (es : List (Value × Except Failure Value)) (hx : StateFn env x es) (hsx : s ≠ x)
    (hs : s ∉ k.fv)
    (hkey : ∀ kv, eval env k = .ok kv → member env.ord kv (.set (es.map Prod.fst)) = .ok true) :
    eval env (checkedLookup s (.var x) k d msg) = eval env (.apply (.var x) k) := by
  have hxs : x ≠ s := Ne.symm hsx
  unfold checkedLookup
  show eval (env.push s (thunk env (.var x))) _ = _
  have hEk : eval (env.push s (thunk env (.var x))) k = eval env k := eval_push_fresh k env s _ hs
  have hEord : (env.push s (thunk env (.var x))).ord = env.ord := rfl
  have hl0 : lookupVar (env.push s (thunk env (.var x))) s = .ok (.fn es) := by
    simp [lookupVar, Env.push, find?, thunk, Binding.force, Env.at, eval, hx.1, hx.2.1, hx.2.2]
  have hl1 : lookupVar { env.push s (thunk env (.var x)) with keepLazy := true } s =
      .ok (.fn es) := by
    simp [lookupVar, Env.push, find?, thunk, Binding.force, Env.at, eval, hx.1, hx.2.1, hx.2.2]
  have hlx : lookupVar { env with keepLazy := true } x = .ok (.fn es) := by
    simp [lookupVar, hx.1, hx.2.1, hx.2.2]
  generalize env.push s (thunk env (.var x)) = E at *
  simp only [hEord] at hl1
  simp only [eval, hl0, hl1, hlx, hEk, hEord, andThen_ok]
  cases hkv : eval env k with
  | error f => simp [andThen, asBool, boolV]
  | ok kv =>
    have hm := hkey kv hkv
    simp [andThen, asBool, boolV, hm]

end Emitter
