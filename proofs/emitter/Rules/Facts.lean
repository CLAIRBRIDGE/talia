import Checks

set_option linter.unusedSimpArgs false
set_option autoImplicit false

/-!
# What a path knows: R10, R8, R11 (passes/simplify/facts.rs, rules.rs, rewrite.rs)

`simplify` carries facts down the tree (`Known`, simplify.rs:36-49). A fact comes from a form
that TLC evaluated before the node. This file models the facts as expressions, and proves:

- `learnTrue_sound`: the facts that `learn_true` adds hold when the form gave `TRUE`.
- `learnEval_sound`: the facts that `learn_evaluated` adds hold when the form gave a value.
- `known_push`: a fact holds under a binder that it does not read.
- the rules: `rule_R10`, `rule_R10_conj`, `rule_R8_test`, `rule_R8_case_*`, `rule_R8_binder`,
  `rule_R11`, `rule_R11_domain_empty`.

The Rust compares facts by text (`fact_text`, facts.rs:15-76). The text drops the message of
an `Assert`, expands a `LET` name to its value, and reads a checked value whose check is proved
as the value. The model compares facts as expressions, so it covers none of these 3. They are listed as not proved.
-/

namespace Emitter

/-- What a path knows: conditions that held, tags of records, maps with a proved key. -/
structure Known where
  proved : List Expr := []
  tags : List (Expr × String) := []
  nonempty : List Expr := []

/-- Each fact holds in `env`. -/
def Known.Holds (env : Env) (K : Known) : Prop :=
  (∀ c ∈ K.proved, eval env c = .ok (.bool true)) ∧
  (∀ p ∈ K.tags, eval env (.field p.1 "tag") = .ok (.str p.2)) ∧
  (∀ m ∈ K.nonempty, ∃ es, eval env m = .ok (.fn es) ∧ es ≠ [])

theorem holds_empty (env : Env) : ({} : Known).Holds env := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

def Known.addProved (K : Known) (e : Expr) : Known := { K with proved := e :: K.proved }

theorem holds_addProved {env : Env} {K : Known} {e : Expr} (hK : K.Holds env)
    (he : eval env e = .ok (.bool true)) : (K.addProved e).Holds env := by
  refine ⟨?_, hK.2.1, hK.2.2⟩
  intro c hc
  simp [Known.addProved] at hc
  rcases hc with rfl | hc
  · exact he
  · exact hK.1 c hc

/-- `r.tag = "t"` (`tag_test`, facts.rs:94-106). -/
def tagTest? : Expr → Option (Expr × String)
  | .eq (.field r f) (.lit (.str t)) => if f = "tag" then some (r, t) else none
  | _ => none

theorem tagTest?_spec {e r : Expr} {t : String} (h : tagTest? e = some (r, t)) :
    e = .eq (.field r "tag") (.lit (.str t)) := by
  unfold tagTest? at h
  split at h
  · rename_i r' f t'
    by_cases hf : f = "tag"
    · subst hf; simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · simp [hf] at h
  · simp at h

/-- `k \in DOMAIN m` (facts.rs:130-137). -/
def domainOf? : Expr → Option Expr
  | .mem _ (.domain m) => some m
  | _ => none

theorem domainOf?_spec {e m : Expr} (h : domainOf? e = some m) : ∃ k, e = .mem k (.domain m) := by
  unfold domainOf? at h
  split at h
  · rename_i k m'; simp at h; subst h; exact ⟨k, rfl⟩
  · simp at h

/-- The facts of a test that held, other than its own text (facts.rs:123-137). -/
def learnBase (e : Expr) (K : Known) : Known :=
  match tagTest? e with
  | some (r, t) => { K with tags := (r, t) :: K.tags }
  | none =>
    match domainOf? e with
    | some m => { K with nonempty := m :: K.nonempty }
    | none => K

/-- A `CASE` with one arm, or one arm and `OTHER -> FALSE` (facts.rs:148-162). -/
def caseSingle : Expr → Bool
  | .caseEnd => true
  | .other (.lit (.bool false)) => true
  | _ => false

def isFalseLit : Expr → Bool
  | .lit (.bool false) => true
  | _ => false

/-- `learn_true` (facts.rs:120-174): what holds when `e` gave `TRUE`. The text of `e` itself
is a fact in each case. -/
def learnTrue : Expr → Known → Known
  | .and a b, K => (learnTrue b (learnTrue a K)).addProved (.and a b)
  | .assert c m, K => (learnTrue c K).addProved (.assert c m)
  | .case g v r, K =>
      (if caseSingle r then learnTrue v (learnTrue g K) else K).addProved (.case g v r)
  | .ite c y n, K =>
      (if isFalseLit n then learnTrue y (learnTrue c K) else K).addProved (.ite c y n)
  | e, K => (learnBase e K).addProved e

theorem assert_true {env : Env} {c : Expr} {m : String}
    (h : eval env (.assert c m) = .ok (.bool true)) : eval env c = .ok (.bool true) := by
  simp only [eval] at h
  cases hc : eval env c with
  | error f => simp [hc, andThen] at h
  | ok v =>
    cases v with
    | bool b => cases b <;> simp_all [andThen]
    | _ => simp [hc, andThen] at h

theorem ite_true_parts {env : Env} {c a b : Expr} (h : eval env (.ite c a b) = .ok (.bool true))
    (hb : eval env b ≠ .ok (.bool true)) :
    eval env c = .ok (.bool true) ∧ eval env a = .ok (.bool true) := by
  simp only [eval] at h
  cases hc : asBool (eval env c) with
  | error f => simp [hc, andThen] at h
  | ok t =>
    cases t
    · simp [hc, andThen] at h; exact absurd h hb
    · exact ⟨asBool_ok_true hc, by simpa [hc, andThen] using h⟩

theorem case_true_parts {env : Env} {g v r : Expr} (h : eval env (.case g v r) = .ok (.bool true))
    (hr : eval env r ≠ .ok (.bool true)) :
    eval env g = .ok (.bool true) ∧ eval env v = .ok (.bool true) := by
  simp only [eval] at h
  cases hg : asBool (eval env g) with
  | error f => simp [hg, andThen] at h
  | ok t =>
    cases t
    · simp [hg, andThen] at h; exact absurd h hr
    · exact ⟨asBool_ok_true hg, by simpa [hg, andThen] using h⟩

theorem mem_domain_true {env : Env} {k m : Expr}
    (h : eval env (.mem k (.domain m)) = .ok (.bool true)) :
    ∃ kv es, eval env k = .ok kv ∧ eval env m = .ok (.fn es) ∧
      member env.ord kv (.set (es.map Prod.fst)) = .ok true := by
  simp only [eval] at h
  cases hk : eval env k with
  | error f => simp [hk, andThen] at h
  | ok kv =>
    cases hm : eval env m with
    | error f => simp [hk, hm, andThen] at h
    | ok mv =>
      cases mv with
      | fn es =>
        refine ⟨kv, es, rfl, rfl, ?_⟩
        cases hmem : member env.ord kv (.set (es.map Prod.fst)) with
        | error f => simp [hk, hm, hmem, andThen, boolV] at h
        | ok b => cases b <;> simp_all [andThen, boolV]
      | _ => simp [hk, hm, andThen] at h

theorem member_set_true_ne {ord : String → Nat} {kv : Value} {xs : List Value}
    (h : member ord kv (.set xs) = .ok true) : xs ≠ [] := by
  intro hx; subst hx; simp [member, anyF] at h

theorem veq_str_true {v : Value} {t : String} (h : veq v (.str t) = .ok true) : v = .str t := by
  cases v with
  | str s => simp [veq] at h; simp [h]
  | int n => simp [veq, veqInt] at h
  | bool b => simp [veq] at h
  | set xs => simp [veq, cmpElems, andThen] at h
  | interval l h' => simp [veq, cmpElems, andThen] at h
  | fn es => simp [veq] at h
  | _ => simp [veq] at h

/-- A field `tag` that compares equal to a string literal is that string. -/
theorem tag_eq_true {env : Env} {r : Expr} {t : String}
    (h : eval env (.eq (.field r "tag") (.lit (.str t))) = .ok (.bool true)) :
    eval env (.field r "tag") = .ok (.str t) := by
  have h' : andThen (eval env (.field r "tag")) (fun x =>
      andThen (eval env (.lit (.str t))) fun y => boolV (veq x y)) = .ok (.bool true) := h
  cases hf : eval env (.field r "tag") with
  | error f => simp [hf, andThen] at h'
  | ok fv =>
    rw [hf] at h'
    have h2 : boolV (veq fv (.str t)) = .ok (.bool true) := h'
    cases hv : veq fv (.str t) with
    | error f => simp [hv, boolV, andThen] at h2
    | ok b =>
      cases b
      · simp [hv, boolV, andThen] at h2
      · rw [veq_str_true hv]

theorem learnBase_sound {env : Env} {e : Expr} {K : Known} (he : eval env e = .ok (.bool true))
    (hK : K.Holds env) : (learnBase e K).Holds env := by
  unfold learnBase
  cases ht : tagTest? e with
  | some p =>
    obtain ⟨r, t⟩ := p
    have := tagTest?_spec ht; subst this
    refine ⟨hK.1, ?_, hK.2.2⟩
    intro q hq
    simp at hq
    rcases hq with rfl | hq
    · exact tag_eq_true he
    · exact hK.2.1 q hq
  | none =>
    cases hd : domainOf? e with
    | none => exact hK
    | some m =>
      obtain ⟨k, rfl⟩ := domainOf?_spec hd
      refine ⟨hK.1, hK.2.1, ?_⟩
      intro m' hm'
      simp at hm'
      rcases hm' with rfl | hm'
      · obtain ⟨kv, es, _, hm, hmem⟩ := mem_domain_true he
        refine ⟨es, hm, fun hnil => ?_⟩
        subst hnil
        exact member_set_true_ne hmem rfl
      · exact hK.2.2 m' hm'

/-- The facts of `learn_true` hold when the form gave `TRUE`. -/
theorem learnTrue_sound (env : Env) (e : Expr) : ∀ (K : Known),
    eval env e = .ok (.bool true) → K.Holds env → (learnTrue e K).Holds env := by
  induction e with
  | and a b iha ihb =>
    intro K he hK
    have ⟨ha, hb⟩ := and_true_left he
    simp only [learnTrue]
    exact holds_addProved (ihb _ hb (iha K ha hK)) he
  | assert c m ih =>
    intro K he hK
    simp only [learnTrue]
    exact holds_addProved (ih K (assert_true he) hK) he
  | case g v r ihg ihv _ =>
    intro K he hK
    simp only [learnTrue]
    refine holds_addProved ?_ he
    cases hr : caseSingle r with
    | false => exact hK
    | true =>
      simp only [if_true]
      have hrf : eval env r ≠ .ok (.bool true) := by
        unfold caseSingle at hr
        split at hr <;> simp_all [eval]
      have ⟨hg, hv⟩ := case_true_parts he hrf
      exact ihv _ hv (ihg K hg hK)
  | ite c y n ihc ihy _ =>
    intro K he hK
    simp only [learnTrue]
    refine holds_addProved ?_ he
    cases hn : isFalseLit n with
    | false => exact hK
    | true =>
      simp only [if_true]
      have hnf : eval env n ≠ .ok (.bool true) := by
        unfold isFalseLit at hn
        split at hn <;> simp_all [eval]
      have ⟨hc, hy⟩ := ite_true_parts he hnf
      exact ihy _ hy (ihc K hc hK)
  | _ =>
    intro K he hK
    simp only [learnTrue]
    exact holds_addProved (learnBase_sound he hK) he

/-! ## `learn_evaluated` (facts.rs:177-258) -/

def isAssert : Expr → Bool
  | .assert _ _ => true
  | _ => false

/-- What holds once TLC has evaluated `e` to a value. The function position of an application
gives no fact here: TLC evaluates it with `KeepLazy`. A `LET` gives
no fact here: the model has no `LET` expansion in a fact. -/
def learnEval : Expr → Known → Known
  | .assert c _, K => learnTrue c (learnEval c K)
  | .ite c y _, K => if isAssert c then learnEval y (learnEval c K) else learnEval c K
  | .and a _, K | .or a _, K | .implies a _, K => learnEval a K
  | .case g _ _, K => learnEval g K
  | .not a, K | .domain a, K | .field a _, K | .powerset a, K | .len a, K => learnEval a K
  | .eq a b, K | .ne a b, K | .lt a b, K | .le a b, K | .gt a b, K | .ge a b, K
  | .add a b, K | .sub a b, K | .div a b, K | .mem a b, K | .notMem a b, K
  | .subseteq a b, K | .interval a b, K | .cup a b, K | .diff a b, K | .override a b, K
  | .setCons a b, K | .tupCons a b, K | .recCons _ a b, K => learnEval b (learnEval a K)
  | .apply _ b, K => learnEval b K
  | .subseq s m n, K => learnEval n (learnEval m (learnEval s K))
  | .all _ s _, K | .ex _ s _, K | .filter _ s _, K => learnEval s K
  | _, K => K

theorem andThen_ok_inv {α β : Type} {r : Except Failure α} {k : α → Except Failure β} {v : β}
    (h : andThen r k = .ok v) : ∃ a, r = .ok a ∧ k a = .ok v := by
  cases r with
  | error f => simp [andThen] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem asBool_ok_inv {r : Result} {b : Bool} (h : asBool r = .ok b) : ∃ v, r = .ok v := by
  cases r with
  | error f => simp [asBool, andThen] at h
  | ok v => exact ⟨v, rfl⟩

set_option hygiene false in
macro "learn2" : tactic => `(tactic| (
  intro K v he hK
  simp only [learnEval]
  simp only [eval, intOp, boolV] at he
  obtain ⟨va, ha, he⟩ := andThen_ok_inv he
  obtain ⟨vb, hb, _⟩ := andThen_ok_inv he
  exact ihb _ _ hb (iha _ _ ha hK)))

set_option hygiene false in
macro "learn1" : tactic => `(tactic| (
  intro K v he hK
  simp only [learnEval]
  simp only [eval, boolV] at he
  obtain ⟨va, ha, _⟩ := andThen_ok_inv he
  first
    | exact ih _ _ ha hK
    | (obtain ⟨w, hw⟩ := asBool_ok_inv ha; exact ih _ _ hw hK)))

set_option hygiene false in
macro "learnB" : tactic => `(tactic| (
  intro K v he hK
  simp only [learnEval]
  simp only [eval, boolV] at he
  obtain ⟨va, ha, _⟩ := andThen_ok_inv he
  obtain ⟨t, ht, _⟩ := andThen_ok_inv ha
  obtain ⟨w, hw⟩ := asBool_ok_inv ht
  exact ih _ _ hw hK))

theorem eval_assert_ok {env : Env} {c : Expr} {m : String} {w : Value}
    (h : eval env (.assert c m) = .ok w) : eval env (.assert c m) = .ok (.bool true) := by
  rw [h]
  simp only [eval] at h
  cases hc : eval env c with
  | error f => simp [hc, andThen] at h
  | ok u =>
    cases u with
    | bool b => cases b <;> simp_all [andThen]
    | _ => simp_all [andThen]

/-- The facts of `learn_evaluated` hold when the form gave a value. -/
theorem learnEval_sound (env : Env) (e : Expr) : ∀ (K : Known) (v : Value),
    eval env e = .ok v → K.Holds env → (learnEval e K).Holds env := by
  induction e with
  | assert c m ih =>
    intro K v he hK
    simp only [learnEval]
    have hc : eval env c = .ok (.bool true) := by
      simp only [eval] at he
      cases hc : eval env c with
      | error f => simp [hc, andThen] at he
      | ok w =>
        cases w with
        | bool t => cases t <;> simp_all [andThen]
        | _ => simp [hc, andThen] at he
    exact learnTrue_sound env c _ hc (ih K _ hc hK)
  | ite c y n ihc ihy _ =>
    intro K v he hK
    simp only [learnEval]
    simp only [eval] at he
    obtain ⟨t, ht, he⟩ := andThen_ok_inv he
    obtain ⟨w, hw⟩ := asBool_ok_inv ht
    have hK' := ihc K w hw hK
    cases hc : isAssert c with
    | false => exact hK'
    | true =>
      simp only [if_true]
      unfold isAssert at hc
      split at hc
      · rename_i c' m
        have : t = true := by
          rw [eval_assert_ok hw] at ht
          simpa [asBool, andThen] using ht.symm
        subst this
        exact ihy _ v (by simpa using he) hK'
      · simp at hc
  | and a b ih _ => learnB
  | or a b ih _ => learnB
  | implies a b ih _ => learnB
  | case g v' r ihg _ _ =>
    intro K v he hK
    simp only [learnEval]
    simp only [eval] at he
    obtain ⟨t, ht, _⟩ := andThen_ok_inv he
    obtain ⟨w, hw⟩ := asBool_ok_inv ht
    exact ihg K w hw hK
  | not a ih => learnB
  | domain a ih => learn1
  | field a f ih => learn1
  | powerset a ih => learn1
  | len a ih => learn1
  | eq a b iha ihb => learn2
  | ne a b iha ihb => learn2
  | lt a b iha ihb => learn2
  | le a b iha ihb => learn2
  | gt a b iha ihb => learn2
  | ge a b iha ihb => learn2
  | add a b iha ihb => learn2
  | sub a b iha ihb => learn2
  | div a b iha ihb => learn2
  | mem a b iha ihb => learn2
  | notMem a b iha ihb => learn2
  | subseteq a b iha ihb => learn2
  | interval a b iha ihb => learn2
  | cup a b iha ihb => learn2
  | diff a b iha ihb => learn2
  | override a b iha ihb => learn2
  | setCons a b iha ihb => learn2
  | tupCons a b iha ihb => learn2
  | recCons f a b iha ihb => learn2
  | apply a b _ ihb =>
    intro K v he hK
    simp only [learnEval]
    simp only [eval] at he
    obtain ⟨va, _, he⟩ := andThen_ok_inv he
    obtain ⟨vb, hb, _⟩ := andThen_ok_inv he
    exact ihb _ _ hb hK
  | subseq s m n ihs ihm ihn =>
    intro K v he hK
    simp only [learnEval]
    simp only [eval] at he
    obtain ⟨vs, hs, he⟩ := andThen_ok_inv he
    obtain ⟨vm, hm, he⟩ := andThen_ok_inv he
    obtain ⟨vn, hn, _⟩ := andThen_ok_inv he
    exact ihn _ _ hn (ihm _ _ hm (ihs _ _ hs hK))
  | all x s p ihs _ =>
    intro K v he hK
    simp only [learnEval]
    simp only [eval] at he
    obtain ⟨vs, hs, _⟩ := andThen_ok_inv he
    exact ihs _ _ hs hK
  | ex x s p ihs _ =>
    intro K v he hK
    simp only [learnEval]
    simp only [eval] at he
    obtain ⟨vs, hs, _⟩ := andThen_ok_inv he
    exact ihs _ _ hs hK
  | filter x s p ihs _ =>
    intro K v he hK
    simp only [learnEval]
    simp only [eval] at he
    obtain ⟨vs, hs, _⟩ := andThen_ok_inv he
    exact ihs _ _ hs hK
  | _ => intro K v _ hK; simp only [learnEval]; exact hK

/-! ## Facts along a path -/

/-- After the left side of `/\` or `=>`, or the guard of an `IF` or `CASE` that held, the path
knows what that form evaluated and what its truth gives (rules.rs:39-40, rewrite.rs:102-104,
220-224). -/
theorem known_after_true {env : Env} {K : Known} {a : Expr} (hK : K.Holds env)
    (ha : eval env a = .ok (.bool true)) : (learnTrue a (learnEval a K)).Holds env :=
  learnTrue_sound env a _ ha (learnEval_sound env a K _ ha hK)

/-- After a strict operand that gave a value, or a guard that was false, the path knows what the
form evaluated (rewrite.rs:36, 221, 225). -/
theorem known_after_value {env : Env} {K : Known} {a : Expr} {v : Value} (hK : K.Holds env)
    (ha : eval env a = .ok v) : (learnEval a K).Holds env :=
  learnEval_sound env a K v ha hK

/-- A fact that does not read a binder holds under that binder (enter_binder, facts.rs:344-350:
the Rust binder names are unique symbols). -/
theorem known_push {env : Env} {K : Known} (x : String) (b : Binding) (hK : K.Holds env)
    (hc : ∀ c ∈ K.proved, x ∉ c.fv) (ht : ∀ p ∈ K.tags, x ∉ p.1.fv)
    (hm : ∀ m ∈ K.nonempty, x ∉ m.fv) : K.Holds (env.push x b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hcm; rw [eval_push_fresh c env x b (hc c hcm)]; exact hK.1 c hcm
  · intro p hp
    rw [eval_push_fresh (.field p.1 "tag") env x b (by simpa [Expr.fv] using ht p hp)]
    exact hK.2.1 p hp
  · intro m hmm; rw [eval_push_fresh m env x b (hm m hmm)]; exact hK.2.2 m hmm

/-- A rewrite of the right side of `/\` that is exact where the left side held. -/
theorem and_congr_right (env : Env) (a b b' : Expr)
    (h : eval env a = .ok (.bool true) → eval env b = eval env b') :
    eval env (.and a b) = eval env (.and a b') := by
  simp only [eval]
  cases ha : asBool (eval env a) with
  | error f => simp [andThen]
  | ok t =>
    cases t
    · simp [andThen]
    · simp only [andThen, if_true]; rw [h (asBool_ok_true ha)]

/-- A rewrite of the arms of `IF` that is exact where the guard gave that arm. -/
theorem ite_congr (env : Env) (c a a' b b' : Expr)
    (ha : eval env c = .ok (.bool true) → eval env a = eval env a')
    (hb : eval env c = .ok (.bool false) → eval env b = eval env b') :
    eval env (.ite c a b) = eval env (.ite c a' b') := by
  simp only [eval]
  cases hc : asBool (eval env c) with
  | error f => simp [andThen]
  | ok t =>
    cases t
    · simp only [andThen, Bool.false_eq_true, if_false]
      apply hb
      cases hr : eval env c with
      | error f => simp [hr, asBool, andThen] at hc
      | ok w => cases w with
        | bool u => cases u <;> simp_all [asBool, andThen]
        | _ => simp_all [asBool, andThen]
    · simp only [andThen, if_true]; exact ha (asBool_ok_true hc)

/-- A rewrite of the right operand of a strict operator, exact where the left gave a value. -/
theorem eq_congr_right (env : Env) (a b b' : Expr)
    (h : ∀ va, eval env a = .ok va → eval env b = eval env b') :
    eval env (.eq a b) = eval env (.eq a b') := by
  simp only [eval]
  cases ha : eval env a with
  | error f => rfl
  | ok va => simp only [andThen]; rw [h va ha]

/-! ## R10: a dominated check (rules.rs:123-133, 28-49) -/

/-- R10: `Assert(c, m)` is `TRUE` where an earlier evaluation of `c` on the
path gave `TRUE`. -/
theorem rule_R10 (env : Env) (K : Known) (c : Expr) (m : String) (hK : K.Holds env)
    (hc : c ∈ K.proved) : eval env (.assert c m) = eval env (.lit (.bool true)) := by
  simp [eval, hK.1 c hc, andThen]

/-- R10 in a conjunction (rules.rs:35-38): a conjunct that the path proved goes. The rest is a
Boolean, by the static type of a Talia condition. -/
theorem rule_R10_conj (env : Env) (K : Known) (c b : Expr) (hK : K.Holds env)
    (hc : c ∈ K.proved) (hb : ∀ v, eval env b = .ok v → ∃ t, v = .bool t) :
    eval env (.and c b) = eval env b := by
  cases hbv : eval env b with
  | error f => simp [eval, hK.1 c hc, hbv, asBool, andThen, boolV]
  | ok v =>
    obtain ⟨t, rfl⟩ := hb v hbv
    simp [eval, hK.1 c hc, hbv, asBool, andThen, boolV]

/-- R10 at the end of a conjunction: `a /\ c` is `a` when `a = TRUE` proves `c`. -/
theorem rule_R10_conj_last (env : Env) (K : Known) (a c : Expr) (hK : K.Holds env)
    (hc : c ∈ (learnTrue a (learnEval a K)).proved)
    (ha : ∀ v, eval env a = .ok v → ∃ t, v = .bool t) :
    eval env (.and a c) = eval env a := by
  cases hav : eval env a with
  | error f => simp [eval, hav, asBool, andThen, boolV]
  | ok v =>
    obtain ⟨t, rfl⟩ := ha v hav
    cases t
    · simp [eval, hav, asBool, andThen, boolV]
    · have := (known_after_true hK hav).1 c hc
      simp [eval, hav, this, asBool, andThen, boolV]

/-- R10 in a `CASE` (rules.rs:67-81): a guard that the path proved makes its arm the value. -/
theorem rule_R10_case (env : Env) (K : Known) (c v rest : Expr) (hK : K.Holds env)
    (hc : c ∈ K.proved) : eval env (.case c v rest) = eval env v := by
  simp [eval, hK.1 c hc, asBool, andThen]

/-- A `CASE` arm whose guard is `FALSE` goes (rules.rs:74-75). -/
theorem rule_case_false (env : Env) (v rest : Expr) :
    eval env (.case (.lit (.bool false)) v rest) = eval env rest := by
  simp [eval, asBool, andThen]

/-! ## R8: a known tag (rewrite.rs:112-135, rules.rs:51-112) -/

/-- R8: a tag test on a record whose tag the path knows. 2 strings compare with no failure. -/
theorem rule_R8_test (env : Env) (K : Known) (r : Expr) (t t' : String) (hK : K.Holds env)
    (ht : (r, t) ∈ K.tags) :
    eval env (.eq (.field r "tag") (.lit (.str t'))) = .ok (.bool (decide (t = t'))) := by
  have := hK.2.1 _ ht
  simp only at this
  rw [eval, this]
  simp [eval, veq, andThen, boolV]

/-- R8: an arm with another tag goes. -/
theorem rule_R8_case_other (env : Env) (K : Known) (r v rest : Expr) (t t' : String)
    (hK : K.Holds env) (ht : (r, t) ∈ K.tags) (hne : t ≠ t') :
    eval env (.case (.eq (.field r "tag") (.lit (.str t'))) v rest) = eval env rest := by
  have h := rule_R8_test env K r t t' hK ht
  rw [eval, h]
  simp [asBool, andThen, hne]

/-- R8: the arm of the known tag is the value of the `CASE`. -/
theorem rule_R8_case_same (env : Env) (K : Known) (r v rest : Expr) (t : String)
    (hK : K.Holds env) (ht : (r, t) ∈ K.tags) :
    eval env (.case (.eq (.field r "tag") (.lit (.str t))) v rest) = eval env v := by
  have h := rule_R8_test env K r t t hK ht
  rw [eval, h]
  simp [asBool, andThen]

/-- The tag that a fact gives a binder. -/
def findTag (b : String) : List (Expr × String) → Option String
  | [] => none
  | (.var y, t) :: rest => if y = b then some t else findTag b rest
  | _ :: rest => findTag b rest

theorem findTag_mem {b t : String} {l : List (Expr × String)} (h : findTag b l = some t) :
    (.var b, t) ∈ l := by
  induction l with
  | nil => simp [findTag] at h
  | cons p l ih =>
    obtain ⟨e, t'⟩ := p
    cases e with
    | var y =>
      simp only [findTag] at h
      by_cases hy : y = b
      · subst hy; simp at h; subst h; simp
      · simp [hy] at h; exact List.mem_cons_of_mem _ (ih h)
    | _ => simp only [findTag] at h; exact List.mem_cons_of_mem _ (ih h)

/-- `tag_of_set` (facts.rs:261-340), for a filter whose predicate tests the tag of its binder,
and for a filter of such a set. The other forms of the Rust (a union, a difference, an
intersection, a set image, a set of records, an `IF`, a `LET`, a definition) are not modelled. -/
def tagOfSet : Expr → Option String
  | .filter b D p =>
    match findTag b (learnTrue p {}).tags with
    | some t => some t
    | none => tagOfSet D
  | _ => none

theorem filterF_mem_true {α : Type} {f : α → Except Failure Bool} {xs ys : List α}
    (h : filterF f xs = .ok ys) : ∀ y ∈ ys, f y = .ok true := by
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
        · exact ih hr y (by simpa using hy)
        · simp at hy; rcases hy with rfl | hy
          · exact hx
          · exact ih hr y hy

/-- Each element of a set with a known tag has that tag. -/
theorem tagOfSet_sound (S : Expr) : ∀ (env : Env) (sv : Value) (xs : List Value) (t : String),
    tagOfSet S = some t → eval env S = .ok sv → enumOf env.ord sv = .ok xs →
    ∀ y ∈ xs, fieldV y "tag" = .ok (.str t) := by
  induction S with
  | filter b D p ihD _ =>
    intro env sv xs t hS hsv hxs y hy
    simp only [eval] at hsv
    obtain ⟨dv, hdv, hsv⟩ := andThen_ok_inv hsv
    obtain ⟨ds, hds, hsv⟩ := andThen_ok_inv hsv
    obtain ⟨ys, hys, hsv⟩ := andThen_ok_inv hsv
    cases hsv
    simp only [enumOf, Except.ok.injEq] at hxs
    subst hxs
    simp only [tagOfSet] at hS
    cases hf : findTag b (learnTrue p {}).tags with
    | some t' =>
      rw [hf] at hS; cases hS
      have hp := filterF_mem_true hys y hy
      have hpt := learnTrue_sound (env.push b (.val y)) p {} (asBool_ok_true hp)
        (holds_empty _)
      have := hpt.2.1 _ (findTag_mem hf)
      simpa [eval, lookupVar, Env.push, find?, Binding.force, andThen] using this
    | none =>
      rw [hf] at hS
      simp only at hS
      exact ihD env dv ds t hS hdv hds y (filterF_sub _ ds ys hys y hy)
  | _ => intro env sv xs t hS; simp [tagOfSet] at hS

/-- R8 from a binder domain (enter_binder, facts.rs:344-350): in the body of a binder over a set
with a known tag, the binder has that tag. -/
theorem rule_R8_binder (env : Env) (x : String) (S : Expr) (t : String) (sv : Value)
    (xs : List Value) (y : Value) (hS : tagOfSet S = some t) (hsv : eval env S = .ok sv)
    (hxs : enumOf env.ord sv = .ok xs) (hy : y ∈ xs) :
    eval (env.push x (.val y)) (.field (.var x) "tag") = .ok (.str t) := by
  have := tagOfSet_sound S env sv xs t hS hsv hxs y hy
  simpa [eval, lookupVar, Env.push, find?, Binding.force, andThen] using this

end Emitter
