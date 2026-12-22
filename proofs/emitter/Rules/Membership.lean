import Simplify
import Maps

set_option linter.unusedSimpArgs false
set_option autoImplicit false

/-!
# R3: a type check as `\in` of a set (passes/membership.rs, membership/sets.rs, membership/forms.rs)

TLC tests `\in` of a record set, a function set and a union in Java. Each
theorem here says when the predicate form and the set form give the same result.

The Rust builds the set from the static type (`complete`, `complete_fields`). Several side
conditions below are facts about Talia values of a static type that the model does not derive:
a member test of a typed value in a set of its type gives a Boolean (no failure), and TLC
equality on map keys and on scalars is equality. The theorems take them as hypotheses, named
`Typed...`; they are "checked by a different argument".

Not proved here: R3e when one of the sets is an enumerated set or an interval (TLC then builds the
union at once, `SetEnumValue.cup`); R3g when the type set is `BOOLEAN` or an enum (an enumerated
set); R3a for more than 2 fields; R3b for more than 2 variants.
-/

namespace Emitter

theorem asBool_boolV (r : Except Failure Bool) : asBool (boolV r) = r := by
  cases r <;> rfl

/-! ## R3a: `x.f \in A /\ x.g \in B` is `x \in [f: A, g: B]` -/

/-- R3a for a record with the 2 fields `f` and `g`, in either order in the value. `A` and `B`
are total, and the member tests give Booleans. The names must have 2 places in TLC's order. -/
theorem rule_R3a (env : Env) (x A B : Expr) (f g : String) (a b av bv : Value) (p q : Bool)
    (hx : eval env x = .ok (.fn [(.str f, .ok a), (.str g, .ok b)]) ∨
      eval env x = .ok (.fn [(.str g, .ok b), (.str f, .ok a)]))
    (hfg : f ≠ g) (hord : env.ord f ≠ env.ord g)
    (hA : eval env A = .ok av) (hB : eval env B = .ok bv)
    (hma : member env.ord a av = .ok p) (hmb : member env.ord b bv = .ok q) :
    eval env (.and (.mem (.field x f) A) (.mem (.field x g) B)) =
        eval env (.mem x (.recSetCons f A (.recSetCons g B .recSetNil))) ∧
      eval env (.mem x (.recSetCons f A (.recSetCons g B .recSetNil))) =
        .ok (.bool (p && q)) := by
  have hgf : g ≠ f := fun h => hfg h.symm
  have hl : ∀ hx' : eval env x = .ok (.fn [(.str f, .ok a), (.str g, .ok b)]) ∨
      eval env x = .ok (.fn [(.str g, .ok b), (.str f, .ok a)]),
      eval env (.and (.mem (.field x f) A) (.mem (.field x g) B)) = .ok (.bool (p && q)) := by
    intro hx'
    rcases hx' with h | h <;>
    · cases p <;> simp [eval, h, hA, hB, hma, hmb, fieldV, findBy, veq, andThen, boolV, asBool, hfg,
        hgf]
  refine ⟨(hl hx).trans ?_, ?_⟩ <;>
  · rcases hx with h | h <;>
    · by_cases hle : env.ord f ≤ env.ord g
      · have hlt : ¬ env.ord g ≤ env.ord f := by omega
        cases p <;> cases q <;>
          simp [eval, h, hA, hB, hma, hmb, member, forceAll, asFields, sortByOrd, insertByOrd,
            recFields, andThen, boolV, hle, hlt, hfg, hgf]
      · have hlt : env.ord g ≤ env.ord f := by omega
        cases p <;> cases q <;>
          simp [eval, h, hA, hB, hma, hmb, member, forceAll, asFields, sortByOrd, insertByOrd,
            recFields, andThen, boolV, hle, hlt, hfg, hgf]

/-! ## R3d: `\A x \in s: x \in T` is `s \subseteq T` -/

/-- R3d: `T` is total and does not read `x`. -/
theorem rule_R3d (env : Env) (x : String) (s T : Expr) (tv : Value) (hT : eval env T = .ok tv)
    (hx : x ∉ T.fv) : eval env (.all x s (.mem (.var x) T)) = eval env (.subseteq s T) := by
  have hbody : (fun v => asBool (eval (env.push x (.val v)) (.mem (.var x) T))) =
      fun v => member env.ord v tv := by
    funext v
    have hT' : eval (env.push x (.val v)) T = .ok tv := (eval_push_fresh T env x _ hx).trans hT
    simp only [eval, lookupVar, Env.push, find?, if_true, Binding.force, andThen_ok]
    rw [show ({ env with locals := (x, Binding.val v) :: env.locals } : Env) = env.push x (.val v)
      from rfl, hT', andThen_ok, asBool_boolV]
  conv => lhs; rw [eval]
  rw [hbody]
  conv => rhs; rw [eval]
  cases hs : eval env s with
  | error e => rfl
  | ok sv =>
    simp only [andThen_ok, hT]
    cases enumOf env.ord sv <;> rfl

/-! ## R3e: `x \in A \/ x \in B` is `x \in A \cup B` -/

/-- R3e for 2 sets that TLC keeps lazy in a union (a record set, a function set, `Int`,
`STRING`, a union): `SetCupValue.member` tests `A`, then `B` (SetCupValue.java:64-72). `B` is
total. -/
theorem rule_R3e (env : Env) (x A B : Expr) (av bv : Value) (hA : eval env A = .ok av)
    (hB : eval env B = .ok bv) (hra : reducible av = false) (hrb : reducible bv = false) :
    eval env (.or (.mem x A) (.mem x B)) = eval env (.mem x (.cup A B)) := by
  cases hx : eval env x with
  | error e => simp [eval, hx, andThen, asBool, boolV]
  | ok xv =>
    have hc : cupV env.ord av bv = .ok (.cup av bv) := by simp [cupV, hra, hrb]
    cases hm : member env.ord xv av with
    | error e => simp [eval, hx, hA, hB, hc, member, hm, andThen, asBool, boolV]
    | ok t =>
      cases t
      · cases hmb : member env.ord xv bv with
        | error e => simp [eval, hx, hA, hB, hc, member, hm, hmb, andThen, asBool, boolV]
        | ok b => simp [eval, hx, hA, hB, hc, member, hm, hmb, andThen, asBool, boolV]
      · simp [eval, hx, hA, hB, hc, member, hm, andThen, asBool, boolV]

/-! ## R3f: `f(x)` with `f(p) == p \in T` is `x \in T` -/

/-- R3f: R1 for a body that is a member test. `T` does not read `p`. -/
theorem rule_R3f (env : Env) (f p : String) (x T : Expr)
    (hdef : DefinedAs env f p (.mem (.var p) T)) (hside : R1Side env p x (.mem (.var p) T))
    (hp : p ∉ T.fv) : eval env (.call f x) = eval env (.mem x T) := by
  rw [rule_R1 env f p x _ hdef hside]
  have hcap : ∀ y ∈ (Expr.mem (.var p) T).binders, y ∉ x.fv := hside.2
  rw [eval_subst p x _ env hcap]
  simp only [eval]
  rw [eval_push_fresh T env p _ hp]
  simp [lookupVar, Env.push, find?, thunk, Binding.force, env_at_self]

/-! ## R3g: `y # c` is `y \in T \ {c}` -/

/-- R3g for a type set that TLC keeps lazy in a difference (`Int`, `STRING`):
`SetDiffValue.member` (SetDiffValue.java:58-66). `c` and `T` are total, `y` is in `T` by its
type, and equality of the 2 values gives the same Boolean both ways. -/
theorem rule_R3g (env : Env) (y c T : Expr) (v cv tv : Value) (b : Bool)
    (hy : eval env y = .ok v) (hc : eval env c = .ok cv) (hT : eval env T = .ok tv)
    (hr : reducible tv = false) (hmem : member env.ord v tv = .ok true)
    (hvc : veq v cv = .ok b) (hcv : veq cv v = .ok b) :
    eval env (.ne y c) = eval env (.mem y (.diff T (.setCons c .setNil))) := by
  have hd : diffV env.ord tv (.set [cv]) = .ok (.diff tv (.set [cv])) := by simp [diffV, hr]
  simp [eval, hy, hc, hT, hd, member, hmem, anyF, hvc, hcv, andThen, boolV]
  cases b <;> rfl

/-! ## R3b: a `CASE` on the tag is `\in` of a union of record sets -/

/-- `x.tag = "t"`. -/
def tagIs (x : Expr) (t : String) : Expr := .eq (.field x "tag") (.lit (.str t))

/-- TLC's sort puts `tag` first when its place is below each other name (`sortByOrd`). -/
theorem insertByOrd_head {α : Type} (ord : String → Nat) (p : String × α) (l : List (String × α))
    (h : ∀ q ∈ l, ord p.1 ≤ ord q.1) : insertByOrd ord p l = p :: l := by
  cases l with
  | nil => rfl
  | cons q l =>
    have := h q (by simp)
    simp [insertByOrd, this]

theorem mem_insertByOrd {α : Type} (ord : String → Nat) (p : String × α) (l : List (String × α))
    (q : String × α) (hq : q ∈ insertByOrd ord p l) : q = p ∨ q ∈ l := by
  induction l with
  | nil => simp [insertByOrd] at hq; exact Or.inl hq
  | cons r l ih =>
    simp only [insertByOrd] at hq
    split at hq
    · simpa using hq
    · simp at hq
      rcases hq with rfl | hq
      · exact Or.inr (by simp)
      · rcases ih hq with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])

theorem mem_sortByOrd {α : Type} (ord : String → Nat) (l : List (String × α)) (q : String × α)
    (hq : q ∈ sortByOrd ord l) : q ∈ l := by
  induction l with
  | nil => simp [sortByOrd] at hq
  | cons p l ih =>
    simp only [sortByOrd] at hq
    rcases mem_insertByOrd ord p _ q hq with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (ih h)

theorem sortByOrd_first {α : Type} (ord : String → Nat) (n : String) (l : List (String × α))
    (v : α) (hv : (n, v) ∈ l) (hmin : ∀ q ∈ l, q ≠ (n, v) → ord n < ord q.1) :
    ∃ rest, sortByOrd ord l = (n, v) :: rest := by
  induction l with
  | nil => simp at hv
  | cons p l ih =>
    simp only [sortByOrd]
    by_cases hp : p = (n, v)
    · subst hp
      refine ⟨sortByOrd ord l, insertByOrd_head ord _ _ ?_⟩
      intro q hq
      have hql := mem_sortByOrd ord l q hq
      by_cases hqe : q = (n, v)
      · subst hqe; exact Nat.le_refl _
      · exact Nat.le_of_lt (hmin q (by simp [hql]) hqe)
    · have hvl : (n, v) ∈ l := by
        simp at hv; rcases hv with h | h
        · exact absurd h.symm hp
        · exact h
      obtain ⟨rest, hr⟩ := ih hvl (fun q hq hne => hmin q (by simp [hq]) hne)
      rw [hr]
      have hlt := hmin p (by simp) hp
      refine ⟨insertByOrd ord p rest, ?_⟩
      simp [insertByOrd, Nat.not_le.mpr hlt]

/-- A record whose tag is `t`, tested in a record set whose tag is `{d}`, with `tag` first in
TLC's order on both: the test is `FALSE` at the first name, and reads no other field. -/
theorem member_other_tag (ord : String → Nat) (es : List (Value × Except Failure Value))
    (gs : List (Value × Value)) (xs xrest : List (String × Value)) (drest : List (String × Value))
    (t d : String) (hf : forceAll es = .ok gs) (hx : asFields gs = some xs)
    (hsort : sortByOrd ord xs = ("tag", .str t) :: xrest) (htd : t ≠ d) :
    member ord (.fn es) (.recSet (("tag", .set [.str d]) :: drest)) = .ok false := by
  simp only [member, hf, andThen_ok, hx, hsort]
  split
  · simp [recFields, member, anyF, veq, andThen, Ne.symm htd]
  · rfl

/-- What R3b needs of a record and its 2 record sets: `tag` is the first name in TLC's order. -/
def TagFirst (ord : String → Nat) (es : List (Value × Except Failure Value)) (t : String)
    (rc rd : List (String × Value)) (c d : String) : Prop :=
  ∃ gs xs xrest crest drest, forceAll es = .ok gs ∧ asFields gs = some xs ∧
    sortByOrd ord xs = ("tag", .str t) :: xrest ∧ rc = ("tag", .set [.str c]) :: crest ∧
    rd = ("tag", .set [.str d]) :: drest

theorem member_cup (ord : String → Nat) (x a b : Value) :
    member ord x (.cup a b) = andThen (member ord x a) fun t =>
      if t then .ok true else member ord x b := by
  simp [member]

/-- R3b for 2 variants `c` and `d`: `CASE x.tag = c -> x \in Rc [] x.tag = d
-> x \in Rd` is `x \in Rc \cup Rd`, when the tag of `x` is `c` or `d`, the record sets are total,
and `tag` sorts first in TLC's order. -/
theorem rule_R3b (env : Env) (x Rc Rd : Expr) (c d t : String) (es : List (Value × Except Failure Value))
    (rc rd : List (String × Value)) (hcd : c ≠ d) (hx : eval env x = .ok (.fn es))
    (htag : fieldV (.fn es) "tag" = .ok (.str t)) (ht : t = c ∨ t = d)
    (hRc : eval env Rc = .ok (.recSet rc)) (hRd : eval env Rd = .ok (.recSet rd))
    (hfirst : TagFirst env.ord es t rc rd c d) :
    eval env (.case (tagIs x c) (.mem x Rc) (.case (tagIs x d) (.mem x Rd) .caseEnd)) =
      eval env (.mem x (.cup Rc Rd)) := by
  have hcup : cupV env.ord (.recSet rc) (.recSet rd) = .ok (.cup (.recSet rc) (.recSet rd)) := by
    simp [cupV, reducible]
  have hdc : d ≠ c := fun h => hcd h.symm
  have hfield : eval env (.field x "tag") = .ok (.str t) := by
    simp only [eval, hx, andThen_ok]; exact htag
  obtain ⟨gs, xs, xrest, crest, drest, hforced, hfields, hsorted, hsetC, hsetD⟩ := hfirst
  have hR : eval env (.mem x (.cup Rc Rd)) =
      boolV (member env.ord (.fn es) (.cup (.recSet rc) (.recSet rd))) := by
    have h1 : eval env (.cup Rc Rd) = .ok (.cup (.recSet rc) (.recSet rd)) := by
      rw [eval, hRc, andThen_ok, hRd, andThen_ok, hcup]
    rw [eval, hx, andThen_ok, h1, andThen_ok]
  have hmc : eval env (.mem x Rc) = boolV (member env.ord (.fn es) (.recSet rc)) := by
    rw [eval, hx, andThen_ok, hRc, andThen_ok]
  have hmd : eval env (.mem x Rd) = boolV (member env.ord (.fn es) (.recSet rd)) := by
    rw [eval, hx, andThen_ok, hRd, andThen_ok]
  rw [hR, member_cup]
  rcases ht with rfl | rfl
  · -- the tag is `c`: the left tests `Rc`; the right tests `Rc`, then `Rd`, which is `FALSE`
    have hoff : member env.ord (.fn es) (.recSet rd) = .ok false := by
      rw [hsetD]
      exact member_other_tag env.ord es gs xs xrest drest t d hforced hfields hsorted hcd
    have hl : eval env (tagIs x t) = .ok (.bool true) := by
      simp only [tagIs]; rw [eval, hfield]; simp [eval, veq, andThen, boolV]
    rw [eval, hl]
    simp only [asBool, andThen_ok, if_true, hmc, hoff]
    cases member env.ord (.fn es) (.recSet rc) with
    | error e => rfl
    | ok b => cases b <;> rfl
  · -- the tag is `d`: the left tests `Rd`; on the right the test of `Rc` is `FALSE`
    have hoff : member env.ord (.fn es) (.recSet rc) = .ok false := by
      rw [hsetC]
      exact member_other_tag env.ord es gs xs xrest crest t c hforced hfields hsorted hdc
    have hl1 : eval env (tagIs x c) = .ok (.bool false) := by
      simp only [tagIs]; rw [eval, hfield]; simp [eval, veq, andThen, boolV, hdc]
    have hl2 : eval env (tagIs x t) = .ok (.bool true) := by
      simp only [tagIs]; rw [eval, hfield]; simp [eval, veq, andThen, boolV]
    rw [eval, hl1]
    simp only [asBool, andThen_ok, Bool.false_eq_true, if_false]
    rw [eval, hl2]
    simp only [asBool, andThen_ok, if_true, hmd, hoff]
    rfl

/-! ## R3c: `DOMAIN f = S /\ \A k \in S: f[k] \in T` is `f \in [S -> T]` -/

/-- What `DOMAIN f = S` means for keys where TLC equality is equality: `S` enumerates keys of
`f`, and each entry of `f` is found by a key of `S`. -/
def DomainIs (ord : String → Nat) (es : List (Value × Except Failure Value))
    (gs : List (Value × Value)) (sv : Value) : Prop :=
  ∃ ks, enumOf ord sv = .ok ks ∧
    (∀ kv ∈ ks, ∃ v, findBy (fun k' => veq k' kv) es = .ok (some (.ok v)) ∧ (kv, v) ∈ gs) ∧
    ∀ p ∈ gs, ∃ kv ∈ ks, findBy (fun k' => veq k' kv) es = .ok (some (.ok p.2))

theorem allF_eq_of_iff {α β : Type} (f : α → Except Failure Bool) (g : β → Except Failure Bool)
    (xs : List α) (ys : List β) (hf : ∀ x ∈ xs, ∃ b, f x = .ok b) (hg : ∀ y ∈ ys, ∃ b, g y = .ok b)
    (h : (∀ x ∈ xs, f x = .ok true) ↔ (∀ y ∈ ys, g y = .ok true)) : allF f xs = allF g ys := by
  obtain ⟨b1, h1⟩ := allF_ok_bool f xs hf
  obtain ⟨b2, h2⟩ := allF_ok_bool g ys hg
  rw [h1, h2]
  have e1 := allF_true_iff f xs hf
  have e2 := allF_true_iff g ys hg
  cases b1 <;> cases b2
  · rfl
  · have := e1.mpr (h.mpr (e2.mp h2)); rw [h1] at this; cases this
  · have := e2.mpr (h.mp (e1.mp h1)); rw [h2] at this; cases this
  · rfl

/-- R3c. `f` is a map that TLC holds evaluated (`Forced`, the same value with
`KeepLazy`), `S` and `T` are total, `k` is read by neither, equality of the 2 domains gives the
same Boolean both ways, and each value of `f` gives a Boolean in `T` (its type). -/
theorem rule_R3c (env : Env) (f S T : Expr) (k : String) (es : List (Value × Except Failure Value))
    (gs : List (Value × Value)) (sv tv : Value) (d : Bool)
    (hf : eval env f = .ok (.fn es)) (hfk : eval { env with keepLazy := true } f = .ok (.fn es))
    (hforce : forceAll es = .ok gs) (hS : eval env S = .ok sv) (hT : eval env T = .ok tv)
    (hkf : k ∉ f.fv) (hkT : k ∉ T.fv)
    (hd1 : veq (.set (es.map Prod.fst)) sv = .ok d) (hd2 : veq sv (.set (gs.map Prod.fst)) = .ok d)
    (hdom : d = true → DomainIs env.ord es gs sv)
    (htyped : ∀ p ∈ gs, ∃ b, member env.ord p.2 tv = .ok b) :
    eval env (.and (.eq (.domain f) S) (.all k S (.mem (.apply f (.var k)) T))) =
      eval env (.mem f (.fnSet S T)) := by
  have hes := forceAll_map hforce
  cases d
  · simp [eval, hf, hS, hT, hd1, hd2, member, hforce, andThen, boolV, asBool]
  · obtain ⟨ks, henum, hfound, hcover⟩ := hdom rfl
    have hbody : ∀ kv, eval (env.push k (.val kv)) (.mem (.apply f (.var k)) T) =
        boolV (andThen (applyV (.fn es) kv) fun v => member env.ord v tv) := by
      intro kv
      have h1 : eval { env.push k (.val kv) with keepLazy := true } f = .ok (.fn es) := by
        have := eval_push_fresh f { env with keepLazy := true } k (.val kv) hkf
        exact this.trans hfk
      have h2 : eval (env.push k (.val kv)) T = .ok tv := (eval_push_fresh T env k _ hkT).trans hT
      simp only [eval]
      rw [h1, h2]
      simp [lookupVar, Env.push, find?, Binding.force, andThen]
      cases applyV (.fn es) kv <;> rfl
    have hleft : eval env (.all k S (.mem (.apply f (.var k)) T)) =
        boolV (allF (fun kv => andThen (applyV (.fn es) kv) fun v => member env.ord v tv) ks) := by
      rw [eval, hS, andThen_ok, henum, andThen_ok]
      congr 1
      congr 1
      funext kv
      rw [hbody kv, asBool_boolV]
    have happly : ∀ kv ∈ ks, ∃ v, applyV (.fn es) kv = .ok v ∧ (kv, v) ∈ gs := by
      intro kv hkv
      obtain ⟨v, hv, hm⟩ := hfound kv hkv
      exact ⟨v, by simp [applyV, hv, andThen], hm⟩
    have heq : allF (fun kv => andThen (applyV (.fn es) kv) fun v => member env.ord v tv) ks =
        allF (fun v => member env.ord v tv) (gs.map Prod.snd) := by
      apply allF_eq_of_iff
      · intro kv hkv
        obtain ⟨v, hv, hm⟩ := happly kv hkv
        obtain ⟨b, hb⟩ := htyped _ hm
        exact ⟨b, by simp [hv, andThen, hb]⟩
      · intro v hv
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        exact htyped p hp
      · constructor
        · intro hall v hv
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
          obtain ⟨kv, hkv, hfb⟩ := hcover p hp
          have := hall kv hkv
          simpa [applyV, hfb, andThen] using this
        · intro hall kv hkv
          obtain ⟨v, hv, hm⟩ := happly kv hkv
          have := hall v (List.mem_map.mpr ⟨(kv, v), hm, rfl⟩)
          simp [hv, andThen, this]
    have hkeys : es.map Prod.fst = gs.map Prod.fst := by rw [hes]; simp
    have hdomeq : eval env (.eq (.domain f) S) = .ok (.bool true) := by
      simp only [eval, hf, hS, andThen_ok, hd1, boolV]
    have hR : eval env (.mem f (.fnSet S T)) =
        boolV (member env.ord (.fn es) (.fnSet sv tv)) := by
      simp only [eval, hf, hS, hT, andThen_ok]
    rw [hR, eval, hdomeq, hleft, heq]
    simp [asBool, boolV, andThen, member, hforce, hd2]
    cases allF (fun v => member env.ord v tv) (gs.map Prod.snd) with
    | error e => rfl
    | ok b => cases b <;> rfl

end Emitter
