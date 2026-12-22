import Facts

set_option linter.unusedSimpArgs false
set_option autoImplicit false

/-!
# R11: `(k :> e) @@ m` to `[m EXCEPT ![k] = e]` (passes/simplify/rewrite.rs:136-157)

The Rust rewrites the override when the path proved `k \in DOMAIN m` (`member_text`,
`known.proved`) and `table(m)` holds (`rewrite.rs:188-193`). It also rewrites
`DOMAIN m = {}` to `FALSE` when the path knows that `m` has a key.

What the theorem keeps. The 2 sides evaluate in a different order: the left evaluates `k`, `e`,
then `m`; the right evaluates `m`, `k`, then `e`. The fact `k \in DOMAIN m` says that `k` and `m`
gave values, so only `e` can fail, and both sides then fail with the failure of `e`. When both
give a value, the entries are the same up to their order in the list: the left puts `k` first
(TLC.java:310-335), the right keeps it in place (FcnRcdValue.java:345-360). A function in TLC is
the same value for both orders (FcnRcdValue.normalize), so the theorem states a permutation.

Side conditions of this theorem and their relation to the Rust checks:

- `Forced`: each entry of `m` gives a value. `@@` forces both functions (TLC.java:304-307);
  `EXCEPT` reads only the entry at `k`. The Rust requires `table(m)` to exclude lazy maps
  (`simplify.rs:132-164`). This file does not prove that this Rust check establishes
  `Forced`. Without the premise the left can fail when the right does not: the `lazyMap`
  example in `Examples.lean`.
- `PlainKeys`: TLC equality on the keys is equality of the values, and fails on no key. This holds
  for integer and string keys. For a key that is a set, 2 lists can be the same TLC value, and the
  theorem does not cover it. The rewrite has no explicit `PlainKeys` check.
-/

namespace Emitter

attribute [local instance] Classical.propDecidable

/-- The keys of `m` compare with `k` without failure, and TLC equality is equality. Each key
occurs once (a function). -/
def PlainKeys (kv : Value) (es : List (Value × Except Failure Value)) : Prop :=
  (∀ p ∈ es, (p.1 = kv → veq p.1 kv = .ok true ∧ veq kv p.1 = .ok true) ∧
      (p.1 ≠ kv → veq p.1 kv = .ok false ∧ veq kv p.1 = .ok false)) ∧
    (es.map Prod.fst).Nodup

/-- Each entry of the function gives a value. -/
def Forced (es : List (Value × Except Failure Value)) : Prop := ∃ xs, forceAll es = .ok xs

/-- The side condition of R11: the path proved `k \in DOMAIN m`, with
`PlainKeys` and `Forced`. The relation to Rust's checks is not proved here (see the header). -/
def R11Side (env : Env) (k m : Expr) : Prop :=
  eval env (.mem k (.domain m)) = .ok (.bool true) ∧
    ∀ kv es, eval env k = .ok kv → eval env m = .ok (.fn es) → PlainKeys kv es ∧ Forced es

/-- What R11 keeps: the same failure, or 2 functions with the same entries. -/
def SameFn (r₁ r₂ : Result) : Prop :=
  (∃ f, r₁ = .error f ∧ r₂ = .error f) ∨
    ∃ A B, r₁ = .ok (.fn A) ∧ r₂ = .ok (.fn B) ∧ A.Perm B

theorem forceAll_map {es : List (Value × Except Failure Value)} {xs : List (Value × Value)}
    (h : forceAll es = .ok xs) : es = xs.map fun p => (p.1, .ok p.2) := by
  induction es generalizing xs with
  | nil => simp [forceAll] at h; subst h; rfl
  | cons p es ih =>
    obtain ⟨k, r⟩ := p
    simp only [forceAll] at h
    obtain ⟨v, hv, h⟩ := andThen_ok_inv h
    obtain ⟨ys, hys, h⟩ := andThen_ok_inv h
    cases h
    subst hv
    simp [ih hys]

/-- The entry for `k` and its place, as `EXCEPT` finds it; the permutation of the 2 results. -/
theorem r11_lists (kv : Value) (ev : Except Failure Value) :
    ∀ (es : List (Value × Except Failure Value)), PlainKeys kv es → (∃ p ∈ es, p.1 = kv) →
      ∃ i r, findIdx (fun k' => veq k' kv) es = .ok (some (i, kv, r)) ∧ (kv, r) ∈ es ∧
        (es.set i (kv, ev)).Perm ((kv, ev) :: es.filter fun p => !decide (p.1 = kv)) := by
  intro es
  induction es with
  | nil => intro _ h; simp at h
  | cons p es ih =>
    intro hP hin
    have hPs : PlainKeys kv es := by
      refine ⟨fun q hq => hP.1 q (by simp [hq]), ?_⟩
      have := hP.2; simp only [List.map_cons, List.nodup_cons] at this; exact this.2
    obtain ⟨k, r⟩ := p
    by_cases hk : k = kv
    · subst hk
      have hv := (hP.1 (k, r) (by simp)).1 rfl
      refine ⟨0, r, ?_, by simp, ?_⟩
      · simp [findIdx, hv.1, andThen]
      · have hnd : k ∉ es.map Prod.fst := by
          have := hP.2; simp only [List.map_cons, List.nodup_cons] at this; exact this.1
        have hfil : (es.filter fun p => !decide (p.1 = k)) = es := by
          rw [List.filter_eq_self]
          intro q hq
          have : q.1 ≠ k := fun hq1 => hnd (List.mem_map.mpr ⟨q, hq, hq1⟩)
          simp [this]
        simp [List.filter, hfil]
    · have hv := (hP.1 (k, r) (by simp)).2 hk
      have hin' : ∃ p ∈ es, p.1 = kv := by
        obtain ⟨q, hq, hq1⟩ := hin
        simp at hq
        rcases hq with rfl | hq
        · exact absurd hq1 hk
        · exact ⟨q, hq, hq1⟩
      obtain ⟨i, r', hf, hmem, hperm⟩ := ih hPs hin'
      refine ⟨i + 1, r', ?_, List.mem_cons_of_mem _ hmem, ?_⟩
      · simp [findIdx, hv.1, andThen, hf]
      · simp only [List.set_cons_succ, List.filter_cons, hk, decide_false, Bool.not_false,
          if_true]
        exact (List.Perm.cons _ hperm).trans (List.Perm.swap _ _ _)

/-- The filter of `@@`: the entries of `m` whose key is not `k`. -/
theorem r11_filter (kv ev : Value) : ∀ (xs : List (Value × Value)),
    (∀ p ∈ xs, veq kv p.1 = .ok (decide (p.1 = kv))) →
    filterF (fun p => andThen (anyF (fun q => veq q.1 p.1) [(kv, ev)]) fun m => .ok (!m)) xs =
      .ok (xs.filter fun p => !decide (p.1 = kv)) := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons p xs ih =>
    intro h
    have hp := h p (by simp)
    have hr := ih (fun q hq => h q (by simp [hq]))
    simp only [filterF]
    rw [hr]
    simp only [anyF, hp, andThen, List.filter_cons]
    by_cases hpk : p.1 = kv <;> simp [hpk]

/-- The key of `m` that `k \in DOMAIN m` found is `k`. -/
theorem r11_found {kv : Value} {es : List (Value × Except Failure Value)} (hP : PlainKeys kv es)
    (h : anyF (fun y => veq y kv) (es.map Prod.fst) = .ok true) : ∃ p ∈ es, p.1 = kv := by
  obtain ⟨y, hy, hv⟩ := anyF_true h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  refine ⟨p, hp, ?_⟩
  by_cases hk : p.1 = kv
  · exact hk
  · have := ((hP.1 p hp).2 hk).1
    rw [this] at hv; cases hv

/-- R11: where the path proved `k \in DOMAIN m`, `(k :> e) @@ m` and
`[m EXCEPT ![k] = e]` fail with the same failure or give the same function. -/
theorem rule_R11 (env : Env) (k e m : Expr) (h : R11Side env k m) :
    SameFn (eval env (.override (.single k e) m)) (eval env (.except m k e)) := by
  have hmem := h.1
  simp only [eval] at hmem
  obtain ⟨kv, hk, h2⟩ := andThen_ok_inv hmem
  obtain ⟨dv, hd, h3⟩ := andThen_ok_inv h2
  obtain ⟨mv, hm, hd⟩ := andThen_ok_inv hd
  cases mv with
  | fn es =>
    cases hd
    obtain ⟨b, hb, h4⟩ := andThen_ok_inv h3
    cases h4
    simp only [member] at hb
    obtain ⟨hP, xs, hxs⟩ := h.2 kv es hk hm
    have hin := r11_found hP hb
    have hes := forceAll_map hxs
    cases he : eval env e with
    | error f =>
      left
      obtain ⟨i, r, hf, hr, _⟩ := r11_lists kv (.error f) es hP hin
      rw [hes] at hr
      obtain ⟨q, _, hq⟩ := List.mem_map.mp hr
      rw [Prod.mk.injEq] at hq
      obtain ⟨_, hq2⟩ := hq
      subst hq2
      refine ⟨f, ?_, ?_⟩
      · simp [eval, hk, he, andThen]
      · simp [eval, hk, hm, he, hf, andThen]
    | ok ev =>
      right
      obtain ⟨i, r, hf, hr, hperm⟩ := r11_lists kv (.ok ev) es hP hin
      have hr' := hr
      rw [hes] at hr'
      obtain ⟨q, _, hq⟩ := List.mem_map.mp hr'
      rw [Prod.mk.injEq] at hq
      obtain ⟨_, hq2⟩ := hq
      subst hq2
      have hcmp : ∀ p ∈ xs, veq kv p.1 = .ok (decide (p.1 = kv)) := by
        intro p hp
        have hpe : (p.1, Except.ok p.2) ∈ es := by rw [hes]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
        by_cases hpk : p.1 = kv
        · have h2 := ((hP.1 _ hpe).1 hpk).2
          rw [hpk] at h2
          simp [hpk, h2]
        · simp [hpk, ((hP.1 _ hpe).2 hpk).2]
      refine ⟨_, _, ?_, ?_, hperm.symm⟩
      · have hl : eval env (.override (.single k e) m) = overrideV (.fn [(kv, .ok ev)]) (.fn es) := by
          simp [eval, hk, he, hm, andThen]
        rw [hl]
        simp only [overrideV, forceAll, andThen_ok, hxs]
        rw [r11_filter kv ev xs hcmp]
        simp only [andThen_ok, hes, List.filter_map, List.cons_append, List.nil_append, List.map_cons]
        rfl
      · simp [eval, hk, hm, he, hf, andThen]
  | _ => simp [andThen] at hd

/-- R11, the domain test (rewrite.rs:124-132): `DOMAIN m = {}` is `FALSE` where the path knows a
key of `m`. No other condition is needed. -/
theorem rule_R11_domain_empty (env : Env) (K : Known) (m : Expr) (hK : K.Holds env)
    (hm : m ∈ K.nonempty) :
    eval env (.eq (.domain m) .setNil) = eval env (.lit (.bool false)) ∧
      eval env (.ne (.domain m) .setNil) = eval env (.lit (.bool true)) := by
  obtain ⟨es, hes, hne⟩ := hK.2.2 m hm
  cases es with
  | nil => exact absurd rfl hne
  | cons p es =>
    constructor
    · simp [eval, hes, andThen, veq, cmpElems, inclAll, anyF, boolV]
    · simp [eval, hes, andThen, veq, cmpElems, inclAll, anyF, boolV]

end Emitter
