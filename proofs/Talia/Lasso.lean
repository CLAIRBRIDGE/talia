import Talia.Core

/-!
# One canonical loop for a liveness failure

Engines show different loops for one failure. The lasso
has the shape of `Talia.Fairness.Lasso` (`pre`, then `cyc` repeated).

A liveness failure on a finite system is shown by a lasso: a stem from an initial state,
then a loop. Any set of lassos (`good`: the lassos that show the failure, with the fairness
and the stutter rule of the engine) that is not empty has one least lasso in the order:
shortest stem, then shortest loop, then the states of the stem and the loop compared one by
one with a key on states (`lassoLe`). The least lasso is unique when the key tells any two
states apart (`KeyInjective`). Two engines then report the same lasso when they use the
same key, the same set of lassos (the same states: no view or symmetry that one engine
applies and the other does not), and when each reports the least one.
-/

set_option linter.unusedSectionVars false

namespace Talia

/-- A lasso: the stem `pre`, then the loop `cyc` repeated. The shape of
`Talia.Fairness.Lasso`. -/
structure Lasso (S : Type) where
  pre : List S
  cyc : List S

/-- The lexicographic order on lists of numbers, for lists of one length. -/
def lexLe : List Nat → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexLe as bs)

section Order

variable {S : Type}

/-- The order on lassos: shortest stem, then shortest loop, then the keys of the states of
the stem and the loop, compared one by one. -/
def lassoLe (key : S → Nat) (a b : Lasso S) : Prop :=
  a.pre.length < b.pre.length ∨
    (a.pre.length = b.pre.length ∧
      (a.cyc.length < b.cyc.length ∨
        (a.cyc.length = b.cyc.length ∧
          lexLe ((a.pre ++ a.cyc).map key) ((b.pre ++ b.cyc).map key))))

/-- ASSUMPTION the key on states tells any two states apart: it is computed from the value
of the state, the same on each engine, and no two states share a key. -/
def KeyInjective (key : S → Nat) : Prop := ∀ s t, key s = key t → s = t

/-- A least element of a non-empty set of numbers. -/
theorem nat_least {P : Nat → Prop} (h : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have hall : ∀ n, ∀ m, m < n → ¬ P m := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
      intro m hm hp
      by_cases hlt : m < k
      · exact ih m hlt hp
      · have e : m = k := by omega
        subst e
        exact hn ⟨m, hp, fun b hb => Classical.byContradiction fun hmb =>
          ih b (by omega) hb⟩
  obtain ⟨a, ha⟩ := h
  exact hall (a + 1) a (by omega) ha

/-- A least list in `lexLe` among the lists of length `n` in a non-empty set. -/
theorem lex_least (n : Nat) (Q : List Nat → Prop) (h : ∃ l, l.length = n ∧ Q l) :
    ∃ l, l.length = n ∧ Q l ∧ ∀ l', l'.length = n → Q l' → lexLe l l' := by
  induction n generalizing Q with
  | zero =>
    obtain ⟨l, hl, hq⟩ := h
    refine ⟨l, hl, hq, fun l' _ _ => ?_⟩
    cases l with
    | nil => trivial
    | cons _ _ => exact absurd hl (by simp)
  | succ k ih =>
    obtain ⟨a0, ⟨t, ht, hq⟩, ha0⟩ :=
      nat_least (P := fun a => ∃ t : List Nat, t.length = k ∧ Q (a :: t)) (by
        obtain ⟨l, hl, hq⟩ := h
        cases l with
        | nil => exact absurd hl (by simp)
        | cons a t => exact ⟨a, t, by simpa using hl, hq⟩)
    obtain ⟨t0, ht0, hq0, hmin⟩ := ih (fun t => Q (a0 :: t)) ⟨t, ht, hq⟩
    refine ⟨a0 :: t0, by simp [ht0], hq0, fun l' hl' hq' => ?_⟩
    cases l' with
    | nil => exact absurd hl' (by simp)
    | cons b t' =>
      have hlen : t'.length = k := by simpa using hl'
      have hle : a0 ≤ b := ha0 b ⟨t', hlen, hq'⟩
      by_cases hab : a0 < b
      · exact Or.inl hab
      · have e : a0 = b := by omega
        subst e
        exact Or.inr ⟨rfl, hmin t' hlen hq'⟩

/-- `lexLe` in both directions on two lists of one length gives equal lists. -/
theorem lex_antisymm : ∀ (l l' : List Nat), l.length = l'.length → lexLe l l' → lexLe l' l →
    l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => absurd h (by simp)
  | _ :: _, [], h, _, _ => absurd h (by simp)
  | a :: as, b :: bs, h, h1, h2 => by
    have hl : as.length = bs.length := by simpa using h
    rcases h1 with h1 | ⟨e1, h1⟩
    · rcases h2 with h2 | ⟨e2, _⟩
      · omega
      · omega
    · rcases h2 with h2 | ⟨_, h2⟩
      · omega
      · rw [e1, lex_antisymm as bs hl h1 h2]

/-- An injective key gives an injective map on lists. -/
theorem map_key_inj {key : S → Nat} (hK : KeyInjective key) :
    ∀ (l l' : List S), l.map key = l'.map key → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hK a b h.1, map_key_inj hK as bs h.2]

/-- A non-empty set of lassos has a least lasso in `lassoLe`. No assumption on the key. -/
theorem lasso_least (key : S → Nat) (good : Lasso S → Prop) (h : ∃ l, good l) :
    ∃ l, good l ∧ ∀ l', good l' → lassoLe key l l' := by
  obtain ⟨s0, ⟨l1, hg1, hs1⟩, hs0⟩ :=
    nat_least (P := fun s => ∃ l, good l ∧ l.pre.length = s) (let ⟨l, hl⟩ := h; ⟨_, l, hl, rfl⟩)
  obtain ⟨c0, ⟨l2, hg2, hs2, hc2⟩, hc0⟩ :=
    nat_least (P := fun c => ∃ l, good l ∧ l.pre.length = s0 ∧ l.cyc.length = c)
      ⟨_, l1, hg1, hs1, rfl⟩
  let Q := fun k : List Nat =>
    ∃ l, good l ∧ l.pre.length = s0 ∧ l.cyc.length = c0 ∧ (l.pre ++ l.cyc).map key = k
  obtain ⟨k0, _, ⟨l0, hg0, hs, hc, hk⟩, hkmin⟩ :=
    lex_least (s0 + c0) Q ⟨_, by simp [hs2, hc2], l2, hg2, hs2, hc2, rfl⟩
  refine ⟨l0, hg0, fun l' hg' => ?_⟩
  have h1 : s0 ≤ l'.pre.length := hs0 _ ⟨l', hg', rfl⟩
  by_cases hlt : l0.pre.length < l'.pre.length
  · exact Or.inl hlt
  · have es : l'.pre.length = s0 := by omega
    have h2 : c0 ≤ l'.cyc.length := hc0 _ ⟨l', hg', es, rfl⟩
    refine Or.inr ⟨by omega, ?_⟩
    by_cases hlt2 : l0.cyc.length < l'.cyc.length
    · exact Or.inl hlt2
    · have ec : l'.cyc.length = c0 := by omega
      refine Or.inr ⟨by omega, ?_⟩
      rw [hk]
      exact hkmin _ (by simp [es, ec]) ⟨l', hg', es, ec, rfl⟩

/-- With an injective key, the least lasso is unique: two engines that report the least
lasso of the same set report the same lasso. -/
theorem lasso_least_unique {key : S → Nat} (hK : KeyInjective key) {good : Lasso S → Prop}
    {a b : Lasso S} (ha : good a ∧ ∀ l', good l' → lassoLe key a l')
    (hb : good b ∧ ∀ l', good l' → lassoLe key b l') : a = b := by
  have h1 := ha.2 b hb.1
  have h2 := hb.2 a ha.1
  have es : a.pre.length = b.pre.length := by
    rcases h1 with h1 | ⟨e, _⟩ <;> rcases h2 with h2 | ⟨e2, _⟩ <;> omega
  have ec : a.cyc.length = b.cyc.length := by
    rcases h1 with h1 | ⟨_, h1 | ⟨e, _⟩⟩ <;> rcases h2 with h2 | ⟨_, h2 | ⟨e2, _⟩⟩ <;> omega
  have hl1 : lexLe ((a.pre ++ a.cyc).map key) ((b.pre ++ b.cyc).map key) := by
    rcases h1 with h1 | ⟨_, h1 | ⟨_, h1⟩⟩
    · omega
    · omega
    · exact h1
  have hl2 : lexLe ((b.pre ++ b.cyc).map key) ((a.pre ++ a.cyc).map key) := by
    rcases h2 with h2 | ⟨_, h2 | ⟨_, h2⟩⟩
    · omega
    · omega
    · exact h2
  have hm := lex_antisymm _ _ (by simp [es, ec]) hl1 hl2
  have happ := map_key_inj hK _ _ hm
  obtain ⟨hp, hc⟩ := List.append_inj happ es
  cases a
  cases b
  simp only at hp hc
  rw [hp, hc]

/-- Two engines with the same key, the same set of lassos and the least lasso report the
same lasso. -/
theorem engines_agree {key : S → Nat} (hK : KeyInjective key) (good : Lasso S → Prop)
    (h : ∃ l, good l) :
    ∃ l, good l ∧ ∀ l', good l' → lassoLe key l l' ∧
      ((∀ m, good m → lassoLe key l' m) → l' = l) := by
  obtain ⟨l, hg, hmin⟩ := lasso_least key good h
  exact ⟨l, hg, fun l' hg' =>
    ⟨hmin l' hg', fun hmin' => lasso_least_unique hK ⟨hg', hmin'⟩ ⟨hg, hmin⟩⟩⟩

end Order

/-- The key must tell states apart: with a key that gives 0 to every state (an order by
something that two states share, such as a view value or a hash class), two different
lassos are both least, so two engines can report different lassos. -/
theorem same_key_two_least :
    let a : Lasso Bool := ⟨[], [true]⟩
    let b : Lasso Bool := ⟨[], [false]⟩
    let good := fun l : Lasso Bool => l = a ∨ l = b
    a ≠ b ∧ (∀ l, good l → lassoLe (fun _ => 0) a l) ∧ (∀ l, good l → lassoLe (fun _ => 0) b l) := by
  intro a b good
  refine ⟨fun h => absurd (congrArg (fun l => l.cyc) h) (by decide), ?_, ?_⟩ <;>
  · intro l hl
    rcases hl with e | e <;> subst e <;>
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, trivial⟩⟩⟩

end Talia
