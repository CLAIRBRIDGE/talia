import Talia.Enabled

/-!
# The form of a mapping that makes it onto

`enabled go`
under `maps` is TLA+ `ENABLED`; the code checks the two conditions under which the guard
equals it (`GuardTight` and `MapOnto`, theorem `enabledA_subst`) and refuses where it cannot
prove them. This file backs the check of `MapOnto` by the FORM of the mapping.

The entry state is a function from concrete coordinates `V` to values, each coordinate with
its type `ty`. A coordinate is a plain state or one element of an indexed state. The
abstract state is a function from abstract variables `A` to values. The form: each abstract
variable maps to its own concrete coordinate (`c : A → V`, one to one), and the type of that
coordinate holds each value of the abstract variable's type (`DistinctCoords`).

- M1 (`M1_onto`): the form gives `MapOnto` for every typed action. `M1_needs_type`: a
  concrete coordinate with a smaller type (a ranged state) breaks it.
- M2: a constant mapping, `n = 2 * x`, and `a = x, b = x` are not onto. `n = x // 2` IS
  onto on `Int`: the form check refuses it, so the check is sufficient and not necessary.
- M3 (`M3_guard_is_enabled`): under the form, `GuardTight` and `GuardCovers`, the guard on
  the mapped values equals TLA+ `ENABLED` with the mapping substituted.
-/

set_option linter.unusedSectionVars false

namespace Talia

open Classical

section Form

variable {V A Val : Type}

/-- An entry state: a value for each concrete coordinate, in the type of the coordinate. -/
def EState (ty : V → Val → Prop) : Type := {x : V → Val // ∀ v, ty v (x v)}

/-- The mapping of the form "each abstract variable is one concrete coordinate":
`maps { a = x, b = ys[0] }`. -/
def coordMap {ty : V → Val → Prop} (c : A → V) (x : EState ty) : A → Val := fun a => x.1 (c a)

/-- ASSUMPTION the form of the mapping: two abstract
variables map to two different concrete coordinates, and the type of the coordinate holds
each value of the type of the abstract variable. -/
structure DistinctCoords (c : A → V) (aty : A → Val → Prop) (ty : V → Val → Prop) : Prop where
  distinct : ∀ a b, c a = c b → a = b
  fits : ∀ a v, aty a v → ty (c a) v

/-- ASSUMPTION the action is typed: each next value that it gives to an abstract variable is
in the type of that variable. The type checker of the cell gives it. -/
def Typed (aty : A → Val → Prop) (act : MappedAction (A → Val)) : Prop :=
  ∀ s t, act.rel s t → ∀ a, aty a (t a)

/-- The entry state `x` with the coordinate of each abstract variable set to its value in
`t`. -/
noncomputable def fill (c : A → V) (t : A → Val) (x : V → Val) (v : V) : Val :=
  if h : ∃ a, c a = v then t (Classical.choose h) else x v

/-- `fill` at the coordinate of `a` is the value of `a`. -/
theorem fill_hit {c : A → V} (hinj : ∀ a b, c a = c b → a = b) (t : A → Val) (x : V → Val)
    (a : A) : fill c t x (c a) = t a := by
  have h : ∃ a', c a' = c a := ⟨a, rfl⟩
  show (if h : ∃ a', c a' = c a then t (Classical.choose h) else x (c a)) = t a
  rw [dif_pos h]
  exact congrArg t (hinj _ _ (Classical.choose_spec h))

/-- M1: when each abstract variable maps to its own concrete coordinate, and the type of
that coordinate holds each value of the abstract variable's type, the mapping is onto for
every typed action. -/
theorem M1_onto {c : A → V} {aty : A → Val → Prop} {ty : V → Val → Prop}
    (hF : DistinctCoords c aty ty) (act : MappedAction (A → Val)) (hT : Typed aty act) :
    MapOnto (coordMap (ty := ty) c) act := by
  intro x t hr
  have hty : ∀ v, ty v (fill c t x.1 v) := by
    intro v
    by_cases h : ∃ a, c a = v
    · show ty v (if h : ∃ a, c a = v then t (Classical.choose h) else x.1 v)
      rw [dif_pos h]
      have h1 := hF.fits (Classical.choose h) _ (hT _ _ hr (Classical.choose h))
      rw [Classical.choose_spec h] at h1
      exact h1
    · show ty v (if h : ∃ a, c a = v then t (Classical.choose h) else x.1 v)
      rw [dif_neg h]
      exact x.2 v
  refine ⟨⟨fill c t x.1, hty⟩, ?_⟩
  funext a
  show fill c t x.1 (c a) = t a
  exact fill_hit hF.distinct t x.1 a

/-- `go` on one abstract variable `n`: `require n == 0`, `next { n' = 1 }`. -/
def goUnit : MappedAction (Unit → Nat) :=
  ⟨fun s t => s () = 0 ∧ t () = 1, fun s => s () = 0⟩

/-- M1, the type condition is needed: with `maps { n = x }` and the concrete state
`x: 0..0` (a ranged state, a strict part of the type of `n`), the mapping is one to one on
the coordinates and it is not onto: no entry state shows `n = 1`. -/
theorem M1_needs_type :
    (∀ a b : Unit, id a = id b → a = b) ∧
      ¬ MapOnto (coordMap (ty := fun (_ : Unit) (v : Nat) => v ≤ 0) id) goUnit := by
  refine ⟨fun _ _ h => h, fun h => ?_⟩
  obtain ⟨y, hy⟩ := h ⟨fun _ => 0, fun _ => Nat.le_refl 0⟩ (fun _ => 1) ⟨rfl, rfl⟩
  have h1 : y.1 () = 1 := congrFun hy ()
  have h2 : y.1 () ≤ 0 := y.2 ()
  omega

/-- M3, for the owner: when the mapping has the form of M1, the action is typed, and the
guard is tight and covers the relation, the guard of the action on the mapped values is
TLA+ `ENABLED` of the action with the mapping substituted, in each entry state. The
direction "guard implies ENABLED" uses the form and `GuardTight`; the other direction uses
`GuardCovers`. -/
theorem M3_guard_is_enabled {c : A → V} {aty : A → Val → Prop} {ty : V → Val → Prop}
    (hF : DistinctCoords c aty ty) (act : MappedAction (A → Val)) (hT : Typed aty act)
    (hTight : GuardTight act) (hCov : GuardCovers act) (x : EState ty) :
    enabledA (coordMap c) act x ↔ enabledSubst (coordMap c) act x :=
  ⟨enabledA_subst hTight (M1_onto hF act hT) x, enabledSubst_A hCov x⟩

end Form

/-! ### M2: mappings that the form check refuses -/

/-- `inc` on an integer: `next { n' = n + 1 }`. -/
def incNat : MappedAction Nat := ⟨fun s t => t = s + 1, fun _ => True⟩

/-- The action that sets the pair `(a, b)` to `(1, 2)`. -/
def setPair : MappedAction (Nat × Nat) := ⟨fun _ t => t = (1, 2), fun _ => True⟩

/-- M2 (a): the constant mapping `n = 0` is not onto for `go`. -/
theorem M2_constant : ¬ MapOnto (fun _ : Nat => (0 : Nat)) goOnce := by
  intro h
  obtain ⟨_, hy⟩ := h 0 1 ⟨rfl, rfl⟩
  exact absurd hy (by decide : ¬ (0 : Nat) = 1)

/-- M2 (b): `n = 2 * x` is not onto for `inc`: no `x` gives `n = 1`. -/
theorem M2_double : ¬ MapOnto (fun x : Nat => 2 * x) incNat := by
  intro h
  obtain ⟨y, hy⟩ := h 0 1 rfl
  have hy' : 2 * y = 1 := hy
  omega

/-- M2 (c): `n = x // 2` on `Int` IS onto, for every action: `x = 2 * n` shows `n`. So a
form check that refuses it refuses a mapping that is onto: the check is sufficient, not
necessary. -/
theorem M2_half_onto (act : MappedAction Int) : MapOnto (fun x : Int => x / 2) act := by
  intro _ t _
  refine ⟨2 * t, ?_⟩
  show (2 * t) / 2 = t
  omega

/-- M2 (d): two abstract variables on one concrete coordinate, `a = x, b = x`, are not
onto: the pair `(1, 2)` has no entry state. -/
theorem M2_shared : ¬ MapOnto (fun x : Nat => (x, x)) setPair := by
  intro h
  obtain ⟨y, hy⟩ := h 0 (1, 2) rfl
  have h1 : y = 1 := congrArg Prod.fst hy
  have h2 : y = 2 := congrArg Prod.snd hy
  omega

/-- M2 (e): the same in the model of M1: a mapping of two abstract variables to one
coordinate does not have the form. -/
theorem M2_shared_form (aty : Bool → Nat → Prop) (ty : Unit → Nat → Prop) :
    ¬ DistinctCoords (fun _ : Bool => ()) aty ty :=
  fun h => absurd (h.distinct true false rfl) (by decide)

end Talia
