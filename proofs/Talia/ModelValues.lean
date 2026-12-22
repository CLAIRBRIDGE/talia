import Talia.Core

/-!
# TLC model values as Talia enum constructors

Rule TR3 ("one enum for two sets") and the enum rules (a), (b), (c) of the importer.

TLC: a model value is an untyped atom; two model values are equal exactly when they have the
same name. A cfg set (`Nodes = {n1, n2}`) or a lone value (`Root = n1`, read here as the set
`{n1}`) holds model values; two sets may hold the same value.

Talia: a value of an enum is a pair (the enum, the constructor). An equality of two values of
one enum compares the constructors. An equality of values of two enums is a type error: the
model is refused before it runs (`teq` gives `none`).

The importer gives each set `i` an enum `grp i` and each model value `v` a constructor
`ctor v`. Option A: one enum for each group of sets that share a value
(`SharedSameEnum`). Then each equality and each membership test keeps its TLC value, or the
model is refused where TLC says FALSE. With one enum per set, the shared value `n1` becomes
two constructors, and a test that TLC finds TRUE is refused or, read as a comparison of the
two constructors, FALSE.
-/

set_option linter.unusedSectionVars false

namespace Talia

section ModelValues

variable {I V E C : Type} [DecidableEq E] [DecidableEq C]

/-- A Talia equality test on enum values: `none` when the two enums differ (a type error, the
model is refused), else whether the constructors are equal. -/
def teq (a b : E × C) : Option Bool :=
  if a.1 = b.1 then some (decide (a.2 = b.2)) else none

/-- The value `v` of set `i` as Talia writes it: the enum of the set and the constructor of
the value. -/
def toEnum (grp : I → E) (ctor : V → C) (i : I) (v : V) : E × C := (grp i, ctor v)

/-- ASSUMPTION two sets that share a model value get one enum (rules (a), (b), (c) of the importer). -/
def SharedSameEnum (mem : I → V → Prop) (grp : I → E) : Prop :=
  ∀ i j v, mem i v → mem j v → grp i = grp j

/-- ASSUMPTION two model values get two constructor names. -/
def NamesApart (ctor : V → C) : Prop := ∀ v w, ctor v = ctor w → v = w

/-- With one enum per group of sets that share a value and distinct constructor names, an
equality of a value of set `i` and a value of set `j` keeps its TLC value, or Talia refuses
the model and TLC says FALSE. -/
theorem group_eq [DecidableEq V] {mem : I → V → Prop} {grp : I → E} {ctor : V → C}
    (hS : SharedSameEnum mem grp) (hN : NamesApart ctor) {i j : I} {v w : V}
    (hv : mem i v) (hw : mem j w) :
    teq (toEnum grp ctor i v) (toEnum grp ctor j w) = some (decide (v = w)) ∨
      (teq (toEnum grp ctor i v) (toEnum grp ctor j w) = none ∧ v ≠ w) := by
  unfold teq toEnum
  by_cases hg : grp i = grp j
  · left
    rw [if_pos hg]
    by_cases hvw : v = w
    · subst hvw
      simp
    · have hc : ctor v ≠ ctor w := fun h => hvw (hN v w h)
      simp [hc, hvw]
  · right
    rw [if_neg hg]
    refine ⟨rfl, fun e => ?_⟩
    subst e
    exact hg (hS i j v hv hw)

/-- With one enum per group, `v \in S_j` for a value `v` of set `i` keeps its TLC value. -/
theorem group_mem {mem : I → V → Prop} {grp : I → E} {ctor : V → C}
    (hS : SharedSameEnum mem grp) (hN : NamesApart ctor) {i j : I} {v : V} (hv : mem i v) :
    (∃ w, mem j w ∧ toEnum grp ctor j w = toEnum grp ctor i v) ↔ mem j v := by
  constructor
  · intro ⟨w, hw, he⟩
    have e : w = v := hN w v (congrArg Prod.snd he)
    rw [← e]
    exact hw
  · intro hj
    refine ⟨v, hj, ?_⟩
    unfold toEnum
    rw [hS j i v hj hv]

/-! ## One enum per set: `Nodes = {n1, n2}`, `Root = n1`

Sets: `false` is `Nodes`, `true` is `Root`. Values: `1` is `n1`, `2` is `n2`. -/

/-- The cfg: `Nodes = {n1, n2}`, `Root = n1`. -/
def nodesRoot : Bool → Nat → Prop
  | true, v => v = 1
  | false, v => v = 1 ∨ v = 2

/-- One enum per set breaks `SharedSameEnum`, and the test `Root = n1 \in Nodes`, TRUE in
TLC, is refused by Talia (two enums) and FALSE when read as a comparison of the two
constructors. -/
theorem per_set_changes :
    ¬ SharedSameEnum nodesRoot id ∧ nodesRoot false 1 ∧
      teq (toEnum id id true 1) (toEnum id id false 1) = none ∧
      ¬ ∃ w, nodesRoot false w ∧ toEnum id id false w = toEnum id id true 1 := by
  refine ⟨fun h => absurd (h true false 1 rfl (Or.inl rfl)) (by decide), Or.inl rfl,
    by decide, fun ⟨_, _, he⟩ => absurd (congrArg Prod.fst he) (by decide : ¬ (false = true))⟩

/-- One enum for the group `{Nodes, Root}` meets `SharedSameEnum`, so `Root \in Nodes` is
TRUE in Talia as in TLC. -/
theorem one_enum_keeps :
    SharedSameEnum nodesRoot (fun _ => ()) ∧
      ∃ w, nodesRoot false w ∧ toEnum (fun _ => ()) id false w = toEnum (fun _ => ()) id true 1 :=
  ⟨fun _ _ _ _ _ => rfl, 1, Or.inl rfl, rfl⟩

end ModelValues

end Talia
