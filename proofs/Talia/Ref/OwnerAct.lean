import Talia.Ref.Owner
import Talia.Ref.ActDepth

/-!
# Stage S2: the owner tests an action of an instance

Limit first. This file holds the check on a property of the owner that tests an action of an
instance (`ownA`) and the check of the stage (`ownChk`, `propS2P`). The formulas `Term.s2a` and
the theorem on their readings `tw_ownerA` are in `ActO.lean` (since the eighteenth part:
`tw_ownerN` uses them as its base, so `a.go` beside `a.P` or beside the name of a formula of
the owner in one property is covered, case D). Not covered: a test under an arm of `if`, in the
body of a `let` or of a quantifier, or a test with arguments.

- `ownA`: the check on a property; `ownChk`, `propS2P`: the check of the stage.
-/

namespace Talia.Ref


/-! ## The check on a property of the owner that tests an action of an instance -/

/-- THE PROPERTIES OF THE OWNER OF STAGE S2 THAT TEST AN ACTION OF AN INSTANCE: a temporal
property of the entry whose body is a formula of `Term.s2a` (a test `a.go`, `!`, `&&`, `||`,
`=>`) and no term of the wider stage (such a term is in `propS2`); the goal is a term of stage
S1 with no primed name. -/
def ownA (e : File) (plans : List Plan) (pr : Property) : Bool :=
  (match pr.kind with
    | .temporal _ =>
      pr.body.s2a e plans (entryCtxOf e) (entryOki plans) &&
        !pr.body.s1 (okX (entryCtxOf e) (entryOki plans)) []
    | _ => false) &&
    pr.goal.s1 (okW (entryCtxOf e) (entryOki plans)) [] && !pr.goal.hasPrime

/-- What `ownA` says. -/
theorem ownA_parts {e : File} {plans : List Plan} {pr : Property} (h : ownA e plans pr = true) :
    ∃ sh, pr.kind = .temporal sh ∧
      pr.body.s2a e plans (entryCtxOf e) (entryOki plans) = true ∧
      pr.body.s1 (okX (entryCtxOf e) (entryOki plans)) [] = false ∧
      pr.goal.s1 (okW (entryCtxOf e) (entryOki plans)) [] = true ∧ pr.goal.hasPrime = false := by
  simp only [ownA, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hk, hgs⟩, hgp⟩ := h
  cases hkk : pr.kind with
  | temporal sh =>
    rw [hkk] at hk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact ⟨sh, rfl, hk.1, hk.2, hgs, hgp⟩
  | invariant =>
    rw [hkk] at hk
    cases hk
  | reach =>
    rw [hkk] at hk
    cases hk
  | refused r =>
    rw [hkk] at hk
    cases hk

/-- A property of the owner of stage S2 that reads a step invariant of an instance (`ownS`) or
tests an action of an instance (`ownA`): the check that `talia-ref --stage` counts with. -/
def ownSA (e : File) (plans : List Plan) (pr : Property) : Bool :=
  ownS e plans pr || ownA e plans pr

/-- The checks `ownS` and `ownA` with the entry and the plans read from the project. -/
def ownChk (p : Project) (pr : Property) : Bool :=
  match p.files.filter (·.name == p.entry) with
  | [e] =>
    (match plan p e with
      | .ok plans => ownS e plans pr || ownA e plans pr
      | .error _ => false)
  | _ => false

/-- `ownChk` for the entry and the plans of the project. -/
theorem ownChk_eq {p : Project} {e : File} {plans : List Plan}
    (he : p.files.filter (·.name == p.entry) = [e]) (hplan : plan p e = .ok plans)
    (pr : Property) : ownChk p pr = (ownS e plans pr || ownA e plans pr) := by
  simp only [ownChk, he, hplan]

/-- THE CHECK ON A PROPERTY, STAGES S1 AND S2, WITH THE READS OF THE OWNER: `propS12`, or for
the entry a temporal property that reads a step invariant of an instance (`ownS`) or tests an
action of an instance (`ownA`). The check reads the plans from the project: which names are
step invariants or actions of an instance is a fact of the modules. -/
def propS2P (p : Project) (c : Ctx) (oki : Path → String → Bool) (pr : Property) : Bool :=
  propS12 c oki pr || (c.path.isEmpty && ownChk p pr)

end Talia.Ref
