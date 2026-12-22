import Talia.Ref.Stage1

/-!
# The faulty rewrites, and the proof that the theorem refuses them

For a fault of 2026-11-12 in a rewrite: the faulty rewrite as a variant of `flatten`, the
reduced model of the fault as a project, and the theorem that the statement of the stage
is FALSE for the variant.

Stage S1 holds one of the ten faults: fault 5. A state invariant with a bound
name equal to an action (`invariant low { all inc in 0..0 { n < 2 + inc } }`) became a step
invariant under an instance: it got the frame and held while a state broke it. Cause: the
walk of `step_names` did not know the bound names. Today two things stop it: the walk knows
the bound names (`src/check/scoped.rs`), and the binder pass gives the binder another name
(`binder_names.rs`). The variant has neither.
-/

namespace Talia.Ref

/-- THE FAULTY REWRITE: the walk of `step_names` does not know the bound
names, and no binder pass runs. -/
def flattenBadScope (p : Project) : Except Refusal Project := flattenWith false { binders := false } p

/-- The module of the reduced model
(`tests/generated/reference/a6_boundname_invariant/cell.tal`, the property `low`). -/
def low5 : Property :=
  { name := "low", kind := .invariant
    body := .quant true "inc" (.range (.int 0) (.int 0))
      (.bin .lt (.ref [] "n" false) (.bin .add (.int 2) (.ref [] "inc" false))) }

/-- The file `cell.tal` of the model. -/
def cell5 : File :=
  { name := "cell"
    states := [⟨"n", none, .int⟩]
    init := some [.next [("n", .int 0)]]
    actions := [⟨"inc", [], [.require (.bin .lt (.ref [] "n" false) (.int 2)),
      .next [("n", .bin .add (.ref [] "n" false) (.int 1))]]⟩]
    props := [low5] }

/-- The file `main.tal` of the model: two instances, only `b` moves. -/
def main5 : File :=
  { name := "main"
    uses := [⟨"cell", .plain⟩]
    insts := [⟨"a", none, "cell", [], none⟩, ⟨"b", none, "cell", [], none⟩]
    step := some [.choose [.call [⟨"b", none⟩] "inc" [], .next []]]
    specs := 1 }

/-- The model. -/
def P5 : Project := { files := [main5, cell5], entry := "main" }

/-- The plan of the instance `b` of the model. -/
def planB5 : Plan := ⟨⟨"b", none, "cell", [], none⟩, cell5, []⟩

/-- The plans of the model. -/
def plans5 : List Plan := [⟨⟨"a", none, "cell", [], none⟩, cell5, []⟩, planB5]

/-- Is the property with a flat name a step invariant in the result of a rewrite? -/
def stepOf (r : Except Refusal Project) (nm : String) : Option Bool :=
  match r with
  | .ok q =>
    (match findDecl q.files nm with
     | .prop pr => some (isStep q q.files pr.body)
     | _ => none)
  | .error _ => none

/-- The framed reading of the flat property with a name on one step, in the result of a
rewrite of the model. -/
def rdOf (r : Except Refusal Project) (nm : String) (s t : St) : Option Bool :=
  match r with
  | .ok q =>
    (match findDecl q.files nm with
     | .prop pr =>
       (match (reading ⟨q, [([], "a__n"), ([], "b__n")]⟩ deepFuel (flatCtx q.files) []
          pr.body).rd .framed s t with
        | .ok v => some v
        | .error _ => none)
     | _ => none)
  | .error _ => none

/-- The faulty rewrite makes `b.low` a step invariant. -/
theorem bad5_is_step : stepOf (flattenBadScope P5) "b__low" = some true := by decide +kernel

/-- `flatten` keeps `b.low` a state invariant. -/
theorem good5_is_state : stepOf (flatten P5) "b__low" = some false := by decide +kernel

/-- With the faulty rewrite `b.low` is true on the step that takes `b.n` from 1 to 2: the
checker reports Holds. -/
theorem bad5_holds_on_the_step :
    rdOf (flattenBadScope P5) "b__low" #[0, 1] #[0, 2] = some true := by decide +kernel

/-- With `flatten` `b.low` is false in the state `b.n = 2`: Counterexample, the verdict of
the reference (`expected.txt`). -/
theorem good5_fails_in_the_state :
    rdOf (flatten P5) "b__low" #[0, 2] #[0, 2] = some false := by decide +kernel

/-- FAULT 5 IS REFUSED BY THE THEOREM: the statement of stage S1 on a state invariant of a
copy is false for the faulty rewrite. The model of the fault is the witness: the faulty
rewrite gives `b.low` the frame, so the flat property reads a step. -/
theorem bad_scope_refuted : ¬ StatePropertyOk flattenBadScope := by
  intro H
  have h := bad5_is_step
  cases hq : flattenBadScope P5 with
  | error r =>
    rw [hq] at h
    cases h
  | ok q =>
    rw [hq] at h
    obtain ⟨pr', hf, _, hstep, _⟩ := H P5 q hq main5 plans5 rfl rfl (by decide +kernel)
      planB5 (by simp [plans5]) low5 (by simp [planB5, cell5]) (Or.inl rfl)
      (fun z hz => by
        have hz' : z = "inc" := by simpa [low5, Term.binders] using hz
        subst hz'
        decide +kernel)
      (by decide +kernel) (by decide +kernel)
    have hname : flatName planB5.inst.name low5.name = "b__low" := by decide +kernel
    rw [hname] at hf
    simp only [stepOf, hf, hstep] at h
    cases h

end Talia.Ref
