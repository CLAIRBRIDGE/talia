import Talia.Ref.System

/-!
# The statements of stage S1: a carried text is no failure for depth

Agreement (`AgreeR`, `VAgree`) permits a failure for depth on one side. An earlier version of
this file proved that a wrong rewrite reached that clause by the TEXT of a refusal: a flat
file that carried the reason "a term is too deep" agreed with each result of the reference.

The repair. A failure for depth is a text of `deepMsgs` (`Sem.lean`), and each of them starts
with `depth: `. Each reason that the syntax carries (`Term.refuse`, `Stmt.refuse`,
`File.refusals`) is put after `refused: `, so it is no failure for depth
(`carried_not_depth`). A property kind that carries a reason (`PropKind.refused`) gives the
verdict `refused`; the verdict of a failure for depth is the constructor `Verdict.depth`.
The two theorems of that version are now refutations: the forged flat project does NOT agree
(`forged_refuted`, `forged_verdict_refuted`).
-/

namespace Talia.Ref

/-- Each failure for depth starts with the letter `d`. -/
theorem deep_front (e : String) (h : e ∈ deepMsgs) : e.data.head? = some 'd' := by
  simp only [deepMsgs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A REASON THAT THE SYNTAX CARRIES IS NO FAILURE FOR DEPTH: the reference puts the reason
of a term, a statement or a file after `refused: `. -/
theorem carried_not_depth (r : String) : s!"refused: {r}" ∉ deepMsgs := by
  intro h
  have h1 := deep_front _ h
  have e1 : (s!"refused: {r}").data = 'r' :: ("efused: ".data ++ r.data) := by
    show ("refused: " ++ r).data = _
    rw [String.data_append]
    rfl
  rw [e1] at h1
  simp at h1

/-- A project whose first file carries a reason as a refusal of the whole model: its model
is that refusal. -/
theorem forged_model (q : Project) (f : File) (rest : List File) (r : String)
    (rs : List String) (budget : Nat) (hq : q.files = f :: rest) (hf : f.refusals = r :: rs) :
    checkModel q budget = .error s!"refused: {r}" := by
  have h : ∃ tl, projectRefusals q = r :: tl := by
    simp only [projectRefusals, hq, List.flatMap_cons, hf, List.cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨tl, h⟩ := h
  simp only [checkModel, h]
  rfl

/-- THE FORGED FLAT PROJECT DOES NOT AGREE (the refutation of `forged_agrees` of the earlier version).
A flat project whose file carries a reason as a refusal, the text "a term is too deep"
included, does not agree with a model of the reference, for each relation: a wrong rewrite
cannot reach the clause for depth by a text. -/
theorem forged_refuted {α : Type} (R : α → Model → Prop) (a : α) (q : Project) (f : File)
    (rest : List File) (r : String) (rs : List String) (budget : Nat)
    (hq : q.files = f :: rest) (hf : f.refusals = r :: rs) :
    ¬ AgreeR R (.ok a) (checkModel q budget) := by
  rw [forged_model q f rest r rs budget hq hf]
  rintro (⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨e, he, h | h⟩)
  · cases h
  · cases h
  · cases h
  · cases h
    exact carried_not_depth r he

/-- A verdict that decides the property: no refusal. -/
def Verdict.decides : Verdict → Bool
  | .refused _ => false
  | .depth => false
  | _ => true

/-- THE FORGED FLAT PROPERTY DOES NOT AGREE (the refutation of `forged_verdict` of the
earlier version). A flat property whose kind carries a reason, each text included, has a verdict that
does not agree with a verdict of the reference that decides the property. -/
theorem forged_verdict_refuted (m : Model) (v : Verdict) (step goalStep : Bool) (rf rfg : RF)
    (r : String) (hv : v.decides = true) :
    ¬ VAgree v (verdictOf m (.refused r) step goalStep rf rfg) := by
  have e1 : verdictOf m (.refused r) step goalStep rf rfg = .refused r := rfl
  rw [e1]
  rintro (h | ⟨_, _, h, _⟩ | h | h)
  · subst h
    cases hv
  · subst h
    cases hv
  · subst h
    cases hv
  · cases h

end Talia.Ref
