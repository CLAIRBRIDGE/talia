import Talia.Ref.Review
import Talia.Ref.Jobs

/-!
# Stage S1: the hypotheses of the theorem on `check`, each with its model

`s1_jobs` (`DepthRun.lean`) has the hypotheses `stageS1Full`, `stageRange`, `stageNames` and
the static depth bound `depthS1`, and it gives a verdict only for a property that passes
`propS1`. This file holds, for each part that the CONCLUSION needs, a small model or a fact
that the kernel checks: without the part the conclusion is false.

1. No failure for depth: a declaration that reads itself fails for depth at EACH depth
   (`selfread_deep`). The internal agreement accepts that failure against each verdict
   (`depth_agrees`); the strict conclusion does not (`depth_not_strict`). So the theorem must
   show that neither side ends at the depth bound. It does (`s1_no_depth`): the check of the
   stage admits no read of a derived value, the flat term of a term of the stage reads only
   states of the flat module (`tr_s1`), and `depthS1` bounds the depth of each term and the
   need of the statements. A rewrite that emits a declaration that reads itself, and reads
   it, breaks the proof of `tr_s1`: the theorem refutes it, no hypothesis excludes it.
2. `stageNames`: two lines of one name are ONE job of the reference (`names_needed`), and
   the flat module has two jobs.
3. "No assert" (a part of `stageS1`): the reference names the event of an assert `a.chk`,
   the flat module `a__chk` (`assert_names_differ`), and the graphs are related with the
   identity on the names of events.
4. "No read of a property or an action of an instance by a path" (a part of `propS1`) and
   "no temporal property" (the other part): since the fold of the walk into `flatten` these
   are limits of the PROOF of stage S1, with no model: the one rewrite function rewrites such
   a property (`temporal_kept`, `owner_read_kept`), and the theorem of stage S2 is to give
   its verdict.
-/

namespace Talia.Ref

/-! ## The hypothesis on the runs -/

/-- A DECLARATION THAT READS ITSELF FAILS FOR DEPTH AT EACH DEPTH: `derived x = x`. This is
the second way of the statement review: a rewrite that emits such a declaration makes the
flat side run out of depth, with no text. -/
theorem selfread_deep (w : World) (c : Ctx) (hx : c.find "x" = .derived (.ref [] "x" false)) :
    ∀ (n : Nat) (s t : St), ∃ e, e ∈ deepMsgs ∧ readName w n c [] "x" false s t = .error e
  | 0, _, _ => ⟨"depth: the names are too deep", by simp [deepMsgs], rfl⟩
  | 1, s, t => by
    refine ⟨"depth: the names are too deep", by simp [deepMsgs], ?_⟩
    simp only [readName, hx]
    rfl
  | n + 2, s, t => by
    obtain ⟨e, he, h⟩ := selfread_deep w c hx n s s
    refine ⟨e, he, ?_⟩
    rw [← h]
    simp only [readName, hx]
    rfl

/-- The internal agreement accepts the verdict for depth against EACH verdict. So the
internal lemmas alone do not refute a rewrite that makes the flat side run out of depth. -/
theorem depth_agrees (v : Verdict) : VAgree v .depth := Or.inr (Or.inr (Or.inr rfl))

/-- THE STRICT AGREEMENT DOES NOT ACCEPT THE VERDICT FOR DEPTH against a verdict that
decides: the conclusion of `s1_jobs` is false for a flat job that ran out of depth, so the
theorem must show that the flat job does not run out of depth (`s1_no_depth`, from the static
depth bound `depthS1`). -/
theorem depth_not_strict (v : Verdict) (hv : v.decides = true) : ¬ VAgreeS v .depth := by
  rintro (h | ⟨_, _, _, h⟩)
  · subst h
    cases hv
  · cases h

/-! ## The check on the names of the jobs -/

/-- TWO LINES OF ONE NAME ARE ONE JOB: the lines `a.P` of the entry (a property with that
name) and `a.P` of the copy `a` give the job "types and ranges" and ONE job. The flat module
has the two properties `a.P` and `a__P`, so two jobs: the lists are not related. So
`stageNames` is needed. -/
theorem names_needed :
    (finishJobs .holds [("a.P", "a.P", .holds), ("a.P", "a.P", .counterexample)]).length = 2 := by
  decide

/-! ## No assert -/

/-- THE EVENT OF AN ASSERT HAS TWO NAMES: `a.chk` in the reference, `a__chk` in the flat
module. The graphs of stage S1 are related with the identity on the names of events, so an
action with an assert is outside the stage (stage S5 maps the names). -/
theorem assert_names_differ : fullName [("a", none)] "chk" ≠ flatName "a" "chk" := by
  decide

/-! ## A property outside `propS1` -/

/-- A TEMPORAL PROPERTY IS NO LONGER REFUSED: the one rewrite function gives a temporal
property of the entry the walk, and with no framed step invariant of an instance the flat
property is the property after the rename, of the same kind. So "no temporal property" in
`propS1` is a limit of the PROOF of stage S1 (the theorem of stage S2 is to cover it), not a
part that the conclusion needs. -/
theorem temporal_kept (e : File) (pr : Property) :
    (entryProp [] e pr).kind = pr.kind := rfl

/-- A READ OF A PROPERTY OF AN INSTANCE BY ITS OWNER IS NO LONGER REFUSED: `a.P` of the entry
becomes the read of the flat name `a__P`. -/
theorem owner_read_kept :
    (Term.ref [⟨"a", none⟩] "P" false).fl (entryRen [("a", ["n", "P"])]) [] =
      .ref [] "a__P" false := rfl

end Talia.Ref
