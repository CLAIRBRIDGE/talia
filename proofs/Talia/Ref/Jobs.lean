import Talia.Ref.Range

/-!
# Stage S1: the jobs of `check` as a whole

`jobs_by` is the theorem on `check` (`s1_jobs` of `Ref/DepthRun.lean` is its form for stage
S1): for a project of stage S1 that `flatten` accepts, the
list of the jobs of the reference and the list of the jobs of the flat project are equal up
to the flat names, job by job: the job "types and ranges", then one job for each property of
the entry and of each copy, with the same verdict for each property that passes the check of
the stage (`propS1`).

The conclusion is STRICT (`AgreeS`, `VAgreeS`): related values, or two failures. It has no
clause for depth. The internal lemmas of the stage state agreement for each depth of the two
sides (`AgreeR`, `VAgree`), which permits a failure for depth on one side. `jobs_by` takes the
facts "no failure for depth" as hypotheses on the two models, on the job "types and ranges"
and on the lines of the properties that pass the check of the stage (`NdRel`).
`Ref/DepthRun.lean` proves these facts from a decidable check on the project (`depthS1`) and
states `s1_jobs` with that check: no hypothesis on a run is left. `noDepthRun` is the check on
one run that the theorem had before; it stays as a definition for the measure of
`talia-ref --stage`.

The parts: an action of the stage has no assert, and the rewrite adds none (`s1_asserts`,
`fl_asserts`, `bp_asserts`); the lines of one name are one job when the names of the lines
are distinct (`finishJobs_nodup`, with the check `stageNames`).
-/

namespace Talia.Ref

/-! ## Strict agreement -/

/-- A result is no failure for depth. -/
def NoDeep {α : Type} (x : Res α) : Prop := ∀ e, x = .error e → e ∉ deepMsgs

/-- TWO RESULTS AGREE STRICTLY: related values, or two failures. No clause for depth. -/
def AgreeS {α β : Type} (R : α → β → Prop) (x : Res α) (y : Res β) : Prop :=
  (∃ a b, x = .ok a ∧ y = .ok b ∧ R a b) ∨ (∃ e e', x = .error e ∧ y = .error e')

/-- Two results that agree and are no failures for depth agree strictly. -/
theorem AgreeR.strict {α β : Type} {R : α → β → Prop} {x : Res α} {y : Res β}
    (h : AgreeR R x y) (hx : NoDeep x) (hy : NoDeep y) : AgreeS R x y := by
  rcases h with h | h | ⟨e, he, h | h⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd he (hx e h)
  · exact absurd he (hy e h)

/-- TWO VERDICTS AGREE STRICTLY: equal, or two refusals. No clause for depth. -/
def VAgreeS (v v' : Verdict) : Prop := v = v' ∨ (∃ r r', v = .refused r ∧ v' = .refused r')

/-- The verdict is the verdict of a failure for depth. -/
def Verdict.isDepth : Verdict → Bool
  | .depth => true
  | _ => false

/-- Two verdicts that agree and are no verdicts for depth agree strictly. -/
theorem VAgree.strict {v v' : Verdict} (h : VAgree v v') (hv : v.isDepth = false)
    (hv' : v'.isDepth = false) : VAgreeS v v' := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [h] at hv
    cases hv
  · rw [h] at hv'
    cases hv'

/-- THE RUN DID NOT END AT THE DEPTH BOUND: the result of `check` is no failure for depth,
and no job has the verdict `depth`. A check on one run. -/
def noDepthRun (x : Res (Nat × List JobLine)) : Bool :=
  match x with
  | .ok r => r.2.all (fun j => !j.verdict.isDepth)
  | .error e => !deepMsgs.contains e

/-! ## The asserts -/

/-- The assert names that the first statement of a list gives. -/
def headAsserts (n : Nat) : Stmt → List String
  | .assert nm _ => [nm]
  | .choose alts => assertNames n alts
  | .chooseIn _ _ body => assertNames n body
  | _ => []

/-- `assertNames` of a list in parts. -/
theorem assertNames_cons (n : Nat) (st : Stmt) (rest : List Stmt) :
    assertNames (n + 1) (st :: rest) = headAsserts n st ++ assertNames n rest := by
  cases st <;> simp [assertNames, headAsserts]

/-- STATEMENTS OF STAGE S1 HOLD NO ASSERT. -/
theorem s1_asserts (ok okc : Path → String → Bool) : ∀ n : Nat,
    (∀ bs stmts, stmtsS1 ok okc bs stmts = true → assertNames n stmts = []) ∧
    (∀ bs alts, altsS1 ok okc bs alts = true → assertNames n alts = [])
  | 0 => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | n + 1 => by
    have ih := s1_asserts ok okc n
    have hd : ∀ bs st, stmtS1 ok okc bs st = true → headAsserts n st = [] := by
      intro bs st h
      cases st with
      | assert nm e => simp [stmtS1] at h
      | choose alts =>
        simp only [stmtS1] at h
        exact ih.2 bs alts h
      | chooseIn x dom body =>
        simp only [stmtS1, Bool.and_eq_true] at h
        exact ih.1 _ body h.2
      | _ => rfl
    constructor
    · intro bs stmts h
      cases stmts with
      | nil => rfl
      | cons st rest =>
        simp only [stmtsS1, Bool.and_eq_true] at h
        rw [assertNames_cons, hd bs st h.1, ih.1 _ rest h.2]
        rfl
    · intro bs alts h
      cases alts with
      | nil => rfl
      | cons st rest =>
        simp only [altsS1, Bool.and_eq_true] at h
        rw [assertNames_cons, hd bs st h.1, ih.2 bs rest h.2]
        rfl

/-- THE RENAME ADDS NO ASSERT. -/
theorem fl_asserts (r : Ren) : ∀ n : Nat,
    (∀ bs stmts, assertNames n stmts = [] → assertNames n (flStmts r bs stmts) = []) ∧
    (∀ bs alts, assertNames n alts = [] → assertNames n (flAlts r bs alts) = [])
  | 0 => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | n + 1 => by
    have ih := fl_asserts r n
    have hd : ∀ bs st, headAsserts n st = [] → headAsserts n (flStmt r bs st) = [] := by
      intro bs st h
      cases st with
      | assert nm e => simp [headAsserts] at h
      | choose alts =>
        simp only [flStmt, headAsserts] at h ⊢
        exact ih.2 bs alts h
      | chooseIn x dom body =>
        simp only [flStmt, headAsserts] at h ⊢
        exact ih.1 _ body h
      | call path a args =>
        simp only [flStmt]
        split <;> rfl
      | _ => simp only [flStmt, headAsserts]
    constructor
    · intro bs stmts h
      cases stmts with
      | nil => simp only [flStmts]; rfl
      | cons st rest =>
        rw [assertNames_cons] at h
        obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
        simp only [flStmts]
        rw [assertNames_cons, hd bs st h1, ih.1 _ rest h2]
        rfl
    · intro bs alts h
      cases alts with
      | nil => simp only [flAlts]; rfl
      | cons st rest =>
        rw [assertNames_cons] at h
        obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
        simp only [flAlts]
        rw [assertNames_cons, hd bs st h1, ih.2 bs rest h2]
        rfl

/-- THE BINDER PASS ADDS NO ASSERT. -/
theorem bp_asserts (β : String → String) : ∀ n : Nat,
    (∀ bs stmts, assertNames n stmts = [] → assertNames n (bpStmts β bs stmts) = []) ∧
    (∀ bs alts, assertNames n alts = [] → assertNames n (bpAlts β bs alts) = [])
  | 0 => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | n + 1 => by
    have ih := bp_asserts β n
    have hd : ∀ bs st, headAsserts n st = [] → headAsserts n (bpStmt β bs st) = [] := by
      intro bs st h
      cases st with
      | assert nm e => simp [headAsserts] at h
      | choose alts =>
        simp only [bpStmt, headAsserts] at h ⊢
        exact ih.2 bs alts h
      | chooseIn x dom body =>
        simp only [bpStmt, headAsserts] at h ⊢
        exact ih.1 _ body h
      | _ => simp only [bpStmt, headAsserts]
    constructor
    · intro bs stmts h
      cases stmts with
      | nil => simp only [bpStmts]; rfl
      | cons st rest =>
        rw [assertNames_cons] at h
        obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
        simp only [bpStmts]
        rw [assertNames_cons, hd bs st h1, ih.1 _ rest h2]
        rfl
    · intro bs alts h
      cases alts with
      | nil => simp only [bpAlts]; rfl
      | cons st rest =>
        rw [assertNames_cons] at h
        obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
        simp only [bpAlts]
        rw [assertNames_cons, hd bs st h1, ih.2 bs rest h2]
        rfl

/-- A context whose actions hold no assert has no assert line. -/
theorem assertLines_nil (m : Model) (c : Ctx)
    (h : ∀ f, f ∈ c.files → ∀ a, a ∈ f.actions → assertNames deepFuel a.body = []) :
    assertLines m c = [] := by
  unfold assertLines
  refine List.flatMap_eq_nil_iff.mpr (fun f hf => List.flatMap_eq_nil_iff.mpr (fun a ha => ?_))
  rw [h f hf a ha]
  rfl

/-- Each action of the flat file holds no assert, for a project of stage S1. -/
theorem flat_asserts (p : Project) (e : File) (plans : List Plan)
    (hS : stageS1 e plans = true) :
    ∀ a, a ∈ (flatOf true {} p e plans).actions → assertNames deepFuel a.body = [] := by
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true] at hS
  intro a ha
  have hact : (flatOf true {} p e plans).actions = (entryFile true {} plans e).actions ++
      (plans.map (fun pl => instFile true {} pl.inst.name pl.args pl.file)).flatMap
        (·.actions) := rfl
  rw [hact, List.mem_append, List.mem_flatMap] at ha
  rcases ha with ha | ⟨f, hf, ha⟩
  · have hE : (entryFile true {} plans e).actions = e.actions.map (fun act =>
        { act with body := (flStmts
          (entryRen (plans.map (fun pl => (pl.inst.name, pl.file.declNames)))) act.params
          act.body) }) := rfl
    rw [hE] at ha
    obtain ⟨act, hact', rfl⟩ := List.mem_map.mp ha
    exact (fl_asserts _ deepFuel).1 _ _ ((s1_asserts _ _ deepFuel).1 _ _ (hS.1.1 act hact'))
  · obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hf
    have hI : (instFile true {} pl.inst.name pl.args pl.file).actions =
        (pl.file.actions.map (bpAction (bName pl.file.declNames))).map (fun act =>
          { name := flatName pl.inst.name act.name, params := act.params,
            body := flStmts (tmplRen pl.inst.name pl.file.declNames pl.args) act.params
              act.body }) := rfl
    rw [hI, List.map_map] at ha
    obtain ⟨act, hact', rfl⟩ := List.mem_map.mp ha
    exact (fl_asserts _ deepFuel).1 _ _ ((bp_asserts _ deepFuel).1 _ _
      ((s1_asserts _ _ deepFuel).1 _ _ ((hS.1.2 pl hpl).2 act hact')))

/-! ## The lines of one name are one job -/

/-- The loop of `eraseDups` on a list with no entry twice and no entry of the result so far. -/
theorem loop_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ (as bs : List α), as.Nodup →
    (∀ a, a ∈ as → a ∉ bs) → List.eraseDupsBy.loop (· == ·) as bs = bs.reverse ++ as
  | [], bs, _, _ => by simp [List.eraseDupsBy.loop]
  | a :: as, bs, hnd, h => by
    rw [List.nodup_cons] at hnd
    rw [List.eraseDupsBy.loop]
    split
    · rename_i hb
      obtain ⟨x, hx, hax⟩ := List.any_eq_true.mp hb
      have hxa : a = x := eq_of_beq hax
      exact absurd (hxa ▸ hx) (h a (by simp))
    · rw [loop_nodup as (a :: bs) hnd.2 (fun x hx hm => by
        rcases List.mem_cons.mp hm with h1 | h1
        · exact hnd.1 (h1 ▸ hx)
        · exact h x (by simp [hx]) h1)]
      simp

/-- `eraseDups` is the identity on a list with no entry twice. -/
theorem eraseDups_nodup (l : List String) (h : l.Nodup) : l.eraseDups = l := by
  show List.eraseDupsBy.loop (· == ·) l [] = l
  rw [loop_nodup l [] h (fun _ _ hm => by simp at hm)]
  rfl

/-- The lines of one name, when the names are distinct: one line. -/
theorem filter_one : ∀ (lines : List Line), (lines.map (·.1)).Nodup → ∀ l, l ∈ lines →
    lines.filter (·.1 == l.1) = [l]
  | [], _, l, hl => by simp at hl
  | a :: rest, hnd, l, hl => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hl with h1 | h1
    · subst h1
      have h0 : rest.filter (·.1 == l.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hxl
        exact hnd.1 (List.mem_map.mpr ⟨x, hx, eq_of_beq hxl⟩)
      simp [h0]
    · have hne : (a.1 == l.1) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact hnd.1 (List.mem_map.mpr ⟨l, h1, (eq_of_beq h).symm⟩)
      simp [hne, filter_one rest hnd.2 l h1]

/-- The verdict of a job with one line is the verdict of the line. -/
theorem combine_one (nm : String) (v : Verdict) : (combine [(nm, v)]).verdict = v := by
  cases v <;> rfl

/-- The job of one name from the lines (the body of `finishJobs`). -/
def joinOne (lines : List Line) (nm : String) : JobLine :=
  let parts := (lines.filter (·.1 == nm)).map (fun l => (l.2.1, l.2.2))
  let line := combine parts
  { line with job := nm,
              indexes := if parts.length > 1 || (parts.any (fun p => p.1 != nm)) then line.indexes
                else [] }

/-- The text of the refusal of a job when a value leaves its range. -/
def rangeText : String :=
  "a value is outside its range: what the checker explores after it is not decided"

/-- `finishJobs` in parts. -/
theorem finishJobs_eq (s : Verdict) (lines : List Line) :
    finishJobs s lines = { job := "<structural>", verdict := s } ::
      (if s == .counterexample then
        ((lines.map (·.1)).eraseDups.map (joinOne lines)).map (fun l =>
          { l with verdict := .refused rangeText, indexes := [] })
      else (lines.map (·.1)).eraseDups.map (joinOne lines)) := rfl

/-- The job of a line whose name no other line has. -/
theorem joinOne_one (lines : List Line) (hnd : (lines.map (·.1)).Nodup) (l : Line)
    (hl : l ∈ lines) (hfull : l.2.1 = l.1) :
    joinOne lines l.1 = { job := l.1, verdict := l.2.2, indexes := [] } := by
  simp only [joinOne]
  rw [filter_one lines hnd l hl]
  simp [combine_one, hfull]

/-- The verdict of a job after the job "types and ranges": refused when a value leaves its
range. -/
def override (s v : Verdict) : Verdict :=
  if s == .counterexample then .refused rangeText else v

/-- THE JOBS FROM LINES WITH DISTINCT NAMES: the job "types and ranges", then one job for
each line, in the order of the lines, with the verdict of the line (or the refusal when a
value leaves its range) and no index. -/
theorem finishJobs_nodup (s : Verdict) (lines : List Line) (hnd : (lines.map (·.1)).Nodup)
    (hfull : ∀ l, l ∈ lines → l.2.1 = l.1) :
    finishJobs s lines = { job := "<structural>", verdict := s } ::
      lines.map (fun l => { job := l.1, verdict := override s l.2.2, indexes := [] }) := by
  have hj : (lines.map (·.1)).map (joinOne lines) =
      lines.map (fun l => ({ job := l.1, verdict := l.2.2, indexes := [] } : JobLine)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun l hl => joinOne_one lines hnd l hl (hfull l hl))
  rw [finishJobs_eq, eraseDups_nodup _ hnd, hj]
  congr 1
  cases hs : (s == Verdict.counterexample)
  · simp [override, hs]
  · simp [override, hs, List.map_map]

/-! ## The whole theorem -/

/-- NEITHER LINE HAS THE VERDICT `depth`, for a property that passes the check of the stage:
the line of the reference and the line of the flat module. -/
def NdRel (bl : Bool × Line) (l' : Line) : Prop :=
  bl.1 = true → bl.2.2.2.isDepth = false ∧ l'.2.2.isDepth = false

/-- Two relations on the same two lists, entry by entry, are one relation. -/
theorem each2_and {β γ : Type} {R S : β → γ → Prop} {l : List β} {l' : List γ}
    (h1 : Each2 R l l') : Each2 S l l' → Each2 (fun a b => R a b ∧ S a b) l l' := by
  induction h1 with
  | nil =>
    intro _
    exact Each2.nil
  | cons hab _ ih =>
    intro h2
    cases h2 with
    | cons hs hrest => exact Each2.cons ⟨hab, hs⟩ (ih hrest)

/-- The names of the lines of the properties of the reference: the entry, then each copy. -/
def lineNames (e : File) (plans : List Plan) : List String :=
  e.props.map (fun pr => fullName [] pr.name) ++
    plans.flatMap (fun pl => pl.file.props.map (fun pr => fullName [(pl.inst.name, none)] pr.name))

/-- THE CHECK ON THE NAMES OF THE JOBS: the full names of the properties of the entry and of
each copy (`P`, `a.P`) are distinct. Then each job has one line. -/
def stageNames (e : File) (plans : List Plan) : Bool := decide (lineNames e plans).Nodup

/-- The answer of a check on a property (`chk`) for each property, in the order of the lines
of the reference. -/
def stageOksBy (chk : Ctx → (Path → String → Bool) → Property → Bool) (e : File)
    (plans : List Plan) : List Bool :=
  e.props.map (fun pr => chk (entryCtxOf e) (entryOki plans) pr) ++
    plans.flatMap (fun pl => pl.file.props.map (fun pr =>
      chk (copyCtx e pl) (fun _ _ => false) pr))

/-- The answer of the check of stage S1 (`propS1`) for each property. -/
def stageOks (e : File) (plans : List Plan) : List Bool := stageOksBy propS1 e plans

/-- The names of `stageLines`. -/
theorem stageLines_names (chk : Ctx → (Path → String → Bool) → Property → Bool) (m : Model)
    (e : File) (plans : List Plan) :
    (stageLinesBy chk m e plans).map (·.2.1) = lineNames e plans := by
  simp only [stageLinesBy, lineNames, List.map_append, List.map_map, List.map_flatMap]
  rfl

/-- The answers of `stageLines`. -/
theorem stageLines_oks (chk : Ctx → (Path → String → Bool) → Property → Bool) (m : Model)
    (e : File) (plans : List Plan) :
    (stageLinesBy chk m e plans).map (·.1) = stageOksBy chk e plans := by
  simp only [stageLinesBy, stageOksBy, List.map_append, List.map_map, List.map_flatMap]
  rfl

/-- The name of a line of `stageLines` with each index is its name: a plain copy has no
index. -/
theorem stageLines_full (chk : Ctx → (Path → String → Bool) → Property → Bool) (m : Model)
    (e : File) (plans : List Plan) (bl : Bool × Line)
    (h : bl ∈ stageLinesBy chk m e plans) : bl.2.2.1 = bl.2.1 := by
  simp only [stageLinesBy, List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with ⟨pr, _, rfl⟩ | ⟨pl, _, pr, _, rfl⟩ <;> rfl

/-- The verdict after the job "types and ranges", by cases. -/
theorem override_cases (s v : Verdict) :
    (s = .counterexample ∧ override s v = .refused rangeText) ∨
      (s ≠ .counterexample ∧ override s v = v) := by
  cases s <;> first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨fun h => (by cases h), rfl⟩

/-- The verdicts after the job "types and ranges" agree strictly when the two verdicts of
that job agree strictly, the two verdicts of the lines agree, and neither result is the
verdict for depth. -/
theorem override_agree {s s' v v' : Verdict} (hss : VAgreeS s s') (hv : VAgree v v')
    (h1 : (override s v).isDepth = false) (h2 : (override s' v').isDepth = false) :
    VAgreeS (override s v) (override s' v') := by
  rcases override_cases s v with ⟨hs, e1⟩ | ⟨hs, e1⟩
  · have hs' : s' = .counterexample := by
      rcases hss with h | ⟨r, r', h, _⟩
      · exact h ▸ hs
      · rw [hs] at h
        cases h
    rcases override_cases s' v' with ⟨_, e2⟩ | ⟨hn, _⟩
    · rw [e1, e2]
      exact Or.inl rfl
    · exact absurd hs' hn
  · rcases override_cases s' v' with ⟨hs', _⟩ | ⟨_, e2⟩
    · exfalso
      rcases hss with h | ⟨r, r', _, h⟩
      · exact hs (h.trans hs')
      · rw [hs'] at h
        cases h
    · rw [e1] at h1 ⊢
      rw [e2] at h2 ⊢
      exact hv.strict h1 h2

/-- The verdict after the job "types and ranges" is no verdict `depth` when the verdict of
the line is none. -/
theorem override_nd (s v : Verdict) (h : v.isDepth = false) : (override s v).isDepth = false := by
  rcases override_cases s v with ⟨_, e1⟩ | ⟨_, e1⟩
  · rw [e1]
    rfl
  · rw [e1]
    exact h

/-- Two lists that are related entry by entry, after a map of each: the proof of one pair
may use that the two entries are in the lists. -/
theorem each2_map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} (f : α → γ)
    (g : β → δ) {l : List α} {l' : List β} (h : Each2 R l l') :
    (∀ a b, a ∈ l → b ∈ l' → R a b → S (f a) (g b)) → Each2 S (l.map f) (l'.map g) := by
  induction h with
  | nil => intro _; exact Each2.nil
  | cons hab _ ih =>
    intro H
    exact Each2.cons (H _ _ (by simp) (by simp) hab)
      (ih (fun a b ha hb => H a b (by simp [ha]) (by simp [hb])))

/-- TWO JOBS ARE RELATED: the job of the property `x` of the copy at `path` and the job of
its flat name (the job "types and ranges" has one name on the two sides); no index on either
side; and when the property passes the check of the stage, verdicts that agree strictly. -/
def JobRel (bj : Bool × JobLine) (j' : JobLine) : Prop :=
  (∃ path x, bj.2.job = fullName path x ∧ j'.job = fl2 path x) ∧ bj.2.indexes = [] ∧
    j'.indexes = [] ∧ (bj.1 = true → VAgreeS bj.2.verdict j'.verdict)

/-- TWO RESULTS OF `check` ARE RELATED: the same count of reachable states, and the jobs
related one by one in the order of the reference: the job "types and ranges" first, then the
job of each property, each with the answer of the check of the stage on its property
(`stageOks`). -/
def JobsRelBy (chk : Ctx → (Path → String → Bool) → Property → Bool) (e : File)
    (plans : List Plan) (r r' : Nat × List JobLine) : Prop :=
  r'.1 = r.1 ∧ ∃ bjs : List (Bool × JobLine), bjs.map (·.2) = r.2 ∧
    bjs.map (·.1) = true :: stageOksBy chk e plans ∧ Each2 JobRel bjs r'.2

/-- Two results of `check` are related, with the check of stage S1 (`propS1`) on each
property. -/
def JobsRel (e : File) (plans : List Plan) (r r' : Nat × List JobLine) : Prop :=
  JobsRelBy propS1 e plans r r'

/-- THE THEOREM ON `check` AS A WHOLE, for a check `chk` on a property (`propS1` for stage
S1). For a project that `flatten` accepts, that passes the checks of the stage on the model
(`stageS1Full`), on the ranges (`stageRange`) and on the names of the jobs (`stageNames`),
whose property lines are related on each pair of related models (`LineRel`: the flat name,
and verdicts that agree for each property that passes `chk`), and with no failure for depth
(the two models are no failures for depth; on each pair of related models the job "types and
ranges" and each line of a property that passes `chk` have no verdict `depth`, `NdRel`):
`check` of the project and `check` of the flat project agree STRICTLY. Both fail, or both give the same count of reachable states and the same list
of jobs up to the flat names: the job "types and ranges" with one verdict, then one job for
each property of the entry and of each copy, in the order of the reference, under its flat
name, with no index, and with one verdict for each property that passes `chk`. The
conclusion has no clause for depth. -/
theorem jobs_by (chk : Ctx → (Path → String → Bool) → Property → Bool) {p q : Project}
    (h : flatten p = .ok q) :
    ∃ e plans, p.files.filter (·.name == p.entry) = [e] ∧ plan p e = .ok plans ∧
      namesOk e plans (flatOf true {} p e plans) = true ∧
      q = { files := [flatOf true {} p e plans], entry := e.name } ∧
      (stageS1Full e plans = true → stageRange e plans = true → stageNames e plans = true →
        ∀ budget,
          (∀ m m', checkModel p budget = .ok m → checkModel q budget = .ok m' →
            ModelRel p e plans m m' →
            Each2 LineRel (stageLinesBy chk m e plans)
              (propLines m' (flatCtx [flatOf true {} p e plans]))) →
          NoDeep (checkModel p budget) → NoDeep (checkModel q budget) →
          (∀ m m', checkModel p budget = .ok m → checkModel q budget = .ok m' →
            ModelRel p e plans m m' →
            (rangeVerdict m (entryCtxOf e :: plans.map (copyCtx e))).isDepth = false ∧
              (rangeVerdict m' [flatCtx [flatOf true {} p e plans]]).isDepth = false ∧
              Each2 NdRel (stageLinesBy chk m e plans)
                (propLines m' (flatCtx [flatOf true {} p e plans]))) →
          AgreeS (JobsRelBy chk e plans) (check p budget) (check q budget)) := by
  obtain ⟨e, plans, he, hplan, hn, hq, hmod⟩ := s1_model h
  refine ⟨e, plans, he, hplan, hn, hq, fun hF hR hN budget hrel0 hx hy hz => ?_⟩
  have hu := flatten_uses h he
  subst hq
  have hF' := hF
  simp only [stageS1Full, Bool.and_eq_true] at hF'
  obtain ⟨⟨hS, _⟩, _⟩ := hF'
  rcases hmod hF budget with ⟨m, m', h1, h2, hr⟩ | ⟨e1, e2, h1, h2⟩ | ⟨e1, hd, h1 | h1⟩
  · obtain ⟨hw, hw', hg, _⟩ := id hr
    -- the contexts and the lines of the two sides
    have hc1 : allCtxs m.w 64 (entryCtx m.w.proj) =
        pure (entryCtxOf e :: plans.map (copyCtx e)) := by
      rw [hw]
      exact allCtxs_ref he hplan hu hS (layS1 e plans)
    have hc2 : allCtxs m'.w 64 (entryCtx m'.w.proj) =
        pure [flatCtx [flatOf true {} p e plans]] := by
      rw [hw']
      exact allCtxs_flat p e plans _
    have hS' := hS
    simp only [stageS1, Bool.and_eq_true, List.all_eq_true] at hS'
    have ha1 : ∀ c, c ∈ entryCtxOf e :: plans.map (copyCtx e) → assertLines m c = [] := by
      intro c hc
      refine assertLines_nil m c (fun f hf a ha => ?_)
      rcases List.mem_cons.mp hc with rfl | hc
      · have hfe : f = e := by simpa [entryCtxOf, Ctx.files] using hf
        subst hfe
        exact (s1_asserts _ _ deepFuel).1 _ _ (hS'.1.1 a ha)
      · obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hc
        have hfe : f = pl.file := by simpa [copyCtx, Ctx.files] using hf
        subst hfe
        exact (s1_asserts _ _ deepFuel).1 _ _ ((hS'.1.2 pl hpl).2 a ha)
    have ha2 : assertLines m' (flatCtx [flatOf true {} p e plans]) = [] := by
      refine assertLines_nil m' _ (fun f hf a ha => ?_)
      have hfe : f = flatOf true {} p e plans := by simpa [flatCtx, Ctx.files] using hf
      subst hfe
      exact flat_asserts p e plans hS a ha
    have hl1 : jobLines m (entryCtxOf e :: plans.map (copyCtx e)) =
        (stageLinesBy chk m e plans).map (·.2) := by
      rw [stageLines_lines]
      exact flatMap_ext _ _ _ (fun c hc => by rw [ha1 c hc, List.append_nil])
    have hl2 : jobLines m' [flatCtx [flatOf true {} p e plans]] =
        propLines m' (flatCtx [flatOf true {} p e plans]) := by
      simp [jobLines, ha2]
    have hk1 : check p budget = .ok (m.g.count,
        finishJobs (rangeVerdict m (entryCtxOf e :: plans.map (copyCtx e)))
          ((stageLinesBy chk m e plans).map (·.2))) := by
      rw [check, h1]
      show (jobs m >>= _) = _
      rw [jobs, hc1]
      show Except.ok _ = _
      rw [hl1]
    have hk2 : check { files := [flatOf true {} p e plans], entry := e.name } budget =
        .ok (m'.g.count, finishJobs (rangeVerdict m' [flatCtx [flatOf true {} p e plans]])
          (propLines m' (flatCtx [flatOf true {} p e plans]))) := by
      rw [check, h2]
      show (jobs m' >>= _) = _
      rw [jobs, hc2]
      show Except.ok _ = _
      rw [hl2]
    -- the names of the lines are distinct on the two sides
    have hnd1 : (((stageLinesBy chk m e plans).map (·.2)).map (·.1)).Nodup := by
      have e1 : ((stageLinesBy chk m e plans).map (·.2)).map (·.1) = lineNames e plans := by
        rw [← stageLines_names chk m e plans, List.map_map]
        rfl
      rw [e1]
      simpa [stageNames] using hN
    have hf1 : ∀ l, l ∈ (stageLinesBy chk m e plans).map (·.2) → l.2.1 = l.1 := by
      intro l hl
      obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp hl
      exact stageLines_full chk m e plans bl hbl
    have hpl2 : propLines m' (flatCtx [flatOf true {} p e plans]) =
        (flatOf true {} p e plans).props.map
          (lineOf m' (flatCtx [flatOf true {} p e plans])) := propLines_one m' _ _ rfl
    have hf2 : ∀ l, l ∈ propLines m' (flatCtx [flatOf true {} p e plans]) → l.2.1 = l.1 := by
      intro l hl
      rw [hpl2] at hl
      obtain ⟨pr, _, rfl⟩ := List.mem_map.mp hl
      rfl
    have hnd2 : ((propLines m' (flatCtx [flatOf true {} p e plans])).map (·.1)).Nodup := by
      have hn' := hn
      simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
      obtain ⟨⟨⟨⟨hflat, _⟩, _⟩, _⟩, _⟩ := hn'
      have e2 : (propLines m' (flatCtx [flatOf true {} p e plans])).map (·.1) =
          (flatOf true {} p e plans).props.map (·.name) := by
        rw [hpl2, List.map_map]
        rfl
      rw [e2]
      unfold File.allNames at hflat
      exact List.Pairwise.sublist
        ((List.sublist_append_right _ _).trans
          ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))) hflat
    rw [finishJobs_nodup _ _ hnd1 hf1] at hk1
    rw [finishJobs_nodup _ _ hnd2 hf2] at hk2
    obtain ⟨hxs, hys, hndl⟩ := hz m m' h1 h2 hr
    have hss := (range_s1 hplan hn hS hR hr).strict hxs hys
    have hrel := hrel0 m m' h1 h2 hr
    rw [hk1, hk2]
    refine Or.inl ⟨_, _, rfl, rfl, by simp only [Graph.count]; rw [hg.1, hg.2.2.2.2.2.2.2], ?_⟩
    refine ⟨(true, JobLine.mk "<structural>"
        (rangeVerdict m (entryCtxOf e :: plans.map (copyCtx e))) []) ::
      (stageLinesBy chk m e plans).map (fun bl => (bl.1, JobLine.mk bl.2.1
        (override (rangeVerdict m (entryCtxOf e :: plans.map (copyCtx e))) bl.2.2.2) [])),
      ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.map_map]
      rfl
    · simp only [List.map_cons, List.map_map]
      rw [← stageLines_oks chk m e plans]
      rfl
    · refine Each2.cons ⟨⟨[], "<structural>", rfl, rfl⟩, rfl, rfl, fun _ => hss⟩ ?_
      refine each2_map _ _ (each2_and hrel hndl) (fun bl l' hbl hl' hL => ?_)
      obtain ⟨⟨⟨path, x, hp1, hp2⟩, hv⟩, hnd⟩ := hL
      refine ⟨⟨path, x, ?_, ?_⟩, rfl, rfl, fun hb => ?_⟩
      · exact (stageLines_full chk m e plans bl hbl).symm.trans hp1
      · exact (hf2 l' hl').symm.trans hp2
      · exact override_agree hss (hv hb)
          (override_nd _ _ (hnd hb).1) (override_nd _ _ (hnd hb).2)
  · refine Or.inr ⟨e1, e2, ?_, ?_⟩
    · rw [check, h1]
      rfl
    · rw [check, h2]
      rfl
  · exact absurd hd (hx e1 h1)
  · exact absurd hd (hy e1 h1)

end Talia.Ref
