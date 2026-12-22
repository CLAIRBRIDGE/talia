import Talia.Ref.Link

/-!
# The layout and the initial state of the two sides, stage S1

`Link.lean` links each copy of the reference to the flat file. This file proves that the
reference of a project of stage S1 and the reference of its flat project have the same
contexts (`allCtxs_ref`, `allCtxs_flat`), the same layout of the state (`layout_ref`,
`layout_flat`) and the same initial state (`init_s1`).
-/

namespace Talia.Ref

/-- THE `init` OF STAGE S1: a list of `next` blocks; each target is a state of the module and
each value is a term of stage S1 (the entry may read a state of a plain instance, `a.n`). -/
def initS1 (c : Ctx) (oki : Path → String → Bool) (f : File) : Bool :=
  match f.init with
  | none => true
  | some stmts => stmts.all (fun st =>
      match st with
      | .next ws => ws.all (fun w => okS c [] w.1 && w.2.s1 (okW c oki) [])
      | _ => false)

/-- The check on the `init` of the entry and of each module. -/
def stageInit (e : File) (plans : List Plan) : Bool :=
  initS1 (entryCtxOf e) (entryOki plans) e &&
    plans.all (fun pl => initS1 (copyCtx e pl) (fun _ _ => false) pl.file)

/-- The entry loads only modules of its instances (the check of `flattenWith`). -/
def entryUses (e : File) : Bool := e.uses.all (fun u => (e.insts.map (·.module)).contains u.file)

/-! ## The templates -/

/-- THE TEMPLATE OF THE ENTRY IS ITS FILE: each file that the entry loads is the module of
an instance. -/
theorem closure_entry {p : Project} {e : File} {plans : List Plan}
    (he : p.files.filter (·.name == p.entry) = [e]) (hplan : plan p e = .ok plans)
    (hu : entryUses e = true) : closure p p.entry = [e] := by
  have _ := hplan
  have hmem : e ∈ p.files := by
    have h : e ∈ p.files.filter (·.name == p.entry) := by rw [he]; simp
    exact (List.mem_filter.mp h).1
  refine closure_alone p p.entry e (find_of_filter _ _ _ he) (fun u hu' => ?_)
  have h1 := List.all_eq_true.mp hu u hu'
  have h2 : u.file ∈ e.insts.map (·.module) := by simpa using h1
  have h3 : u.file ∈ p.targets := List.mem_flatMap.mpr ⟨e, hmem, h2⟩
  simpa using h3

/-- THE TEMPLATE OF THE FLAT ENTRY IS THE FLAT FILE: the flat file loads no file. -/
theorem closure_flat (p : Project) (e : File) (plans : List Plan) :
    closure { files := [flatOf true {} p e plans], entry := e.name } e.name =
      [flatOf true {} p e plans] := by
  refine closure_alone _ e.name _ ?_ (fun u hu' => ?_)
  · simp [Project.file?, flatOf, assemble]
  · simp [flatOf, assemble] at hu'

/-- THE ENTRY THAT `plan` ACCEPTS HAS NO ACTION CONSTRAINT (`plan_noConstraint`), so the steps
of the reference are the steps of before (`succOf_plain`). -/
theorem noConstraint_ref {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hclp : closure p p.entry = [e]) : entryConstraints p = [] := by
  simp only [entryConstraints, hclp, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    plan_noConstraint hplan]

/-- THE FLAT PROJECT HAS NO ACTION CONSTRAINT. -/
theorem noConstraint_flat (p : Project) (e : File) (plans : List Plan) :
    entryConstraints { files := [flatOf true {} p e plans], entry := e.name } = [] := by
  show (closure { files := [flatOf true {} p e plans], entry := e.name } e.name).flatMap
    (·.constraints) = []
  rw [closure_flat]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, flatOf_constraints]

/-! ## The contexts -/

/-- The copy of a module with no instance is the one context under it. -/
theorem allCtxs_copy (w : World) (e : File) (pl : Plan) (hi : pl.file.insts = []) (n : Nat) :
    allCtxs w (n + 1) (copyCtx e pl) = pure [copyCtx e pl] := by
  simp [allCtxs, copyCtx, Ctx.maps, Ctx.insts, Ctx.files, hi]

/-- `child` of the reference gives the copy of the module of a plain instance of the entry. -/
theorem child_plan (w : World) (e : File) (pl : Plan) (hidx : pl.inst.index = none)
    (hmaps : pl.inst.maps = none) (hargs : pl.inst.args = [])
    (hcl : closure w.proj pl.inst.module = [pl.file]) (hpar : pl.file.params = []) :
    child w deepFuel (entryCtxOf e) pl.inst none = pure (copyCtx e pl) := by
  show child w (99999 + 1) (entryCtxOf e) pl.inst none = pure (copyCtx e pl)
  simp only [child, hidx, hcl]
  cases w.proj.file? pl.inst.module <;>
    simp [hargs, hpar, hmaps, copyCtx, entryCtxOf, Ctx.path]

/-- The contexts under one plain instance of the entry: its copy. -/
theorem inst_one (w : World) (e : File) (pl : Plan) (n : Nat) (hidx : pl.inst.index = none)
    (hmaps : pl.inst.maps = none) (hargs : pl.inst.args = [])
    (hcl : closure w.proj pl.inst.module = [pl.file]) (hpar : pl.file.params = [])
    (hi : pl.file.insts = []) :
    (do
      let idxs ← instIndexes w (entryCtxOf e) pl.inst
      let cs ← idxs.mapM (fun ix => child w deepFuel (entryCtxOf e) pl.inst ix)
      let ls ← cs.mapM (allCtxs w (n + 1))
      pure ls.flatten) = pure [copyCtx e pl] := by
  simp [instIndexes, hidx, child_plan w e pl hidx hmaps hargs hcl hpar,
    allCtxs_copy w e pl hi n]

/-- The contexts under each instance of the entry, against the plans. -/
theorem insts_ctxs (w : World) (e : File) (n : Nat) : ∀ (insts : List Inst) (plans : List Plan),
    insts.mapM (planOne w.proj) = .ok plans →
    (∀ pl, pl ∈ plans → pl.inst.args = [] ∧ pl.file.params = []) →
    insts.mapM (fun i => do
      let idxs ← instIndexes w (entryCtxOf e) i
      let cs ← idxs.mapM (fun ix => child w deepFuel (entryCtxOf e) i ix)
      let ls ← cs.mapM (allCtxs w (n + 1))
      pure ls.flatten) = pure (plans.map (fun pl => [copyCtx e pl]))
  | [], plans, h, _ => by
    simp only [List.mapM_nil] at h
    cases h
    rfl
  | i :: rest, plans, h, hS => by
    simp only [List.mapM_cons] at h
    cases hfa : planOne w.proj i with
    | error er =>
      rw [hfa] at h
      cases h
    | ok pl =>
      cases hl : rest.mapM (planOne w.proj) with
      | error er =>
        rw [hfa, hl] at h
        cases h
      | ok pls =>
        rw [hfa, hl] at h
        cases h
        obtain ⟨h1, hidx, hmaps, hf, hi, hu⟩ := planOne_ok hfa
        subst h1
        have hcl : closure w.proj pl.inst.module = [pl.file] := by
          refine closure_alone _ _ pl.file (find_of_filter _ _ _ hf) (fun u hu' => ?_)
          rw [hu] at hu'
          simp at hu'
        obtain ⟨hargs, hpar⟩ := hS pl (by simp)
        have ih := insts_ctxs w e n rest pls hl (fun q hq => hS q (by simp [hq]))
        simp only [List.mapM_cons, List.map_cons]
        rw [inst_one w e pl n hidx hmaps hargs hcl hpar hi, ih]
        rfl

/-- One level of `allCtxs` for a context with no `maps`. -/
theorem allCtxs_step (w : World) (n : Nat) (c : Ctx) (hm : c.maps = none) (inner : List (List Ctx))
    (h : c.insts.mapM (fun i => do
      let idxs ← instIndexes w c i
      let cs ← idxs.mapM (fun ix => child w deepFuel c i ix)
      let ls ← cs.mapM (allCtxs w n)
      pure ls.flatten) = pure inner) :
    allCtxs w (n + 1) c = pure (c :: inner.flatten) := by
  simp only [allCtxs]
  rw [hm, h]
  rfl

/-- A list of lists of one entry, joined. -/
theorem flatten_ones {α β : Type} (g : α → β) : ∀ l : List α,
    (l.map (fun a => [g a])).flatten = l.map g
  | [] => rfl
  | a :: l => by simp [flatten_ones g l]

/-- THE CONTEXTS OF THE REFERENCE at stage S1: the entry, and the copy of each plan. -/
theorem allCtxs_ref {p : Project} {e : File} {plans : List Plan}
    (he : p.files.filter (·.name == p.entry) = [e]) (hplan : plan p e = .ok plans)
    (hu : entryUses e = true) (hS : stageS1 e plans = true) (lay : Layout) :
    allCtxs { proj := p, lay := lay } 64 (entryCtx p) =
      pure (entryCtxOf e :: plans.map (copyCtx e)) := by
  have hcl := closure_entry he hplan hu
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS
  have hS' : ∀ pl, pl ∈ plans → pl.inst.args = [] ∧ pl.file.params = [] :=
    fun pl hpl => ⟨(hS.1.2 pl hpl).1.1.2, (hS.1.2 pl hpl).1.2⟩
  have hc : entryCtx p = entryCtxOf e := by simp only [entryCtx, hcl, entryCtxOf]
  rw [hc]
  have hin : (entryCtxOf e).insts = e.insts := by simp [entryCtxOf, Ctx.insts, Ctx.files]
  refine (allCtxs_step _ 63 _ rfl (plans.map (fun pl => [copyCtx e pl])) ?_).trans ?_
  · rw [hin]
    exact insts_ctxs { proj := p, lay := lay } e 62 e.insts plans (plan_mapM hplan) hS'
  · simp [flatten_ones]

/-- THE CONTEXTS OF THE FLAT PROJECT: its entry alone. -/
theorem allCtxs_flat (p : Project) (e : File) (plans : List Plan) (lay : Layout) :
    allCtxs { proj := { files := [flatOf true {} p e plans], entry := e.name }, lay := lay } 64
        (entryCtx { files := [flatOf true {} p e plans], entry := e.name }) =
      pure [flatCtx [flatOf true {} p e plans]] := by
  have hcl := closure_flat p e plans
  have hc : entryCtx { files := [flatOf true {} p e plans], entry := e.name } =
      flatCtx [flatOf true {} p e plans] := by simp only [entryCtx, hcl, flatCtx]
  rw [hc]
  have hin : (flatCtx [flatOf true {} p e plans]).insts = [] := by
    simp [flatCtx, Ctx.insts, Ctx.files, flatOf, assemble]
  refine (allCtxs_step _ 63 _ rfl [] ?_).trans rfl
  rw [hin]
  rfl

/-! ## The layout -/

/-- THE LAYOUT OF THE REFERENCE at stage S1: the states of the entry, then the states of
each copy. -/
theorem layout_ref {p : Project} {e : File} {plans : List Plan}
    (he : p.files.filter (·.name == p.entry) = [e]) (hplan : plan p e = .ok plans)
    (hu : entryUses e = true) (hS : stageS1 e plans = true) :
    layoutOf p = pure (layS1 e plans) := by
  unfold layoutOf
  rw [allCtxs_ref he hplan hu hS []]
  simp [layS1, entryCtxOf, copyCtx, Ctx.maps, Ctx.states, Ctx.path, Ctx.files,
    List.flatMap_map]

/-- THE LAYOUT OF THE FLAT PROJECT: the same places, under the flat names. -/
theorem layout_flat (p : Project) (e : File) (plans : List Plan) :
    layoutOf { files := [flatOf true {} p e plans], entry := e.name } =
      pure ((layS1 e plans).map slotMap) := by
  unfold layoutOf
  rw [allCtxs_flat p e plans [], lay_flat p e plans]
  simp [flatCtx, Ctx.maps, Ctx.states, Ctx.path, Ctx.files]

/-! ## The initial state -/

/-- The value of the write that the `init` has for a state, or the refusal. -/
def valOf (w : World) (c : Ctx) (slot : IPath × String) (x : String) : Option Term → Res Int
  | some e => eval .scopeFirst (decls w deepFuel c) termFuel [] #[] #[] e >>= encodeVal (kindIn c x)
  | none => throw s!"refused: no initial value for {fullName slot.1 slot.2}"

/-- The initial value of a state of a context: the value of its write in the `init` of the
template. -/
def valInit (w : World) (c : Ctx) (slot : IPath × String) (x : String) : Res Int := do
  let ws ← initWrites c
  valOf w c slot x (ws.lookup x)

/-- The initial value at one place of the state. -/
def slotInit (w : World) (cs : List Ctx) (slot : IPath × String) : Res Int :=
  match cs.find? (fun c => c.path == slot.1) with
  | none => throw "refused: a state with no context"
  | some c => valInit w c slot slot.2

/-- The initial value at a place whose context is found. -/
theorem slotInit_found (w : World) (cs : List Ctx) (sl : IPath × String) (c : Ctx)
    (h : cs.find? (fun c => c.path == sl.1) = some c) :
    slotInit w cs sl = valInit w c sl sl.2 := by
  simp only [slotInit, h]

/-- The initial value when the template has no writes: the refusal. -/
theorem valInit_err (w : World) (c : Ctx) (sl : IPath × String) (x er : String)
    (h : initWrites c = .error er) : valInit w c sl x = .error er := by
  unfold valInit
  rw [h]
  rfl

/-- The initial value from the writes of the template. -/
theorem valInit_ok (w : World) (c : Ctx) (sl : IPath × String) (x : String)
    (ws : List (String × Term)) (h : initWrites c = .ok ws) :
    valInit w c sl x = valOf w c sl x (ws.lookup x) := by
  unfold valInit
  rw [h]
  rfl

/-- `initState` reads `slotInit` at each place. -/
theorem initState_eq (w : World) :
    initState w = (do
      let cs ← allCtxs w 64 (entryCtx w.proj)
      let vals ← w.lay.mapM (slotInit w cs)
      pure vals.toArray) := rfl

/-- `mapM` keeps the length. -/
theorem mapM_length {α β ε : Type} (f : α → Except ε β) : ∀ (l : List α) (l' : List β),
    l.mapM f = .ok l' → l'.length = l.length
  | [], l', h => by
    simp only [List.mapM_nil] at h
    cases h
    rfl
  | a :: l, l', h => by
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | error e =>
      rw [hfa] at h
      cases h
    | ok b0 =>
      cases hl : l.mapM f with
      | error e =>
        rw [hfa, hl] at h
        cases h
      | ok bs =>
        rw [hfa, hl] at h
        cases h
        simp [mapM_length f l bs hl]

/-- THE INITIAL STATE HAS ONE VALUE FOR EACH PLACE of the layout. -/
theorem initState_size (w : World) (s : St) (h : initState w = .ok s) :
    s.size = w.lay.length := by
  rw [initState_eq] at h
  cases hc : allCtxs w 64 (entryCtx w.proj) with
  | error er =>
    rw [hc] at h
    cases h
  | ok cs =>
    rw [hc] at h
    have h' : (do
        let vals ← w.lay.mapM (slotInit w cs)
        pure vals.toArray) = Except.ok s := h
    cases hv : w.lay.mapM (slotInit w cs) with
    | error er =>
      rw [hv] at h'
      cases h'
    | ok vals =>
      rw [hv] at h'
      cases h'
      simp [mapM_length _ _ _ hv]

/-! ## The writes of an `init` -/

/-- The writes of a list of `next` blocks, in order. -/
def nextWrites : List Stmt → List (String × Term)
  | [] => []
  | .next ws :: rest => ws ++ nextWrites rest
  | _ :: rest => nextWrites rest

/-- Each statement is a `next` block. -/
def allNext : List Stmt → Bool
  | [] => true
  | .next _ :: rest => allNext rest
  | _ :: _ => false

/-- A fold that joins the writes of each `next` block gives `nextWrites`. -/
theorem foldlM_next (step : List (String × Term) → Stmt → Res (List (String × Term)))
    (hstep : ∀ acc ws, step acc (.next ws) = pure (acc ++ ws)) :
    ∀ (stmts : List Stmt) (acc : List (String × Term)), allNext stmts = true →
      stmts.foldlM step acc = pure (acc ++ nextWrites stmts)
  | [], acc, _ => by simp [nextWrites]
  | st :: rest, acc, h => by
    cases st with
    | next ws =>
      simp only [allNext] at h
      simp only [List.foldlM_cons, hstep, pure_bind, nextWrites]
      rw [foldlM_next step hstep rest _ h, List.append_assoc]
    | _ => simp [allNext] at h

/-- The writes of the `init` of a template of one file with an `init`. -/
theorem initWrites_some (c : Ctx) (f : File) (stmts : List Stmt) (hcf : c.files = [f])
    (hi : f.init = some stmts) (hall : allNext stmts = true) :
    initWrites c = .ok (nextWrites stmts) := by
  have h1 : c.files.filterMap (·.init) = [stmts] := by
    rw [hcf]
    simp [hi]
  unfold initWrites
  rw [h1]
  exact (foldlM_next _ (fun _ _ => rfl) stmts [] hall).trans rfl

/-- A template of one file with no `init` has no writes: a refusal. -/
theorem initWrites_none (c : Ctx) (f : File) (hcf : c.files = [f]) (hi : f.init = none) :
    ∃ er, initWrites c = .error er := by
  have h1 : c.files.filterMap (·.init) = [] := by
    rw [hcf]
    simp [hi]
  unfold initWrites
  rw [h1]
  exact ⟨_, rfl⟩

/-- The two passes on a list of `next` blocks: a list of `next` blocks, with the image of
each write. -/
theorem pass_next (β : String → String) (r : Ren) : ∀ stmts : List Stmt,
    allNext stmts = true →
    allNext (flStmts r [] (bpStmts β [] stmts)) = true ∧
      nextWrites (flStmts r [] (bpStmts β [] stmts)) =
        (nextWrites stmts).map (fun w => (r.target w.1, (w.2.bp β []).fl r []))
  | [], _ => by simp [bpStmts, flStmts, allNext, nextWrites]
  | st :: rest, h => by
    cases st with
    | next ws =>
      simp only [allNext] at h
      obtain ⟨h1, h2⟩ := pass_next β r rest h
      simp [bpStmts, bpStmt, flStmts, flStmt, bindAfter, allNext, nextWrites, h1, h2]
    | _ => simp [allNext] at h

/-- Two lists of `next` blocks, joined. -/
theorem allNext_append : ∀ (a b : List Stmt), allNext a = true → allNext b = true →
    allNext (a ++ b) = true
  | [], _, _, hb => hb
  | st :: a, b, ha, hb => by
    cases st with
    | next ws =>
      simp only [allNext] at ha
      simp only [List.cons_append, allNext]
      exact allNext_append a b ha hb
    | _ => simp [allNext] at ha

/-- The writes of two lists of `next` blocks, joined. -/
theorem nextWrites_append : ∀ (a b : List Stmt), allNext a = true →
    nextWrites (a ++ b) = nextWrites a ++ nextWrites b
  | [], _, _ => rfl
  | st :: a, b, ha => by
    cases st with
    | next ws =>
      simp only [allNext] at ha
      simp only [List.cons_append, nextWrites, nextWrites_append a b ha, List.append_assoc]
    | _ => simp [allNext] at ha

/-- The writes of the lists of `next` blocks of each entry of a list, joined. -/
theorem next_flatMap {α : Type} (g : α → List Stmt) (W : α → List (String × Term)) :
    ∀ l : List α, (∀ a, a ∈ l → allNext (g a) = true ∧ nextWrites (g a) = W a) →
      allNext (l.flatMap g) = true ∧ nextWrites (l.flatMap g) = l.flatMap W
  | [], _ => by simp [allNext, nextWrites]
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := h a (by simp)
    obtain ⟨i1, i2⟩ := next_flatMap g W l (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons]
    exact ⟨allNext_append _ _ h1 i1, by rw [nextWrites_append _ _ h1, h2, i2]⟩

/-- What the check of an `init` says of its statements. -/
theorem next_facts (c : Ctx) (oki : Path → String → Bool) : ∀ stmts : List Stmt,
    stmts.all (fun st =>
      match st with
      | .next ws => ws.all (fun w => okS c [] w.1 && w.2.s1 (okW c oki) [])
      | _ => false) = true →
    allNext stmts = true ∧
      ∀ w, w ∈ nextWrites stmts → okS c [] w.1 = true ∧ w.2.s1 (okW c oki) [] = true
  | [], _ => by simp [allNext, nextWrites]
  | st :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨i1, i2⟩ := next_facts c oki rest h.2
    cases st with
    | next ws =>
      have h1 := h.1
      simp only [List.all_eq_true, Bool.and_eq_true] at h1
      refine ⟨by simpa [allNext] using i1, fun w hw => ?_⟩
      simp only [nextWrites, List.mem_append] at hw
      rcases hw with hw | hw
      · exact h1 w hw
      · exact i2 w hw
    | _ => simp at h

/-- WHAT `initS1` SAYS: the `init` is a list of `next` blocks; each target is a state and
each value is a term of stage S1. -/
theorem initS1_facts {c : Ctx} {oki : Path → String → Bool} {f : File}
    (h : initS1 c oki f = true) :
    allNext (f.init.getD []) = true ∧
      ∀ w, w ∈ nextWrites (f.init.getD []) →
        okS c [] w.1 = true ∧ w.2.s1 (okW c oki) [] = true := by
  unfold initS1 at h
  cases hi : f.init with
  | none => simp [allNext, nextWrites]
  | some stmts =>
    rw [hi] at h
    exact next_facts c oki stmts h

/-- The binders of a write of a list of `next` blocks are binders of the list. -/
theorem next_binders : ∀ (stmts : List Stmt) (w : String × Term), allNext stmts = true →
    w ∈ nextWrites stmts → ∀ z, z ∈ w.2.binders → z ∈ stmtsBinders stmts
  | [], w, _, hw => by simp [nextWrites] at hw
  | st :: rest, w, h, hw => by
    cases st with
    | next ws =>
      simp only [allNext] at h
      simp only [nextWrites, List.mem_append] at hw
      intro z hz
      simp only [stmtsBinders, stmtBinders, List.mem_append, List.mem_flatMap]
      rcases hw with hw | hw
      · exact Or.inl ⟨w, hw, hz⟩
      · exact Or.inr (next_binders rest w h hw z hz)
    | _ => simp [allNext] at h

/-- The binders of the `init` of a file are binders of the file. -/
theorem init_binders (f : File) (z : String) (hz : z ∈ stmtsBinders (f.init.getD [])) :
    z ∈ f.binders := by
  cases hi : f.init with
  | none =>
    rw [hi] at hz
    simp [stmtsBinders] at hz
  | some stmts =>
    rw [hi] at hz
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ ?_))))
    rw [hi]
    exact hz

/-! ## Lookups -/

/-- A value that a lookup finds is an entry of the list. -/
theorem lookup_mem {α : Type} : ∀ (l : List (String × α)) (x : String) (v : α),
    l.lookup x = some v → (x, v) ∈ l
  | [], _, _, h => by simp at h
  | (k, u) :: l, x, v, h => by
    cases e : (x == k) with
    | true =>
      simp only [List.lookup_cons, e] at h
      have hx : x = k := by simpa using e
      cases h
      simp [hx]
    | false =>
      simp only [List.lookup_cons, e] at h
      exact List.mem_cons_of_mem _ (lookup_mem l x v h)

/-- A key that is no key of the list has no value. -/
theorem lookup_none {α : Type} : ∀ (l : List (String × α)) (k : String),
    (∀ w, w ∈ l → w.1 ≠ k) → l.lookup k = none
  | [], _, _ => rfl
  | (k', u) :: l, k, h => by
    have e : (k == k') = false := by
      simpa using fun hh : k = k' => h (k', u) (by simp) hh.symm
    simp only [List.lookup_cons, e]
    exact lookup_none l k (fun w hw => h w (by simp [hw]))

/-- A lookup passes a list with no value for the key. -/
theorem lookup_app_left {α : Type} : ∀ (a b : List (String × α)) (k : String),
    a.lookup k = none → (a ++ b).lookup k = b.lookup k
  | [], _, _, _ => rfl
  | (k', u) :: a, b, k, h => by
    cases e : (k == k') with
    | true => simp [List.lookup_cons, e] at h
    | false =>
      simp only [List.lookup_cons, e] at h
      simp only [List.cons_append, List.lookup_cons, e]
      exact lookup_app_left a b k h

/-- A lookup stops at the first value. -/
theorem lookup_app_some {α : Type} : ∀ (a b : List (String × α)) (k : String) (v : α),
    a.lookup k = some v → (a ++ b).lookup k = some v
  | [], _, _, _, h => by simp at h
  | (k', u) :: a, b, k, v, h => by
    cases e : (k == k') with
    | true =>
      simp only [List.lookup_cons, e] at h
      simp only [List.cons_append, List.lookup_cons, e]
      exact h
    | false =>
      simp only [List.lookup_cons, e] at h
      simp only [List.cons_append, List.lookup_cons, e]
      exact lookup_app_some a b k v h

/-- A lookup does not see a second list with no value for the key. -/
theorem lookup_app_right {α : Type} (a b : List (String × α)) (k : String)
    (h : b.lookup k = none) : (a ++ b).lookup k = a.lookup k := by
  cases ha : a.lookup k with
  | none => rw [lookup_app_left a b k ha, h]
  | some v => exact lookup_app_some a b k v ha

/-- A lookup in joined lists that have no value for the key. -/
theorem lookup_flatMap_none {α β : Type} (G : α → List (String × β)) (k : String) :
    ∀ l : List α, (∀ a, a ∈ l → (G a).lookup k = none) → (l.flatMap G).lookup k = none
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons]
    rw [lookup_app_left _ _ _ (h a (by simp))]
    exact lookup_flatMap_none G k l (fun x hx => h x (by simp [hx]))

/-- A lookup in joined lists, when one list alone may hold the key. -/
theorem lookup_flatMap {α β : Type} (G : α → List (String × β)) (k : String) (a : α) :
    ∀ l : List α, a ∈ l → (∀ q, q ∈ l → q ≠ a → (G q).lookup k = none) →
      (l.flatMap G).lookup k = (G a).lookup k
  | [], h, _ => by simp at h
  | q :: l, h, hq => by
    simp only [List.flatMap_cons]
    by_cases e : q = a
    · subst e
      cases hA : (G q).lookup k with
      | some v => exact lookup_app_some _ _ _ _ hA
      | none =>
        rw [lookup_app_left _ _ _ hA]
        refine lookup_flatMap_none G k l (fun x hx => ?_)
        by_cases ex : x = q
        · rw [ex]
          exact hA
        · exact hq x (by simp [hx]) ex
    · have ha : a ∈ l := by
        rcases List.mem_cons.mp h with h1 | h1
        · exact absurd h1.symm e
        · exact h1
      rw [lookup_app_left _ _ _ (hq q (by simp) e)]
      exact lookup_flatMap G k a l ha (fun x hx => hq x (by simp [hx]))

/-- A lookup after a rename of the keys that keeps the key apart. -/
theorem lookup_img {α β : Type} (φ : String → String) (g : α → β) (x : String) :
    ∀ l : List (String × α), (∀ w, w ∈ l → φ w.1 = φ x → w.1 = x) →
      (l.map (fun w => (φ w.1, g w.2))).lookup (φ x) = (l.lookup x).map g
  | [], _ => rfl
  | (k, u) :: l, h => by
    by_cases hk : k = x
    · subst hk
      simp
    · have e1 : (x == k) = false := by simpa using fun hh : x = k => hk hh.symm
      have e2 : (φ x == φ k) = false := by
        simpa using fun hh : φ x = φ k => hk (h (k, u) (by simp) hh.symm)
      simp only [List.map_cons, List.lookup_cons, e1, e2]
      exact lookup_img φ g x l (fun w hw => h w (by simp [hw]))

/-- Two entries with one image are one entry, when the images are distinct. -/
theorem inj_of_nodup {α β : Type} (φ : α → β) : ∀ (l : List α), (l.map φ).Nodup →
    ∀ a b, a ∈ l → b ∈ l → φ a = φ b → a = b
  | [], _, a, _, ha, _, _ => by simp at ha
  | c :: l, hn, a, b, ha, hb, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [ha, hb]
    · exfalso
      exact hn.1 (List.mem_map.mpr ⟨b, hb, by rw [← h, ha]⟩)
    · exfalso
      exact hn.1 (List.mem_map.mpr ⟨a, ha, by rw [h, hb]⟩)
    · exact inj_of_nodup φ l hn.2 a b ha hb h

/-- The flat names of the places of the layout are distinct. -/
theorem lay_nodup (p : Project) (e : File) (plans : List Plan)
    (hfN : (flatOf true {} p e plans).allNames.Nodup) :
    ((layS1 e plans).map slotMap).Nodup := by
  rw [lay_flat p e plans]
  have h1 : ((flatOf true {} p e plans).states.map (·.name)).Nodup :=
    nodup_left _ _ (nodup_left _ _ (nodup_left _ _ (nodup_left _ _ (nodup_left _ _
      (nodup_left _ _ (nodup_left _ _ (nodup_left _ _ hfN)))))))
  have h2 := nodup_map_inj (fun nm : String => (([] : IPath), nm))
    (fun a b h => (Prod.mk.inj h).2) _ h1
  simpa [List.map_map, Function.comp_def] using h2

/-- Two places of the layout with one flat name are one place. -/
theorem key_slot {lay : Layout} (hN : (lay.map slotMap).Nodup) {s s' : IPath × String}
    (h : s ∈ lay) (h' : s' ∈ lay) (hk : fl2 s.1 s.2 = fl2 s'.1 s'.2) : s = s' :=
  inj_of_nodup slotMap lay hN s s' h h' (by
    show (([] : IPath), fl2 s.1 s.2) = ([], fl2 s'.1 s'.2)
    rw [hk])

/-- The copy of a plan is the context with its path. -/
theorem find_copy (e : File) (pl : Plan) : ∀ plans : List Plan,
    (plans.map (·.inst.name)).Nodup → pl ∈ plans →
      (plans.map (copyCtx e)).find? (fun c => c.path == [(pl.inst.name, none)]) =
        some (copyCtx e pl)
  | [], _, h => by simp at h
  | q :: plans, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hq : q.inst.name = pl.inst.name
    · have hqp : pl = q := by
        rcases List.mem_cons.mp h with h1 | h1
        · exact h1
        · exact absurd (hq ▸ List.mem_map.mpr ⟨pl, h1, rfl⟩) hn.1
      rw [hqp]
      simp [copyCtx, Ctx.path]
    · have h1 : pl ∈ plans := by
        rcases List.mem_cons.mp h with h1 | h1
        · exact absurd (h1 ▸ rfl) hq
        · exact h1
      have e1 : ((copyCtx e q).path == [(pl.inst.name, (none : Option Int))]) = false := by
        simp [copyCtx, Ctx.path, hq]
      simp only [List.map_cons, List.find?_cons, e1]
      exact find_copy e pl plans hn.2 h1

/-! ## The `init` of the flat file -/

/-- The writes of the `init` of a file after the two passes. -/
def imgW (π : Pass) (f : File) : List (String × Term) :=
  (nextWrites (f.init.getD [])).map (fun w => (π.r.target w.1, (w.2.bp π.β []).fl π.r []))

/-- The writes of the `init` of the flat file: the writes of the entry, then the writes of
each instance. -/
def flatW (e : File) (plans : List Plan) : List (String × Term) :=
  imgW (entryPass e plans) e ++ plans.flatMap (fun pl => imgW (instPass pl) pl.file)

/-- The statements of the `init` of the flat file. -/
def flatInit (e : File) (plans : List Plan) : List Stmt :=
  (entryFile true {} plans e).init.getD [] ++
    (plans.map (fun pl => instFile true {} pl.inst.name pl.args pl.file)).flatMap
      (fun f => f.init.getD [])

/-- The flat file has no `init` when no file has one; else it has the joined `init`. -/
theorem flat_init_cases (p : Project) (e : File) (plans : List Plan) :
    ((flatOf true {} p e plans).init = none ∧ e.init = none ∧
        ∀ pl, pl ∈ plans → pl.file.init = none) ∨
      (flatOf true {} p e plans).init = some (flatInit e plans) := by
  by_cases hc : ((entryFile true {} plans e).init.isNone &&
      (plans.map (fun pl => instFile true {} pl.inst.name pl.args pl.file)).all
        (·.init.isNone)) = true
  · refine Or.inl ⟨if_pos hc, ?_, fun pl hpl => ?_⟩
    · simp only [Bool.and_eq_true] at hc
      cases hi : e.init with
      | none => rfl
      | some s => simp [entryFile, hi] at hc
    · simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have h := hc.2 _ (List.mem_map.mpr ⟨pl, hpl, rfl⟩)
      cases hi : pl.file.init with
      | none => rfl
      | some s => simp [instFile, bpFile, hi] at h
  · exact Or.inr (if_neg hc)

/-- THE WRITES OF THE `init` OF THE FLAT FILE are `flatW`; or the flat file has no `init`,
and then no file has one. -/
theorem flat_initWrites (p : Project) (e : File) (plans : List Plan)
    (hargs : ∀ pl, pl ∈ plans → pl.args = []) (hI : stageInit e plans = true) :
    initWrites (flatCtx [flatOf true {} p e plans]) = .ok (flatW e plans) ∨
      ((∃ er, initWrites (flatCtx [flatOf true {} p e plans]) = .error er) ∧ e.init = none ∧
        ∀ pl, pl ∈ plans → pl.file.init = none) := by
  simp only [stageInit, Bool.and_eq_true, List.all_eq_true] at hI
  obtain ⟨hIe, hIp⟩ := hI
  rcases flat_init_cases p e plans with ⟨h0, he, hp⟩ | h1
  · exact Or.inr ⟨initWrites_none _ _ rfl h0, he, hp⟩
  · refine Or.inl ?_
    have hEp : (entryFile true {} plans e).init.getD [] =
        flStmts (entryPass e plans).r [] (bpStmts (entryPass e plans).β [] (e.init.getD [])) := by
      cases hi : e.init <;> simp [entryFile, entryPass, hi, bpStmts_id, flStmts]
    have hPp : ∀ pl, pl ∈ plans →
        (instFile true {} pl.inst.name pl.args pl.file).init.getD [] =
          flStmts (instPass pl).r [] (bpStmts (instPass pl).β [] (pl.file.init.getD [])) := by
      intro pl hpl
      cases hi : pl.file.init <;>
        simp [instFile, bpFile, instPass, hi, hargs pl hpl, bpStmts, flStmts]
    have h2 := pass_next (entryPass e plans).β (entryPass e plans).r _ (initS1_facts hIe).1
    have h3 := next_flatMap
      (fun pl : Plan => (instFile true {} pl.inst.name pl.args pl.file).init.getD [])
      (fun pl => imgW (instPass pl) pl.file) plans (fun pl hpl => by
        have h := pass_next (instPass pl).β (instPass pl).r _ (initS1_facts (hIp pl hpl)).1
        rw [← hPp pl hpl] at h
        exact h)
    have hJ : allNext (flatInit e plans) = true ∧
        nextWrites (flatInit e plans) = flatW e plans := by
      unfold flatInit
      rw [hEp, List.flatMap_map]
      exact ⟨allNext_append _ _ h2.1 h3.1, by
        rw [nextWrites_append _ _ h2.1, h2.2]
        exact congrArg _ h3.2⟩
    rw [initWrites_some _ _ _ rfl h1 hJ.1, hJ.2]

/-! ## The initial value of one place -/

/-- The value of a place from the `init` of a context agrees with the value of its flat
place from the `init` of the flat file. -/
theorem valInit_agree {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hc : Copy K w w' fs c π) (f : File) (hcf : c.files = [f])
    (hB : ∀ z, z ∈ f.binders → π.B z) (hI : initS1 c π.oki f = true) (W : List (String × Term))
    (hW : initWrites (flatCtx fs) = .ok W ∨
      ((∃ er, initWrites (flatCtx fs) = .error er) ∧ f.init = none))
    (x : String)
    (hlook : W.lookup (fl2 c.path x) =
      ((nextWrites (f.init.getD [])).lookup x).map (fun tm => (tm.bp π.β []).fl π.r []))
    (sl sl' : IPath × String) :
    Agree (valInit w c sl x) (valInit w' (flatCtx fs) sl' (fl2 c.path x)) := by
  obtain ⟨hall, hok⟩ := initS1_facts hI
  cases hi : f.init with
  | none =>
    obtain ⟨er, her⟩ := initWrites_none c f hcf hi
    rw [hi] at hlook
    rw [valInit_err _ _ _ _ _ her]
    rcases hW with hW | ⟨⟨er', her'⟩, _⟩
    · have hl : W.lookup (fl2 c.path x) = none := hlook
      rw [valInit_ok _ _ _ _ _ hW, hl]
      exact AgreeR.err _ _
    · rw [valInit_err _ _ _ _ _ her']
      exact AgreeR.err _ _
  | some stmts =>
    rw [hi] at hall hok hlook
    have hall' : allNext stmts = true := hall
    have hlook' : W.lookup (fl2 c.path x) =
        ((nextWrites stmts).lookup x).map (fun tm => (tm.bp π.β []).fl π.r []) := hlook
    have hR : initWrites (flatCtx fs) = .ok W := by
      rcases hW with hW | ⟨_, hn⟩
      · exact hW
      · rw [hi] at hn
        cases hn
    rw [valInit_ok _ _ _ _ _ (initWrites_some c f stmts hcf hi hall'), valInit_ok _ _ _ _ _ hR,
      hlook']
    cases hlk : (nextWrites stmts).lookup x with
    | none => exact AgreeR.err _ _
    | some tm =>
      have hmem : (x, tm) ∈ nextWrites stmts := lookup_mem _ _ _ hlk
      have hev := eval_ctx hc deepFuel termFuel [] #[] #[] tm (by simp)
        (fun z hz => hB z (init_binders f z (by
          rw [hi]
          exact next_binders stmts _ hall' hmem z hz)))
        (hok _ hmem).2
      -- The state and its flat state have one kind (`Copy.stateq`).
      obtain ⟨d', hd', hdk⟩ := hc.stateq x (hok _ hmem).1
      obtain ⟨d, hd⟩ := okS_state (hok _ hmem).1
      have hkind : kindIn (flatCtx fs) (fl2 c.path x) = kindIn c x := by
        unfold kindIn
        rw [hd', hd]
        exact hdk d hd
      exact Agree.bind hev (fun _ => by rw [hkind]; exact Agree.rfl)

/-- Agreement on equal values, as agreement under the identity. -/
theorem agree_id {α : Type} {x y : Res α} (h : Agree x y) : AgreeF id x y := by
  rcases h with ⟨a, b, hx, hy, r⟩ | h | h
  · exact Or.inl ⟨a, b, hx, hy, r.symm⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- THE INITIAL STATE OF STAGE S1: the reference of the project and the reference of its
flat project give the same initial state; or both fail; or one side is a refusal for depth. -/
theorem init_s1 {p : Project} {e : File} {plans : List Plan}
    (he : p.files.filter (·.name == p.entry) = [e]) (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hu : entryUses e = true) (hS : stageS1 e plans = true) (hI : stageInit e plans = true) :
    Agree (initState (refWorld p e plans)) (initState (flatWorld p e plans)) := by
  have hcopy := flatten_copy hplan hn hS (plan_closed hplan)
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨hfN, _⟩, _⟩, _⟩, hiN⟩ := hn'
  have hN := lay_nodup p e plans hfN
  have hI' := hI
  simp only [stageInit, Bool.and_eq_true, List.all_eq_true] at hI'
  obtain ⟨hIe, hIp⟩ := hI'
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  have hW := flat_initWrites p e plans (fun pl hpl => (hS'.1.2 pl hpl).1.1.1) hI
  have keysE : ∀ w, w ∈ nextWrites (e.init.getD []) →
      (([] : IPath), w.1) ∈ layS1 e plans := by
    intro w hw
    obtain ⟨d, hd⟩ := okS_state ((initS1_facts hIe).2 w hw).1
    obtain ⟨hmem, hname⟩ := find_state e w.1 d hd
    exact List.mem_append_left _ (List.mem_map.mpr ⟨d, hmem, by rw [hname]⟩)
  have keysP : ∀ pl, pl ∈ plans → ∀ w, w ∈ nextWrites (pl.file.init.getD []) →
      ([(pl.inst.name, (none : Option Int))], w.1) ∈ layS1 e plans := by
    intro pl hpl w hw
    obtain ⟨d, hd⟩ := okS_state ((initS1_facts (hIp pl hpl)).2 w hw).1
    obtain ⟨hmem, hname⟩ := find_state pl.file w.1 d hd
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨pl, hpl, List.mem_map.mpr ⟨d, hmem, by rw [hname]⟩⟩)
  have hR : allCtxs (refWorld p e plans) 64 (entryCtx (refWorld p e plans).proj) =
      pure (entryCtxOf e :: plans.map (copyCtx e)) := allCtxs_ref he hplan hu hS (layS1 e plans)
  have hF : allCtxs (flatWorld p e plans) 64 (entryCtx (flatWorld p e plans).proj) =
      pure [flatCtx [flatOf true {} p e plans]] := allCtxs_flat p e plans _
  rw [initState_eq, initState_eq, hR, hF]
  show Agree
    ((layS1 e plans).mapM (slotInit (refWorld p e plans) (entryCtxOf e :: plans.map (copyCtx e)))
      >>= fun vals => pure vals.toArray)
    (((layS1 e plans).map slotMap).mapM
        (slotInit (flatWorld p e plans) [flatCtx [flatOf true {} p e plans]])
      >>= fun vals => pure vals.toArray)
  refine AgreeR.bind (mapM_agree slotMap id _ _ _ (fun sl hsl => agree_id ?_))
    (fun vals vals' hv => ?_)
  · have hfl : slotInit (flatWorld p e plans) [flatCtx [flatOf true {} p e plans]] (slotMap sl) =
        valInit (flatWorld p e plans) (flatCtx [flatOf true {} p e plans]) (slotMap sl)
          (slotMap sl).2 :=
      slotInit_found _ _ _ _ (by simp [slotMap, flatCtx, Ctx.path])
    rw [hfl]
    have hsl' := hsl
    simp only [layS1, List.mem_append, List.mem_map, List.mem_flatMap] at hsl'
    rcases hsl' with ⟨d, hd, rfl⟩ | ⟨pl, hpl, d, hd, rfl⟩
    · rw [slotInit_found _ _ _ (entryCtxOf e) (by simp [entryCtxOf, Ctx.path])]
      refine valInit_agree (hcopy _ _ (Or.inl ⟨rfl, rfl⟩)) e rfl (fun z hz => hz) hIe
        (flatW e plans) (hW.imp id (fun h => ⟨h.1, h.2.1⟩)) d.name ?_ _ _
      have hrest : (plans.flatMap (fun pl => imgW (instPass pl) pl.file)).lookup d.name = none :=
        lookup_flatMap_none _ _ _ (fun pl hpl => lookup_none _ _ (fun w hw hk => by
          obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
          have h1 := key_slot hN (keysP pl hpl w0 hw0) hsl hk
          exact absurd (Prod.mk.inj h1).1 (by simp)))
      show (imgW (entryPass e plans) e ++ _).lookup d.name = _
      rw [lookup_app_right _ _ _ hrest]
      exact lookup_img (fun y => y)
        (fun tm => (tm.bp (entryPass e plans).β []).fl (entryPass e plans).r []) d.name
        (nextWrites (e.init.getD [])) (fun w _ h => h)
    · have hfind : (entryCtxOf e :: plans.map (copyCtx e)).find?
          (fun c => c.path == [(pl.inst.name, (none : Option Int))]) = some (copyCtx e pl) := by
        have e0 : ((entryCtxOf e).path == [(pl.inst.name, (none : Option Int))]) = false := by
          simp [entryCtxOf, Ctx.path]
        simp only [List.find?_cons, e0]
        exact find_copy e pl plans hiN hpl
      rw [slotInit_found _ _ _ (copyCtx e pl) hfind]
      refine valInit_agree (hcopy _ _ (Or.inr ⟨pl, hpl, rfl, rfl⟩)) pl.file rfl (fun z hz => hz)
        (hIp pl hpl) (flatW e plans) (hW.imp id (fun h => ⟨h.1, h.2.2 pl hpl⟩)) d.name ?_ _ _
      have hE : (imgW (entryPass e plans) e).lookup (flatName pl.inst.name d.name) = none :=
        lookup_none _ _ (fun w hw hk => by
          obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
          have h1 := key_slot hN (keysE w0 hw0) hsl hk
          exact absurd (Prod.mk.inj h1).1 (by simp))
      show (imgW (entryPass e plans) e ++ _).lookup (flatName pl.inst.name d.name) = _
      rw [lookup_app_left _ _ _ hE,
        lookup_flatMap _ _ pl plans hpl (fun q hq hne => lookup_none _ _ (fun w hw hk => by
          obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
          have h1 := key_slot hN (keysP q hq w0 hw0) hsl hk
          have h2 : q.inst.name = pl.inst.name := by simpa using (Prod.mk.inj h1).1
          exact hne (inj_of_nodup (·.inst.name) plans hiN q pl hq hpl h2)))]
      exact lookup_img (flatName pl.inst.name)
        (fun tm => (tm.bp (instPass pl).β []).fl (instPass pl).r []) d.name
        (nextWrites (pl.file.init.getD [])) (fun w hw h =>
        (Prod.mk.inj (key_slot hN (keysP pl hpl w hw) hsl h)).2)
  · subst hv
    rw [List.map_id]
    exact Agree.rfl

end Talia.Ref
