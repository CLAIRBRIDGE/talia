import Talia.Ref.Lookup

/-!
# The result of `flatten` is linked to the copies of the reference

`Correct.lean` proves the theorems of stage S1 from the link `Copy`. This file proves the
link for the result of `flatten`: the names (`RenOk` from the checks of `namesOk`), the
places of the states. The lookups in the flat file (`find_of_mem`) are in `Lookup.lean`.
-/

namespace Talia.Ref

/-! ## The copies of an accepted rewrite -/

/-- The entry of the reference as a context, when its template is its file. -/
def entryCtxOf (e : File) : Ctx := .mk [] [e] [] none [] none

/-- The copy of the module of one plain instance of the entry. -/
def copyCtx (e : File) (pl : Plan) : Ctx :=
  .mk [(pl.inst.name, none)] [pl.file] [] (some (entryCtxOf e)) [] none

/-- The calls of stage S1 in the module of an instance: an action of the module. -/
def instOkc (m : File) : Path → String → Bool := fun path a =>
  path.isEmpty && m.actions.any (·.name == a)

/-- The calls of stage S1 in the entry: an action of the entry, or `a.go` for an action of
the module of the plain instance `a`. -/
def entryOkc (e : File) (plans : List Plan) : Path → String → Bool := fun path a =>
  match path with
  | [] => e.actions.any (·.name == a)
  | [seg] => seg.index.isNone &&
      plans.any (fun pl => pl.inst.name == seg.name && pl.file.actions.any (·.name == a))
  | _ => false

/-- THE STATES OF ITS PLAIN INSTANCES THAT THE ENTRY READS BY A PATH: `a.n` for a state `n`
of the module of the plain instance `a`. -/
def entryOki (plans : List Plan) : Path → String → Bool := fun path x =>
  match path with
  | [seg] => seg.index.isNone &&
      plans.any (fun pl => pl.inst.name == seg.name && pl.file.states.any (·.name == x))
  | _ => false

/-- What a read `a.n` of the entry names: a plain instance and a state of its module. -/
theorem entryOki_parts {plans : List Plan} {path : Path} {x : String}
    (h : entryOki plans path x = true) :
    ∃ seg pl d, path = [seg] ∧ seg.index = none ∧ pl ∈ plans ∧ pl.inst.name = seg.name ∧
      d ∈ pl.file.states ∧ d.name = x := by
  match path, h with
  | [seg], h =>
    simp only [entryOki, Bool.and_eq_true] at h
    obtain ⟨hsi, hany⟩ := h
    obtain ⟨pl, hpl, hpp⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true] at hpp
    obtain ⟨hnm, hst⟩ := hpp
    obtain ⟨d, hd, hdn⟩ := List.any_eq_true.mp hst
    refine ⟨seg, pl, d, rfl, ?_, hpl, by simpa using hnm, hd, by simpa using hdn⟩
    cases hx : seg.index with
    | none => rfl
    | some v => simp [hx] at hsi
  | [], h => simp [entryOki] at h
  | _ :: _ :: _, h => simp [entryOki] at h

/-- The pass on the entry: no binder pass, the rename of the owner. -/
def entryPass (e : File) (plans : List Plan) : Pass :=
  { β := id, r := entryRen (plans.map (fun pl => (pl.inst.name, pl.file.declNames))),
    B := fun z => z ∈ e.binders, okc := entryOkc e plans, oki := entryOki plans }

/-- The passes on the module of an instance. -/
def instPass (pl : Plan) : Pass :=
  { β := bName pl.file.declNames, r := tmplRen pl.inst.name pl.file.declNames [],
    B := fun z => z ∈ pl.file.binders, okc := instOkc pl.file, oki := fun _ _ => false }

/-- The copies of the model: the entry, and one copy for each plan. -/
def Known (e : File) (plans : List Plan) : Ctx → Pass → Prop := fun c π =>
  (c = entryCtxOf e ∧ π = entryPass e plans) ∨
    ∃ pl, pl ∈ plans ∧ c = copyCtx e pl ∧ π = instPass pl

/-- The layout of the state at stage S1: the states of the entry, then the states of each
copy in the order of the `inst` lines. -/
def layS1 (e : File) (plans : List Plan) : Layout :=
  e.states.map (fun d => (([] : IPath), d.name)) ++
    plans.flatMap (fun pl => pl.file.states.map (fun d => ([(pl.inst.name, none)], d.name)))

/-- The place of a state of a copy in the flat module. -/
def slotMap (sl : IPath × String) : IPath × String := ([], fl2 sl.1 sl.2)

/-- THE PROJECTS OF STAGE S1, as a check: each action of the entry and of each module is a
list of statements of stage S1, and no module has a param. A term of the entry reads its own
states and the states of its plain instances (`a.n`); a term of a module reads its own
states. -/
def stageS1 (e : File) (plans : List Plan) : Bool :=
  e.actions.all (fun a =>
      stmtsS1 (okW (entryCtxOf e) (entryOki plans)) (entryOkc e plans) a.params a.body) &&
    plans.all (fun pl => pl.args.isEmpty && pl.inst.args.isEmpty && pl.file.params.isEmpty &&
      pl.file.actions.all (fun a =>
        stmtsS1 (okW (copyCtx e pl) (fun _ _ => false)) (instOkc pl.file) a.params a.body)) &&
    -- LIMIT OF THE REWRITE THEOREM (2026-11-17): a module of an instance has no Boolean
    -- state. The flat `unchanged` of a copy reads each of its states, and a Boolean read of a
    -- slot that holds no 0 or 1 is a fault, where the frame of the copy compares the slots.
    -- Only the theorems of the rewrite (`--stage`) need this check: `--trace` and the checks of
    -- a model never call `stageS1`, so they read such a model.
    plans.all (fun pl => pl.file.states.all (fun d => d.kind != .bool))

/-- ASSUMPTION the template of the module of each instance is the file of the module: the
module loads no file (`planOne` checks it). `closure_alone` proves the assumption for
each project (the kernel evaluates `closure` of one concrete project only). -/
def Closed (p : Project) (plans : List Plan) : Prop :=
  ∀ pl, pl ∈ plans → closure p pl.inst.module = [pl.file]

/-- A name is no entry of a list. -/
theorem not_contains {l : List String} {x : String} (h : (!l.contains x) = true) : x ∉ l := by
  simpa using h

/-- The left part of a list with distinct entries. -/
theorem nodup_left {α : Type} : ∀ (l1 l2 : List α), (l1 ++ l2).Nodup → l1.Nodup
  | [], _, _ => List.nodup_nil
  | a :: l1, l2, h => by
    simp only [List.cons_append, List.nodup_cons] at h ⊢
    exact ⟨fun hm => h.1 (List.mem_append_left _ hm), nodup_left l1 l2 h.2⟩

/-- The images of distinct entries under a function that keeps them apart. -/
theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨fun hm => ?_, nodup_map_inj f hf l h.2⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact h.1 (hf b a hfb ▸ hb)

/-- A state of a file, in `kinds`. -/
theorem kinds_state (f : File) (d : StateDecl) (h : d ∈ f.states) :
    (d.name, DeclKind.state d) ∈ f.kinds :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨d, h, rfl⟩))))))))

/-- An action of a file, in `kinds`. -/
theorem kinds_action (f : File) (a : Action) (h : a ∈ f.actions) :
    (a.name, DeclKind.action a) ∈ f.kinds :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, h, rfl⟩))))))

/-- An instance of a file, in `kinds`. -/
theorem kinds_inst (f : File) (i : Inst) (h : i ∈ f.insts) :
    (i.name, DeclKind.inst i) ∈ f.kinds :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, h, rfl⟩))

/-- A name of `kinds` is a name of the file. -/
theorem kinds_mem_names (f : File) (k : String) (v : DeclKind) (h : (k, v) ∈ f.kinds) :
    k ∈ f.allNames := by
  rw [← kinds_names]
  exact List.mem_map.mpr ⟨(k, v), h, rfl⟩

/-- The binders of an action are binders of its file. -/
theorem binders_action (f : File) (a : Action) (h : a ∈ f.actions) (z : String)
    (hz : z ∈ a.params ++ stmtsBinders a.body) : z ∈ f.binders :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, h, hz⟩))))))

/-- A state of the entry is a state of the flat file, with its name. -/
theorem flat_state_entry (p : Project) (e : File) (plans : List Plan) (d : StateDecl)
    (h : d ∈ e.states) :
    ∃ d', d' ∈ (flatOf true {} p e plans).states ∧ d'.name = d.name ∧ d'.kind = d.kind :=
  ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨d, h, rfl⟩), rfl, rfl⟩

/-- A state of the module of an instance is a state of the flat file, with its flat name. -/
theorem flat_state_inst (p : Project) (e : File) (plans : List Plan) (pl : Plan)
    (hpl : pl ∈ plans) (d : StateDecl) (h : d ∈ pl.file.states) :
    ∃ d', d' ∈ (flatOf true {} p e plans).states ∧ d'.name = flatName pl.inst.name d.name ∧
      d'.kind = d.kind :=
  ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨instFile true {} pl.inst.name pl.args pl.file, List.mem_map.mpr ⟨pl, hpl, rfl⟩,
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨d, h, rfl⟩, rfl⟩⟩), rfl, rfl⟩

/-- An action of the entry is in the flat file the action after the rename of the owner. -/
theorem flat_action_entry (p : Project) (e : File) (plans : List Plan) (a : Action)
    (h : a ∈ e.actions) :
    ({ name := a.name, params := a.params,
       body := flStmts (entryPass e plans).r a.params a.body } : Action) ∈
      (flatOf true {} p e plans).actions :=
  List.mem_append_left _ (List.mem_map.mpr ⟨a, h, rfl⟩)

/-- An action of the module of an instance is in the flat file the action after the two
passes. -/
theorem flat_action_inst (p : Project) (e : File) (plans : List Plan) (pl : Plan)
    (hpl : pl ∈ plans) (hargs : pl.args = []) (a : Action) (h : a ∈ pl.file.actions) :
    ({ name := flatName pl.inst.name a.name, params := a.params.map (instPass pl).β,
       body := flStmts (instPass pl).r (a.params.map (instPass pl).β)
         (bpStmts (instPass pl).β a.params a.body) } : Action) ∈
      (flatOf true {} p e plans).actions := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨instFile true {} pl.inst.name pl.args pl.file, List.mem_map.mpr ⟨pl, hpl, rfl⟩, ?_⟩)
  rw [hargs]
  exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨a, h, rfl⟩, rfl⟩

/-- The states of the flat file are the states of the layout, in its order. -/
theorem lay_flat (p : Project) (e : File) (plans : List Plan) :
    (layS1 e plans).map slotMap =
      (flatOf true {} p e plans).states.map (fun d => (([] : IPath), d.name)) := by
  simp [layS1, slotMap, flatOf, assemble, entryFile, instFile, bpFile, fl2, List.map_flatMap,
    List.flatMap_map, Function.comp_def]

/-- The table of the owner has the declared names of each instance. -/
theorem lookup_plans : ∀ (plans : List Plan), (plans.map (·.inst.name)).Nodup →
    ∀ pl, pl ∈ plans →
      (plans.map (fun pl => (pl.inst.name, pl.file.declNames))).lookup pl.inst.name =
        some pl.file.declNames
  | [], _, pl, h => by simp at h
  | q :: plans, hn, pl, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1
      simp
    · have hne : (pl.inst.name == q.inst.name) = false := by
        cases hk : (pl.inst.name == q.inst.name) with
        | false => rfl
        | true =>
          exfalso
          have e : pl.inst.name = q.inst.name := by simpa using hk
          exact hn.1 (e ▸ List.mem_map.mpr ⟨pl, h1, rfl⟩)
      simp only [List.map_cons, List.lookup_cons, hne]
      exact lookup_plans plans hn.2 pl h1

/-- A name that `okS` accepts has no path. -/
theorem okS_nil {c : Ctx} {path : Path} {x : String} (h : okS c path x = true) : path = [] := by
  simp only [okS, Bool.and_eq_true] at h
  exact List.isEmpty_iff.mp h.1

/-- With no instance to read, a name that the stage reads is a state of the module. -/
theorem okW_none {c : Ctx} {path : Path} {x : String}
    (h : okW c (fun _ _ => false) path x = true) : okS c path x = true := by
  simpa [okW] using h

/-- A state of a file is a declared name of the file. -/
theorem state_declName (f : File) (d : StateDecl) (h : d ∈ f.states) : d.name ∈ f.declNames :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨d, h, rfl⟩))))))

/-- THE COPY OF A PLAIN INSTANCE, from the entry: `child` of the reference gives the copy of
the module, with the file of the module as its template. -/
theorem descend_inst (w : World) (e : File) (pl : Plan)
    (hfi : findDecl [e] pl.inst.name = .inst pl.inst) (hidx : pl.inst.index = none)
    (hmaps : pl.inst.maps = none) (hargs : pl.inst.args = [])
    (hcl : closure w.proj pl.inst.module = [pl.file]) (hpar : pl.file.params = []) :
    ∀ n, descend w n (entryCtxOf e) [(pl.inst.name, none)] = pure (copyCtx e pl) ∨
      ∃ er, er ∈ deepMsgs ∧ descend w n (entryCtxOf e) [(pl.inst.name, none)] = .error er := by
  have hf : (entryCtxOf e).find pl.inst.name = .inst pl.inst := hfi
  intro n
  match n with
  | 0 => exact Or.inr ⟨_, by simp [deepMsgs], rfl⟩
  | 1 =>
    refine Or.inr ⟨"depth: the instances are too deep", by simp [deepMsgs], ?_⟩
    simp only [descend, hf, child]
    rfl
  | n + 2 =>
    refine Or.inl ?_
    simp only [descend, hf, child, hidx, hcl]
    cases w.proj.file? pl.inst.module <;>
      simp [hargs, hpar, hmaps, copyCtx, entryCtxOf, Ctx.path]

/-- The reference world of stage S1: the project with the layout of its state. -/
def refWorld (p : Project) (e : File) (plans : List Plan) : World :=
  { proj := p, lay := layS1 e plans }

/-- The flat world: the flat project with the same places of the state. -/
def flatWorld (p : Project) (e : File) (plans : List Plan) : World :=
  { proj := { files := [flatOf true {} p e plans], entry := e.name },
    lay := (layS1 e plans).map slotMap }

/-- An action with a name, from `any`. -/
theorem action_of_any {l : List Action} {a : String} (h : l.any (·.name == a) = true) :
    ∃ act, act ∈ l ∧ act.name = a := by
  obtain ⟨act, hact, hn⟩ := List.any_eq_true.mp h
  exact ⟨act, hact, by simpa using hn⟩

/-- A depth of zero refuses for depth; any other depth stays in the copy. -/
theorem descend_self (w : World) (c : Ctx) : ∀ n, descend w n c (plainPath []) = pure c ∨
    ∃ er, er ∈ deepMsgs ∧ descend w n c (plainPath []) = .error er
  | 0 => Or.inr ⟨_, by simp [deepMsgs], rfl⟩
  | _ + 1 => Or.inl rfl

/-- THE RESULT OF `flatten` IS LINKED: for a project of stage S1 that `flatten` accepts,
the entry and each copy of the reference satisfy `Copy` with the flat file. So the theorems
of `Correct.lean` hold for the rewrite. -/
theorem flatten_copy {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hcl : Closed p plans) :
    ∀ c π, Known e plans c π →
      Copy (Known e plans) (refWorld p e plans) (flatWorld p e plans)
        [flatOf true {} p e plans] c π := by
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn
  obtain ⟨⟨⟨⟨hfN, heN⟩, hpls⟩, hEB⟩, hiN⟩ := hn
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS
  obtain ⟨⟨hSe, hSp⟩, hSb⟩ := hS
  have hlayN : ((layS1 e plans).map slotMap).Nodup := by
    rw [lay_flat p e plans]
    have h1 : ((flatOf true {} p e plans).states.map (·.name)).Nodup :=
      nodup_left _ _ (nodup_left _ _ (nodup_left _ _ (nodup_left _ _ (nodup_left _ _
        (nodup_left _ _ (nodup_left _ _ (nodup_left _ _ hfN)))))))
    have h2 := nodup_map_inj (fun nm : String => (([] : IPath), nm))
      (fun a b h => (Prod.mk.inj h).2) _ h1
    simpa [List.map_map, Function.comp_def] using h2
  have hplan' : ∀ pl, pl ∈ plans → pl.inst ∈ e.insts ∧ pl.inst.index = none ∧
      pl.inst.maps = none := by
    intro pl hpl
    obtain ⟨i, hi, hok⟩ := mapM_mem (planOne p) e.insts plans (plan_mapM hplan) pl hpl
    obtain ⟨h1, h2, h3, _, _, _⟩ := planOne_ok hok
    subst h1
    exact ⟨hi, h2, h3⟩
  intro c π hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨pl, hpl, rfl, rfl⟩
  · -- the entry
    refine
      { nomaps := rfl
        renok :=
          { plain := fun path x h seg hseg => by
              rcases okW_cases h with h1 | h2
              · have hp := okS_nil h1
                subst hp
                simp at hseg
              · obtain ⟨sg, _, _, hp, hsi, _⟩ := entryOki_parts h2
                subst hp
                have hsg : seg = sg := by simpa using hseg
                rw [hsg]
                exact hsi
            ren := fun path x primed h => by
              rcases okW_cases h with h1 | h2
              · have hp := okS_nil h1
                subst hp
                rfl
              · obtain ⟨sg, pl, d, hp, hsi, hpl, hnm, hd, hdn⟩ := entryOki_parts h2
                subst hp
                have hl := lookup_plans plans hiN pl hpl
                have hcd : x ∈ pl.file.declNames := hdn ▸ state_declName pl.file d hd
                rw [hnm] at hl
                simp [entryPass, entryRen, hsi, hl, hcd, sig]
            inj := fun x z _ _ h => h
            own := fun x z _ _ h => h
            flat := fun path x z h hz hzz => by
              rcases okW_cases h with h1 | h2
              · have hp := okS_nil h1
                subst hp
                exact ⟨rfl, hzz⟩
              · exfalso
                obtain ⟨sg, pl, d, hp, _, hpl, hnm, hd, hdn⟩ := entryOki_parts h2
                subst hp
                have hzz' : z = flatName sg.name x := hzz
                have h1 := not_contains (hEB z hz)
                apply h1
                rw [hzz', ← hnm]
                exact List.mem_flatMap.mpr ⟨pl, hpl, List.mem_map.mpr
                  ⟨x, hdn ▸ state_declName pl.file d hd, rfl⟩⟩ }
        target := fun x => rfl
        nobool := fun h => absurd rfl h
        stateq := fun x hx => ?_
        slot := fun x hx => ?_
        call := fun path a hok => ?_
        inst := fun path x hx => ?_ }
    · obtain ⟨d, hd⟩ := okS_state hx
      obtain ⟨hmem, hname⟩ := find_state e x d hd
      obtain ⟨d', hd', hn', hk'⟩ := flat_state_entry p e plans d hmem
      refine ⟨d', ?_, fun d1 hd1 => ?_⟩
      · have := find_of_mem _ d'.name (.state d') hfN (kinds_state _ d' hd')
        rw [hn', hname] at this
        exact this
      · have h1 : DeclKind.state d = DeclKind.state d1 := hd.symm.trans hd1
        injection h1 with h1
        rw [← h1]
        exact hk'
    · obtain ⟨d, hd⟩ := okS_state hx
      obtain ⟨hmem, hname⟩ := find_state e x d hd
      refine findIdx_map slotMap (layS1 e plans) ([], x) hlayN ?_
      exact List.mem_append_left _ (List.mem_map.mpr ⟨d, hmem, by rw [hname]⟩)
    · match path, hok with
      | [], hok =>
        obtain ⟨act, hact, hname⟩ := action_of_any hok
        subst hname
        refine ⟨by simp, entryCtxOf e, entryPass e plans, act, Or.inl ⟨rfl, rfl⟩,
          descend_self _ _, find_of_mem e act.name (.action act) heN (kinds_action e act hact),
          ?_, rfl, fun z hz => binders_action e act hact z (List.mem_append_left _ hz),
          fun z hz => binders_action e act hact z (List.mem_append_right _ hz),
          hSe act hact⟩
        have := find_of_mem _ _ _ hfN (kinds_action _ _ (flat_action_entry p e plans act hact))
        show findDecl [flatOf true {} p e plans] act.name = _
        rw [this]
        show _ = DeclKind.action ⟨act.name, act.params.map id,
          flStmts _ (act.params.map id) (bpStmts id act.params act.body)⟩
        rw [List.map_id, bpStmts_id]
      | [seg], hok =>
        have hok' : entryOkc e plans [seg] a = true := hok
        simp only [entryOkc, Bool.and_eq_true] at hok'
        obtain ⟨hsi, hany⟩ := hok'
        obtain ⟨pl, hpl, hpp⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true] at hpp
        obtain ⟨hnm, hact'⟩ := hpp
        have hnm' : pl.inst.name = seg.name := by simpa using hnm
        obtain ⟨act, hact, hname⟩ := action_of_any hact'
        subst hname
        obtain ⟨hmi, hidx, hmaps⟩ := hplan' pl hpl
        obtain ⟨⟨⟨hargs, hiargs⟩, hpar⟩, hSa⟩ := hSp pl hpl
        have hsidx : seg.index = none := by
          cases hx : seg.index with
          | none => rfl
          | some v => simp [hx] at hsi
        have hplN := (hpls pl hpl).1.1
        have hseg : plainPath [seg] = [(pl.inst.name, none)] := by
          simp [plainPath, hnm']
        refine ⟨fun g hg => by
            have : g = seg := by simpa using hg
            rw [this]
            exact hsidx,
          copyCtx e pl, instPass pl, act, Or.inr ⟨pl, hpl, rfl, rfl⟩, ?_,
          find_of_mem pl.file act.name (.action act) hplN (kinds_action _ act hact), ?_, ?_,
          fun z hz => binders_action _ act hact z (List.mem_append_left _ hz),
          fun z hz => binders_action _ act hact z (List.mem_append_right _ hz),
          hSa act hact⟩
        · rw [hseg]
          exact descend_inst _ e pl
            (find_of_mem e pl.inst.name (.inst pl.inst) heN (kinds_inst e pl.inst hmi))
            hidx hmaps hiargs (hcl pl hpl) hpar
        · exact find_of_mem _ _ _ hfN
            (kinds_action _ _ (flat_action_inst p e plans pl hpl hargs act hact))
        · have hl := lookup_plans plans hiN pl hpl
          have hc : act.name ∈ pl.file.declNames :=
            List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.mpr ⟨act, hact, rfl⟩))))))
          rw [hnm'] at hl
          simp [entryPass, entryRen, hsidx, hl, hc, copyCtx, Ctx.path, fl2, hnm']
      | _ :: _ :: _, hok => simp [entryPass, entryOkc] at hok
    · obtain ⟨sg, pl, d, hp, hsi, hpl, hnm, hd, hdn⟩ := entryOki_parts hx
      subst hp
      subst hdn
      obtain ⟨hmi, hidx, hmaps⟩ := hplan' pl hpl
      obtain ⟨⟨⟨hargs, hiargs⟩, hpar⟩, hSa⟩ := hSp pl hpl
      have hplN := (hpls pl hpl).1.1
      have hfi : findDecl [e] pl.inst.name = .inst pl.inst :=
        find_of_mem e pl.inst.name (.inst pl.inst) heN (kinds_inst e pl.inst hmi)
      have hfd : findDecl [pl.file] d.name = .state d :=
        find_of_mem pl.file d.name (.state d) hplN (kinds_state pl.file d hd)
      obtain ⟨d', hd', hn', hk'⟩ := flat_state_inst p e plans pl hpl d hd
      have hfd' := find_of_mem _ d'.name (.state d') hfN (kinds_state _ d' hd')
      rw [hn'] at hfd'
      refine ⟨sg, copyCtx e pl, d, d', rfl, hsi, ?_, rfl, hfd, ?_, ?_, ?_, hk'⟩
      · rw [← hnm]
        exact descend_inst _ e pl hfi hidx hmaps hiargs (hcl pl hpl) hpar
      · rw [← hnm]
        exact hfd'
      · rw [← hnm]
        refine findIdx_map slotMap (layS1 e plans) ([(pl.inst.name, none)], d.name) hlayN ?_
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨pl, hpl, List.mem_map.mpr ⟨d, hd, rfl⟩⟩)
      · have hcl' : closure p pl.inst.module = [pl.file] := hcl pl hpl
        show lookupStatic p [e] [sg] d.name = .state d
        simp only [lookupStatic, List.map_cons, List.map_nil, tmplAt, ← hnm, hfi, hcl']
        exact hfd
  · -- the copy of a plain instance
    obtain ⟨hmi, hidx, hmaps⟩ := hplan' pl hpl
    obtain ⟨⟨⟨hargs, hiargs⟩, hpar⟩, hSa⟩ := hSp pl hpl
    obtain ⟨⟨hplN, hloc⟩, hfresh⟩ := hpls pl hpl
    have hstate : ∀ x, okS (copyCtx e pl) [] x = true →
        ∃ d, d ∈ pl.file.states ∧ d.name = x := by
      intro x hx
      obtain ⟨d, hd⟩ := okS_state hx
      exact ⟨d, find_state pl.file x d hd⟩
    have hds : ∀ x, okS (copyCtx e pl) [] x = true → x ∈ pl.file.declNames := by
      intro x hx
      obtain ⟨d, hd, hname⟩ := hstate x hx
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨d, hd, hname⟩))))))
    have hflatname : ∀ x, okS (copyCtx e pl) [] x = true →
        flatName pl.inst.name x ∈ (flatOf true {} p e plans).allNames := by
      intro x hx
      obtain ⟨d, hd, hname⟩ := hstate x hx
      obtain ⟨d', hd', hn', -⟩ := flat_state_inst p e plans pl hpl d hd
      have := kinds_mem_names _ _ _ (kinds_state _ d' hd')
      rw [hn', hname] at this
      exact this
    refine
      { nomaps := rfl
        renok :=
          { plain := fun path x h seg hseg => by
              have hp := okS_nil (okW_none h)
              subst hp
              simp at hseg
            ren := fun path x primed h => by
              have h1 := okW_none h
              have hp := okS_nil h1
              subst hp
              simp [instPass, tmplRen, hds x h1, copyCtx, Ctx.path, fl2, sig]
            inj := fun x z hx hz h => ?_
            own := fun x z hx hz h => ?_
            flat := fun path x z hx hz h => ?_ }
        target := fun x => rfl
        nobool := fun _ x d hd => by
          obtain ⟨hm, _⟩ := find_state pl.file x d hd
          have hb := hSb pl hpl d hm
          intro hk
          rw [hk] at hb
          exact absurd hb (by decide)
        stateq := fun x hx => ?_
        slot := fun x hx => ?_
        call := fun path a hok => ?_
        inst := fun path x hx => by simp [instPass] at hx }
    · -- inj
      have hx' := not_contains (hloc x (List.mem_append_left _ hx))
      have hz' := not_contains (hloc z (List.mem_append_left _ hz))
      simp only [instPass, bName] at h
      by_cases cx : pl.file.declNames.contains x = true
      · by_cases cz : pl.file.declNames.contains z = true
        · rw [if_pos cx, if_pos cz] at h
          exact localName_inj h
        · rw [if_pos cx, if_neg cz] at h
          exact absurd (List.mem_map.mpr ⟨x, by simpa using cx, h⟩) hz'
      · by_cases cz : pl.file.declNames.contains z = true
        · rw [if_neg cx, if_pos cz] at h
          exact absurd (List.mem_map.mpr ⟨z, by simpa using cz, h.symm⟩) hx'
        · rw [if_neg cx, if_neg cz] at h
          exact h
    · -- own
      have hx := okW_none hx
      have hxd := hds x hx
      have hx' := not_contains (hloc x (List.mem_append_right _ hxd))
      simp only [instPass, bName] at h
      by_cases cz : pl.file.declNames.contains z = true
      · rw [if_pos cz] at h
        exact absurd (List.mem_map.mpr ⟨z, by simpa using cz, h⟩) hx'
      · rw [if_neg cz] at h
        exact h
    · -- flat
      have hx := okW_none hx
      have hp := okS_nil hx
      subst hp
      have h1 := not_contains (hfresh z hz)
      have h2 := hflatname x hx
      have h' : bName pl.file.declNames z = flatName pl.inst.name x := h
      rw [← h'] at h2
      exact absurd h2 h1
    · obtain ⟨d, hd0⟩ := okS_state hx
      obtain ⟨hd, hname⟩ := find_state pl.file x d hd0
      obtain ⟨d', hd', hn', hk'⟩ := flat_state_inst p e plans pl hpl d hd
      refine ⟨d', ?_, fun d1 hd1 => ?_⟩
      · have := find_of_mem _ d'.name (.state d') hfN (kinds_state _ d' hd')
        rw [hn', hname] at this
        exact this
      · have h1 : DeclKind.state d = DeclKind.state d1 := hd0.symm.trans hd1
        injection h1 with h1
        rw [← h1]
        exact hk'
    · obtain ⟨d, hd, hname⟩ := hstate x hx
      refine findIdx_map slotMap (layS1 e plans) ([(pl.inst.name, none)], x) hlayN ?_
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨pl, hpl, List.mem_map.mpr ⟨d, hd, by rw [hname]⟩⟩)
    · simp only [instPass, instOkc, Bool.and_eq_true] at hok
      have hp : path = [] := List.isEmpty_iff.mp hok.1
      subst hp
      obtain ⟨act, hact, hname⟩ := action_of_any hok.2
      subst hname
      have hc : act.name ∈ pl.file.declNames :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨act, hact, rfl⟩))))))
      refine ⟨by simp, copyCtx e pl, instPass pl, act, Or.inr ⟨pl, hpl, rfl, rfl⟩,
        descend_self _ _, find_of_mem pl.file act.name (.action act) hplN
          (kinds_action _ act hact),
        find_of_mem _ _ _ hfN
          (kinds_action _ _ (flat_action_inst p e plans pl hpl hargs act hact)), ?_,
        fun z hz => binders_action _ act hact z (List.mem_append_left _ hz),
        fun z hz => binders_action _ act hact z (List.mem_append_right _ hz),
        hSa act hact⟩
      simp [instPass, tmplRen, hc, copyCtx, Ctx.path, fl2]

/-! ## The template of a file that loads no file -/

/-- A loop that keeps a property of its state keeps it to its end. -/
theorem forIn_inv {α β : Type} (Inv : β → Prop) (body : α → β → Id (ForInStep β)) :
    ∀ (l : List α) (b : β), Inv b →
      (∀ a b, Inv b → ∃ b', body a b = pure (ForInStep.yield b') ∧ Inv b') →
      ∃ b', forIn l b body = pure b' ∧ Inv b'
  | [], b, hb, _ => ⟨b, by simp, hb⟩
  | a :: l, b, hb, h => by
    obtain ⟨b1, e1, h1⟩ := h a b hb
    obtain ⟨b2, e2, h2⟩ := forIn_inv Inv body l b1 h1 h
    refine ⟨b2, ?_, h2⟩
    simp only [List.forIn_cons, e1, pure_bind]
    exact e2

/-- A loop whose body changes nothing changes nothing. -/
theorem forIn_same {α β : Type} (body : α → β → Id (ForInStep β)) :
    ∀ (l : List α) (b : β), (∀ a, a ∈ l → ∀ b, body a b = pure (ForInStep.yield b)) →
      forIn l b body = pure b
  | [], b, _ => by simp
  | a :: l, b, h => by
    simp only [List.forIn_cons, h a (by simp) b, pure_bind]
    exact forIn_same body l b (fun x hx => h x (by simp [hx]))

/-- The same, with what follows the loop. -/
theorem forIn_inv_bind {α β γ : Type} (Inv : β → Prop) (body : α → β → Id (ForInStep β))
    (l : List α) (b : β) (k : β → Id γ) (c : γ) (hb : Inv b)
    (h : ∀ a b, Inv b → ∃ b', body a b = pure (ForInStep.yield b') ∧ Inv b')
    (hk : ∀ b', Inv b' → k b' = c) : (forIn l b body >>= k) = c := by
  obtain ⟨b', e, hi⟩ := forIn_inv Inv body l b hb h
  rw [e]
  exact hk b' hi

/-- `use` lines that each name the module of an instance add no name. -/
theorem closeUses_targets (targets : List String) : ∀ (us : List Use) (names work : List String),
    (∀ u, u ∈ us → targets.contains u.file = true) →
      closeUses targets us names work = (names, work)
  | [], _, _, _ => rfl
  | u :: us, names, work, h => by
    have h1 : u.file ∈ targets := by simpa using h u (by simp)
    have ih := closeUses_targets targets us names work (fun x hx => h x (by simp [hx]))
    simp only [closeUses, List.contains_eq_mem, h1, decide_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, if_false]
    exact ih

/-- With no work left the rounds add no name. -/
theorem closeLoop_nil (p : Project) (targets : List String) : ∀ (n : Nat) (names : List String),
    closeLoop p targets n names [] = names
  | 0, _ => rfl
  | n + 1, names => by
    simp [closeLoop, closeRound, closeLoop_nil p targets n]

/-- THE TEMPLATE OF A FILE THAT LOADS NO FILE OF ITS OWN IS THE FILE: each `use` line of the
file names the module of an instance, which is no part of the template. -/
theorem closure_alone (p : Project) (root : String) (f : File) (hf : p.file? root = some f)
    (hu : ∀ u, u ∈ f.uses → p.targets.contains u.file = true) : closure p root = [f] := by
  have h1 : closeRound p p.targets [root] [root] [] = ([root], []) := by
    simp [closeRound, hf, closeUses_targets p.targets f.uses [root] [] hu]
  simp [closure, closeLoop, h1, closeLoop_nil, hf]

/-- The first entry that a filter keeps, when it keeps one. -/
theorem find_of_filter {α : Type} (q : α → Bool) : ∀ (l : List α) (a : α),
    l.filter q = [a] → l.find? q = some a
  | [], a, h => by simp at h
  | x :: l, a, h => by
    cases hq : q x with
    | false =>
      simp only [List.filter_cons, hq] at h
      simp only [List.find?_cons, hq]
      exact find_of_filter q l a h
    | true =>
      simp only [List.filter_cons, hq] at h
      simp only [List.find?_cons, hq]
      exact congrArg some (List.cons.inj h).1

/-- THE TEMPLATE OF THE MODULE OF EACH PLAN IS ITS FILE: `Closed` holds for the plans that
`plan` accepts. -/
theorem plan_closed {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans) :
    Closed p plans := by
  intro pl hpl
  obtain ⟨i, _, hok⟩ := mapM_mem (planOne p) e.insts plans (plan_mapM hplan) pl hpl
  obtain ⟨h1, _, _, hf, _, hu⟩ := planOne_ok hok
  subst h1
  refine closure_alone p _ pl.file (find_of_filter _ _ _ hf) (fun u hu' => ?_)
  rw [hu] at hu'
  simp at hu'

end Talia.Ref
