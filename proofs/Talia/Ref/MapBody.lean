import Talia.Ref.Maps
import Talia.Ref.FuelRun

/-!
# Composition of keyed writes

The continuation runs in the caller's scope, not the generated key binder's scope.
These lemmas retain the complete `Part`, including labels, events and dead paths.
-/

namespace Talia.Ref

/-- Evaluate the right sides of a scalar `next`, in source order. -/
def nextValues (w : World) (n : Nat) (c : Ctx) (sc : Scope) (s : St)
    (ws : List (String × Term)) : Res (List (IPath × String × Int)) :=
  ws.mapM (fun wr => do
    let k ← match c.find wr.1 with
      | .state d => pure d.kind
      | _ => throw s!"refused: a write to {wr.1}, which is no state of the module"
    let v ← eval .scopeFirst (decls w n c) termFuel sc s s wr.2 >>= encodeVal k
    pure (c.path, wr.1, v))

/-- A source write keeps the map name and key separate until slots are encoded. -/
structure SourceWrite where
  path : IPath
  name : String
  key : Option Int
  value : Int

/-- A source execution part retains the same path observations as `Part`. -/
structure SourcePart where
  alive : Bool := true
  writes : List SourceWrite := []
  labels : List Label := []
  events : List (String × Bool) := []

/-- Encode one source write as the slot used by the expanded reference. -/
def SourceWrite.toSlot (wr : SourceWrite) : IPath × String × Int :=
  (wr.path, match wr.key with | none => wr.name | some v => slotName wr.name v, wr.value)

/-- Encode all observations, preserving their order. -/
def SourcePart.toSlots (p : SourcePart) : Part :=
  { alive := p.alive, writes := p.writes.map SourceWrite.toSlot,
    labels := p.labels, events := p.events }

/-- The scalar slot associated with a source target. -/
def sourceSlotName (name : String) : Option Int → String
  | none => name
  | some v => slotName name v

/-- A source location distinguishes a scalar from an entry of a finite map. -/
abbrev SourceAddr := IPath × String × Option Int

/-- The source layout records map keys as keys, not as generated names. -/
abbrev SourceLayout := List SourceAddr

/-- Source values use the order of a source layout; map entries remain keyed
locations in that layout. -/
structure SourceState where
  layout : SourceLayout
  values : Array Int

/-- The expanded location corresponding to a source location. -/
def SourceAddr.toSlot (a : SourceAddr) : IPath × String :=
  (a.1, sourceSlotName a.2.1 a.2.2)

/-- The location written by a source write. -/
def SourceWrite.addr (wr : SourceWrite) : SourceAddr :=
  (wr.path, wr.name, wr.key)

/-- Read an encoded source value at a scalar or a map key. -/
def SourceState.get? (s : SourceState) (a : SourceAddr) : Option Int :=
  (s.layout.findIdx? (· == a)).bind (fun i => s.values[i]?)

/-- Read an encoded source location, preserving the reference's missing-state
and short-state failures. -/
def sourceReadRaw (layout : SourceLayout) (values : St) (a : SourceAddr) : Res Int :=
  match layout.findIdx? (· == a) with
  | some i =>
    match values[i]? with
    | some v => pure v
    | none => throw "refused: a state is read where no state exists"
  | none => throw s!"refused: {fullName a.1 (sourceSlotName a.2.1 a.2.2)} is no state"

/-- Apply pending source writes in order, detecting duplicates only here.
Fault names use the expanded spelling required by the reference diagnostic;
the source lookup itself uses the separate map key. -/
def sourceApplyLoop (layout : SourceLayout) :
    List SourceWrite → Array Int → List Nat → Res (Array Int)
  | [], values, _ => pure values
  | wr :: rest, values, done =>
    match layout.findIdx? (· == wr.addr) with
    | some i =>
      if done.contains i then
        throw s!"fault: two writes to {fullName wr.path (sourceSlotName wr.name wr.key)} in one step"
      else if i ≥ values.size then throw "refused: a write where no state exists"
      else sourceApplyLoop layout rest (values.set! i wr.value) (i :: done)
    | none =>
      throw s!"refused: a step writes {fullName wr.path (sourceSlotName wr.name wr.key)}, which has no state of its own (an instance with maps takes no step)"

/-- A source step keeps its layout and applies its pending writes. -/
def sourceApplyWrites (s : SourceState) (writes : List SourceWrite) : Res SourceState := do
  let values ← sourceApplyLoop s.layout writes s.values []
  pure { s with values }

/-- Related source and expanded states have the same values in corresponding
locations. This relation is representation-based, not a reader-origin claim. -/
def SourceState.Rel (s : SourceState) (lay : Layout) (slots : St) : Prop :=
  s.layout.map SourceAddr.toSlot = lay ∧ s.values = slots

/-- Source locations belonging to a declaration, in its original key order. -/
def sourceStateAddrs (mk : MapKeys) (path : IPath) (d : StateDecl) : SourceLayout :=
  match mk.lookup d.name with
  | some keys => keys.map (fun v => (path, d.name, some v))
  | none => [(path, d.name, none)]

/-- Encoding the source locations of declarations gives exactly the expanded
state locations, preserving their order. -/
theorem sourceStateAddrs_toSlots (mk : MapKeys) (path : IPath) :
    ∀ states : List StateDecl,
      (states.flatMap (sourceStateAddrs mk path)).map SourceAddr.toSlot =
        (expandStates mk states).map (fun d => (path, d.name))
  | [] => rfl
  | d :: rest => by
    have ih := sourceStateAddrs_toSlots mk path rest
    unfold expandStates at ih
    simp only [List.flatMap_cons, List.map_append, expandStates]
    cases hk : mk.lookup d.name with
    | none => simp [sourceStateAddrs, hk, SourceAddr.toSlot, sourceSlotName,
        ih]
    | some keys => simp [sourceStateAddrs, hk, SourceAddr.toSlot, sourceSlotName,
        ih, List.map_map, Function.comp_def]

/-- The source locations of the entry closure, in the same file and
declaration order as initialization and layout construction. -/
def sourceEntryLayout (q : Project) (mk : MapKeys) : SourceLayout :=
  (closure q q.entry).flatMap (fun f =>
    f.states.flatMap (sourceStateAddrs mk []))

/-- Correspondence of the data that the source-closure traversal observes.
It does not assert equality of file contents or of expanded state layouts. -/
def SameUseGraph (q q' : Project) : Prop :=
  q.entry = q'.entry ∧ q.files.length = q'.files.length ∧ q.targets = q'.targets ∧
  ∀ name, (q.file? name).map (·.uses) = (q'.file? name).map (·.uses)

/-- A successful ordered `mapM` preserves the observation of the first
matching name when each transformed element preserves both fields. -/
theorem mapM_find_observation {α β γ : Type} (f : α → Res β)
    (sourceName : α → String) (targetName : β → String)
    (sourceView : α → γ) (targetView : β → γ)
    (hfields : ∀ a b, f a = .ok b →
      targetName b = sourceName a ∧ targetView b = sourceView a) :
    ∀ (xs : List α) (ys : List β) (name : String), xs.mapM f = .ok ys →
      (xs.find? (fun a => sourceName a == name)).map sourceView =
        (ys.find? (fun b => targetName b == name)).map targetView
  | [], ys, _, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst ys
    rfl
  | a :: rest, ys, name, h => by
    simp only [List.mapM_cons] at h
    cases hf : f a with
    | error err => simp [hf, bind, Except.bind] at h
    | ok b =>
      cases hr : rest.mapM f with
      | error err => simp [hf, hr, bind, Except.bind] at h
      | ok bs =>
        simp only [hf, hr, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h
        subst ys
        obtain ⟨hname, hview⟩ := hfields a b hf
        cases ht : (sourceName a == name) with
        | false =>
          have ht' : (targetName b == name) = false := by simpa [hname] using ht
          simp only [List.find?_cons, ht, ht']
          exact mapM_find_observation f sourceName targetName sourceView targetView
            hfields rest bs name hr
        | true =>
          have ht' : (targetName b == name) = true := by simpa [hname] using ht
          simp only [List.find?_cons, ht, ht', Option.map_some, Option.some.injEq]
          exact hview.symm

/-- Expansion preserves the use graph observed by entry-closure traversal,
including first-file lookup when a project contains duplicate file names. -/
theorem expandProject_sameUseGraph {mk : MapKeys} {q q' : Project}
    (h : expandProject mk q = .ok q') : SameUseGraph q q' := by
  unfold expandProject at h
  cases hfs : q.files.mapM (expandFile mk) with
  | error err => simp [hfs, bind, Except.bind] at h
  | ok files =>
    simp only [hfs, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h
    cases h
    have hnames := mapM_map_eq (expandFile mk) (·.name) (·.name)
      (fun _ _ he => (expandFile_ok he).1) q.files files hfs
    have hmodules := mapM_map_eq (expandFile mk)
      (fun f => f.insts.map (·.module)) (fun f => f.insts.map (·.module))
       (fun source target he => by
         have hfile := expandFile_ok he
         obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ := hfile
         change target.insts.map (·.module) = source.insts.map (·.module)
         rw [hi])
      q.files files hfs
    refine ⟨rfl, ?_, ?_, ?_⟩
    · have hl := congrArg List.length hnames
      simpa using hl.symm
    · have ht := flatMap_of_map_eq (fun f : File => f.insts.map (·.module))
        (fun f : File => f.insts.map (·.module)) q.files files hmodules
      simpa [Project.targets] using ht.symm
    · intro name
      exact mapM_find_observation (expandFile mk) (·.name) (·.name) (·.uses) (·.uses)
        (fun _ _ he => ⟨(expandFile_ok he).1, (expandFile_ok he).2.1⟩)
        q.files files name hfs

/-- One closure round depends on a project only through its file-name lookup
and the `uses` field of each found file. -/
theorem closeRound_sameUses (q q' : Project)
    (h : ∀ name, (q.file? name).map (·.uses) = (q'.file? name).map (·.uses))
    (targets : List String) :
    ∀ (cur names work : List String),
      closeRound q targets cur names work = closeRound q' targets cur names work := by
  intro cur
  induction cur with
  | nil => intro names work; rfl
  | cons name rest ih =>
    intro names work
    have hu := h name
    cases hf : q.file? name with
    | none =>
      cases hg : q'.file? name with
      | none =>
        simp only [closeRound, hf, hg]
        exact ih names work
      | some g => simp [hf, hg] at hu
    | some f =>
      cases hg : q'.file? name with
      | none => simp [hf, hg] at hu
      | some g =>
        simp only [hf, hg, Option.map_some, Option.some.injEq] at hu
        simp only [closeRound, hf, hg, hu]
        exact ih _ _

/-- Repeating the closure traversal preserves the same ordered worklist
when its file-use observations agree. -/
theorem closeLoop_sameUses (q q' : Project)
    (h : ∀ name, (q.file? name).map (·.uses) = (q'.file? name).map (·.uses))
    (targets : List String) :
    ∀ (fuel : Nat) (names work : List String),
      closeLoop q targets fuel names work = closeLoop q' targets fuel names work
  | 0, _, _ => rfl
  | fuel + 1, names, work => by
    simp only [closeLoop]
    rw [closeRound_sameUses q q' h targets work names []]
    exact closeLoop_sameUses q q' h targets fuel _ _

/-- Equal use graphs give the same ordered closure-name list. Pairing the
actual files at those names is a separate lookup-preservation obligation. -/
theorem SameUseGraph.closure_names {q q' : Project} (h : SameUseGraph q q') :
    closeLoop q q.targets (q.files.length + 1) [q.entry] [q.entry] =
      closeLoop q' q'.targets (q'.files.length + 1) [q'.entry] [q'.entry] := by
  rcases h with ⟨he, hl, ht, hu⟩
  rw [he, hl, ht]
  exact closeLoop_sameUses q q' hu q'.targets _ _ _

/-- Processing `use` lines never introduces a repeated closure name. -/
theorem closeUses_names_nodup (targets : List String) :
    ∀ (uses : List Use) (names work : List String), names.Nodup →
      (closeUses targets uses names work).1.Nodup
  | [], _, _, hn => hn
  | u :: rest, names, work, hn => by
    simp only [closeUses]
    split
    · rename_i hc
      have hnew : u.file ∉ names := by
        simp at hc
        exact hc.1
      apply closeUses_names_nodup targets rest (names ++ [u.file]) (u.file :: work)
      apply List.nodup_append.mpr
      refine ⟨hn, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      have ha' : a = u.file := hab.trans hb
      exact hnew (ha' ▸ ha)
    · exact closeUses_names_nodup targets rest names work hn

/-- A complete closure round also preserves name uniqueness. -/
theorem closeRound_names_nodup (q : Project) (targets : List String) :
    ∀ (cur names work : List String), names.Nodup →
      (closeRound q targets cur names work).1.Nodup
  | [], _, _, hn => hn
  | name :: rest, names, work, hn => by
    cases hf : q.file? name with
    | none =>
      simpa [closeRound, hf] using closeRound_names_nodup q targets rest names work hn
    | some f =>
      simpa [closeRound, hf] using
        closeRound_names_nodup q targets rest
          (closeUses targets f.uses names work).1
          (closeUses targets f.uses names work).2
          (closeUses_names_nodup targets f.uses names work hn)

/-- Closure's ordered name list remains duplicate-free at every depth. -/
theorem closeLoop_names_nodup (q : Project) (targets : List String) :
    ∀ (fuel : Nat) (names work : List String), names.Nodup →
      (closeLoop q targets fuel names work).Nodup
  | 0, _, _, hn => hn
  | fuel + 1, names, work, hn => by
    simp only [closeLoop]
    exact closeLoop_names_nodup q targets fuel _ _
      (closeRound_names_nodup q targets work names [] hn)

/-- A file found by name carries that same name. -/
theorem Project.file_name_of_lookup {q : Project} {name : String} {f : File}
    (h : q.file? name = some f) : f.name = name := by
  unfold Project.file? at h
  have hf := List.find?_some h
  simpa using hf

/-- Looking up distinct names cannot return the same file twice. -/
theorem filterMap_files_nodup (q : Project) :
    ∀ names : List String, names.Nodup → (names.filterMap q.file?).Nodup
  | [], _ => by simp
  | name :: rest, hn => by
    simp only [List.nodup_cons] at hn
    cases hf : q.file? name with
    | none =>
      simpa [hf] using filterMap_files_nodup q rest hn.2
    | some f =>
      have hnot : f ∉ rest.filterMap q.file? := by
        intro hm
        obtain ⟨other, ho, hother⟩ := List.mem_filterMap.mp hm
        have hname := Project.file_name_of_lookup hf
        have hotherName := Project.file_name_of_lookup hother
        have he : name = other := hname.symm.trans hotherName
        exact hn.1 (he.symm ▸ ho)
      simp [hf, hnot, filterMap_files_nodup q rest hn.2]

theorem closure_files_nodup (q : Project) (root : String) :
    (closure q root).Nodup := by
  unfold closure
  apply filterMap_files_nodup
  apply closeLoop_names_nodup
  simp

/-- Pointwise equality of optional list observations lifts through an ordered
closure name list, including missing file names. -/
theorem filterMap_flatMap_observation {α β γ δ : Type}
    (f : δ → Option α) (g : δ → Option β)
    (sourceView : α → List γ) (targetView : β → List γ)
    (h : ∀ x, (f x).map sourceView = (g x).map targetView) :
    ∀ names : List δ,
      (names.filterMap f).flatMap sourceView =
        (names.filterMap g).flatMap targetView
  | [] => rfl
  | x :: rest => by
    have hv := h x
    have ih := filterMap_flatMap_observation f g sourceView targetView h rest
    cases hf : f x with
    | none =>
      cases hg : g x with
      | none => simpa [hf, hg] using ih
      | some b => simp [hf, hg] at hv
    | some a =>
      cases hg : g x with
      | none => simp [hf, hg] at hv
      | some b =>
        simp only [hf, hg, Option.map_some, Option.some.injEq] at hv
        simp [hf, hg, hv, ih]

/-- Use-graph equality plus paired first-file state observations gives ordered
entry-closure state alignment. -/
theorem SameUseGraph.closure_states {q q' : Project} (mk : MapKeys)
    (h : SameUseGraph q q')
    (hstates : ∀ name,
      (q.file? name).map (fun f => expandStates mk f.states) =
        (q'.file? name).map (·.states)) :
    (closure q' q'.entry).flatMap (·.states) =
      (closure q q.entry).flatMap (fun f => expandStates mk f.states) := by
  have hnames := h.closure_names
  unfold closure
  rw [← hnames]
  exact (filterMap_flatMap_observation q.file? q'.file?
    (fun f => expandStates mk f.states) (·.states) hstates _).symm

/-- Expansion preserves first-file lookup and expands the states of the file
found at that position. -/
theorem expandProject_state_lookup {mk : MapKeys} {q q' : Project}
    (h : expandProject mk q = .ok q') (name : String) :
    (q.file? name).map (fun f => expandStates mk f.states) =
      (q'.file? name).map (·.states) := by
  unfold expandProject at h
  cases hfs : q.files.mapM (expandFile mk) with
  | error err => simp [hfs, bind, Except.bind] at h
  | ok files =>
    simp only [hfs, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h
    cases h
    exact mapM_find_observation (expandFile mk) (·.name) (·.name)
      (fun f => expandStates mk f.states) (·.states)
      (fun _ _ he => ⟨(expandFile_ok he).1, (expandFile_ok he).2.2.2.2.1⟩)
      q.files files name hfs

/-- The actual project expansion aligns the ordered original and expanded
entry-closure state lists. -/
theorem expandProject_closure_states {mk : MapKeys} {q q' : Project}
    (h : expandProject mk q = .ok q') :
    (closure q' q'.entry).flatMap (·.states) =
      (closure q q.entry).flatMap (fun f => expandStates mk f.states) :=
  (expandProject_sameUseGraph h).closure_states mk (expandProject_state_lookup h)

/-- Encoding a list of source files preserves the order of all their expanded
state declarations. This does not assume that an arbitrary world layout is
the project's actual `layoutOf`; that link is a separate obligation. -/
theorem sourceFilesLayout_toSlots (mk : MapKeys) (path : IPath) :
    ∀ files : List File,
      (files.flatMap (fun f => f.states.flatMap (sourceStateAddrs mk path))).map
          SourceAddr.toSlot =
        (files.flatMap (fun f => expandStates mk f.states)).map
          (fun d => (path, d.name))
  | [] => rfl
  | f :: rest => by
    simp only [List.flatMap_cons, List.map_append]
    rw [sourceStateAddrs_toSlots, sourceFilesLayout_toSlots mk path rest]

/-- The source entry layout is constructed from the original closure, not
supplied independently by a caller. -/
theorem sourceEntryLayout_toSlots (q : Project) (mk : MapKeys) :
    (sourceEntryLayout q mk).map SourceAddr.toSlot =
      ((closure q q.entry).flatMap (fun f => expandStates mk f.states)).map
        (fun d => (([] : IPath), d.name)) := by
  exact sourceFilesLayout_toSlots mk [] (closure q q.entry)

/-- A relation tied to the source entry declarations. In particular, plain
`SourceState.Rel` alone does not imply that either layout was constructed
from the project. -/
def SourceState.EntryRel (q : Project) (mk : MapKeys)
    (s : SourceState) (lay : Layout) (slots : St) : Prop :=
  s.layout = sourceEntryLayout q mk ∧ s.Rel lay slots

/-- Values stored in the constructed source entry layout relate to the same
values in its encoded layout. This does not claim that `layoutOf` has yet
been shown to produce that encoded layout. -/
theorem SourceState.entry_related (q : Project) (mk : MapKeys) (values : St) :
    (SourceState.mk (sourceEntryLayout q mk) values).EntryRel q mk
      ((sourceEntryLayout q mk).map SourceAddr.toSlot) values :=
  ⟨rfl, rfl, rfl⟩

/-- With no instances in the entry closure, `layoutOf` uses exactly the
ordered state declarations of that closure. -/
theorem layoutOf_no_entry_instances (q : Project)
    (h : (entryCtx q).insts = []) :
    layoutOf q =
      .ok (((closure q q.entry).flatMap (·.states)).map
        (fun d => (([] : IPath), d.name))) := by
  have hc : allCtxs { proj := q, lay := [] } 64 (entryCtx q) =
      .ok [entryCtx q] := by
    change allCtxs { proj := q, lay := [] } (63 + 1) (entryCtx q) = _
    rw [allCtxs]
    simp [h, pure, Except.pure, bind, Except.bind]
  rw [layoutOf, hc, ok_bind]
  simp [entryCtx, Ctx.maps, Ctx.states, Ctx.files, Ctx.path, pure, Except.pure]

/-- The remaining closure-alignment obligation needed to connect the
constructed source entry layout to the reference's actual `layoutOf`. The
equality of closure state lists is deliberately explicit here; it is not a
consequence of `SourceState.Rel` and still has to be proved from expansion. -/
theorem sourceEntryLayout_layoutOf_of_closure
    (q q' : Project) (mk : MapKeys)
    (hi : (entryCtx q').insts = [])
    (hc : (closure q' q'.entry).flatMap (·.states) =
      (closure q q.entry).flatMap (fun f => expandStates mk f.states)) :
    layoutOf q' = .ok ((sourceEntryLayout q mk).map SourceAddr.toSlot) := by
  rw [layoutOf_no_entry_instances q' hi, hc, sourceEntryLayout_toSlots]

/-- Every file in the admitted expansion has exactly the encoded source
layout, including ordinary scalar states. -/
theorem ExpandsFile.source_state_layout {mk : MapKeys} {f g : File}
    (h : ExpandsFile mk f g) (path : IPath) :
    (f.states.flatMap (sourceStateAddrs mk path)).map SourceAddr.toSlot =
      g.states.map (fun d => (path, d.name)) := by
  rw [h.2.2.2.2.1]
  exact sourceStateAddrs_toSlots mk path f.states

/-- Each expanded file of an admitted nonempty map expansion has a source
file whose scalar and keyed locations encode to its state locations. -/
theorem Expands.source_file_layout {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    {g : File} (hg : g ∈ q'.files) (path : IPath) :
    ∃ f ∈ q.files,
      (f.states.flatMap (sourceStateAddrs mk path)).map SourceAddr.toSlot =
        g.states.map (fun d => (path, d.name)) := by
  rcases h with ⟨_, hmk, _⟩ | ⟨_, _, _, _, _, _, hproject, _, _, _⟩
  · rw [hmk] at hm
    simp at hm
  · obtain ⟨f, hf, hfile⟩ := hproject.2.2 g hg
    exact ⟨f, hf, hfile.source_state_layout path⟩

/-- A component of a duplicate-free flattened list is duplicate-free. -/
theorem nodup_flatMap_member {α β : Type} (view : α → List β) :
    ∀ (all : List α) (a : α),
      (all.flatMap view).Nodup → a ∈ all → (view a).Nodup
  | [], _, _, hm => by simp at hm
  | first :: rest, a, hn, hm => by
    simp only [List.flatMap_cons, List.nodup_append] at hn
    rcases List.mem_cons.mp hm with he | hm
    · subst a
      exact hn.1
    · exact nodup_flatMap_member view rest a hn.2.1 hm

/-- Distinct components of a duplicate-free flattened list have disjoint
values, even if the input list contains equal empty components. -/
theorem nodup_flatMap_disjoint {α β : Type} (view : α → List β) :
    ∀ (all : List α) (a b : α),
      (all.flatMap view).Nodup → a ∈ all → b ∈ all → a ≠ b →
      ∀ x ∈ view a, ∀ y ∈ view b, x ≠ y
  | [], _, _, _, ha, _, _ => by simp at ha
  | first :: rest, a, b, hn, ha, hb, hab => by
    simp only [List.flatMap_cons, List.nodup_append] at hn
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      rcases List.mem_cons.mp hb with hb | hb
      · subst b
        exact False.elim (hab rfl)
      · intro x hx y hy
        exact hn.2.2 x hx y (List.mem_flatMap.mpr ⟨b, hb, hy⟩)
    · rcases List.mem_cons.mp hb with hb | hb
      · subst b
        intro x hx y hy he
        exact hn.2.2 y hy x (List.mem_flatMap.mpr ⟨a, ha, hx⟩) he.symm
      · exact nodup_flatMap_disjoint view rest a b hn.2.1 ha hb hab

/-- A duplicate-free selection of components from a globally duplicate-free
flattened list remains duplicate-free, even if the selection changes order. -/
theorem nodup_flatMap_selection {α β : Type} (view : α → List β) (all : List α)
    (hall : (all.flatMap view).Nodup) :
    ∀ selected : List α, selected.Nodup →
      (∀ a ∈ selected, a ∈ all) → (selected.flatMap view).Nodup
  | [], _, _ => by simp
  | a :: rest, hn, hm => by
    simp only [List.nodup_cons] at hn
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_flatMap_member view all a hall (hm a (by simp)), ?_, ?_⟩
    · apply nodup_flatMap_selection view all hall rest hn.2
      intro b hb
      exact hm b (by simp [hb])
    · intro x hx y hy
      obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy
      have hab : a ≠ b := by
        intro he
        apply hn.1
        simpa [he] using hb
      exact nodup_flatMap_disjoint view all a b hall (hm a (by simp))
        (hm b (by simp [hb])) hab x hx y hyb

/-- Adding the entry path to distinct names preserves uniqueness. -/
theorem entrySlots_nodup :
    ∀ names : List String, names.Nodup →
      (names.map (fun x => (([] : IPath), x))).Nodup
  | [], _ => by simp
  | x :: rest, hn => by
    simp only [List.nodup_cons] at hn
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      have hyx : y = x := congrArg Prod.snd he
      subst y
      exact hn.1 hy
    · exact entrySlots_nodup rest hn.2

/-- The existing no-instance admission also applies to the expanded entry
closure. It does not rely on a separately supplied source-world assumption. -/
theorem Expands.expanded_entry_no_instances {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk) :
    (entryCtx q').insts = [] := by
  have hfields : ∀ g ∈ closure q' q'.entry, g.insts = [] := by
    intro g hg
    rcases h with ⟨_, he, _⟩ | h
    · rw [he] at hm
      simp at hm
    · have hn := h.2.1
      have hproject := h.2.2.2.2.2.2.1
      obtain ⟨f, hf, hfile⟩ := hproject.2.2 g (closure_file_member hg)
      have hnot := (List.any_eq_false.mp hn) f hf
      have hfempty : f.insts = [] := by
        cases he : f.insts with
        | nil => rfl
        | cons a rest => simp [he] at hnot
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hinst, _⟩ := hfile
      rw [hinst, hfempty]
  have hflat : ∀ fs : List File, (∀ f ∈ fs, f.insts = []) →
      fs.flatMap (·.insts) = [] := by
    intro fs
    induction fs with
    | nil => intro _; rfl
    | cons f rest ih =>
      intro hf
      simp only [List.flatMap_cons]
      rw [hf f (by simp)]
      simp only [List.nil_append]
      apply ih
      intro g hg
      exact hf g (by simp [hg])
  simpa [entryCtx, Ctx.insts] using hflat _ hfields

/-- Once ordered closure alignment is established, no extra instance
premise is needed to identify the expanded reference layout. -/
theorem Expands.source_entry_layoutOf_of_closure {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (hc : (closure q' q'.entry).flatMap (·.states) =
      (closure q q.entry).flatMap (fun f => expandStates mk f.states)) :
    layoutOf q' = .ok ((sourceEntryLayout q mk).map SourceAddr.toSlot) :=
  sourceEntryLayout_layoutOf_of_closure q q' mk (h.expanded_entry_no_instances hm) hc

/-- The expanded reference's actual layout is the encoding of the layout
constructed from the original entry closure. -/
theorem Expands.source_entry_layoutOf {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk) :
    layoutOf q' = .ok ((sourceEntryLayout q mk).map SourceAddr.toSlot) := by
  apply h.source_entry_layoutOf_of_closure hm
  rcases h with ⟨_, he, _⟩ | ⟨_, _, _, _, _, hexpand, _, _, _, _⟩
  · rw [he] at hm
    simp at hm
  · exact expandProject_closure_states hexpand

/-- The encoded source entry layout is duplicate-free as a consequence of
the admitted expanded-state uniqueness check and the reference's closure
construction. No extra layout-uniqueness premise is required. -/
theorem Expands.source_entry_layout_nodup {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk) :
    ((sourceEntryLayout q mk).map SourceAddr.toSlot).Nodup := by
  have hglobal : ((q'.files.flatMap (·.states)).map (·.name)).Nodup := by
    rcases h with ⟨_, he, _⟩ | ⟨_, _, _, _, _, _, _, hstates, _, _⟩
    · rw [he] at hm
      simp at hm
    · exact hstates
  have hall : (q'.files.flatMap (fun f => f.states.map (·.name))).Nodup := by
    simpa only [List.map_flatMap] using hglobal
  have hclosure :
      ((closure q' q'.entry).flatMap (fun f => f.states.map (·.name))).Nodup :=
    nodup_flatMap_selection (fun f : File => f.states.map (·.name)) q'.files hall
      (closure q' q'.entry) (closure_files_nodup q' q'.entry)
      (fun _ hf => closure_file_member hf)
  have hnames : (((closure q' q'.entry).flatMap (·.states)).map (·.name)).Nodup := by
    simpa only [List.map_flatMap] using hclosure
  have hslots := entrySlots_nodup _ hnames
  have hlayout := h.source_entry_layoutOf hm
  have hreference := layoutOf_no_entry_instances q' (h.expanded_entry_no_instances hm)
  have heq :
      (sourceEntryLayout q mk).map SourceAddr.toSlot =
        ((closure q' q'.entry).flatMap (·.states)).map (fun d => (([] : IPath), d.name)) :=
    Except.ok.inj (hlayout.symm.trans hreference)
  rw [heq]
  simpa only [List.map_map, Function.comp_def] using hslots

/-- A member of a key table with unique names is the first lookup for its
name. This is a property of the admitted table, not an assumption about an
evaluation result. -/
theorem mapKeys_lookup_of_mem :
    ∀ (mk : MapKeys) (x : String) (ks : List Int),
      (mk.map (·.1)).Nodup → (x, ks) ∈ mk → mk.lookup x = some ks
  | [], _, _, _, hm => by simp at hm
  | (y, vs) :: rest, x, ks, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      simp [List.lookup]
    · have hne : y ≠ x := by
        intro he
        apply hn.1
        rw [he]
        exact List.mem_map_of_mem hm
      have hb : (x == y) = false := by simp [Ne.symm hne]
      simp [List.lookup_cons, hb, mapKeys_lookup_of_mem rest x ks hn.2 hm]

/-- Every admitted key in a map of the entry closure has a corresponding
location in the canonical source entry layout. -/
theorem Expands.source_entry_map_mem {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1))
    {v : Int} (hv : v ∈ ks) :
    (([] : IPath), x, some v) ∈ sourceEntryLayout q mk := by
  have hn : (mk.map (·.1)).Nodup := by
    rcases h with ⟨_, he, _⟩ | h
    · rw [he] at hm
      simp at hm
    · exact h.2.2.2.1
  have hk := mapKeys_lookup_of_mem mk x ks hn hm
  obtain ⟨_, _, _, _, home, _, _, _, _, _⟩ := h.map_lookup hm here
  obtain ⟨f, hf, hfhome⟩ := List.any_eq_true.mp home
  have hstates := (Bool.and_eq_true_iff.mp hfhome).2
  obtain ⟨d, hd, hdname⟩ := List.any_eq_true.mp hstates
  have hdname' : d.name = x := by simpa using hdname
  unfold sourceEntryLayout
  apply List.mem_flatMap.mpr
  refine ⟨f, hf, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨d, hd, ?_⟩
  simp [sourceStateAddrs, hdname', hk, hv]

/-- The decoded value of a source map entry is the decoded value of its
admitted slot. The source lookup uses the map name and key separately. -/
theorem Expands.source_map_value {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1))
    (layout : SourceLayout) (values : St) (v : Int) (hv : v ∈ ks)
    (hn : (layout.map SourceAddr.toSlot).Nodup)
    (ha : (([] : IPath), x, some v) ∈ layout) (n : Nat) :
    ∃ original,
      findDecl (closure q q.entry) x = .state original ∧
      (sourceReadRaw layout values ([], x, some v) >>= decodeVal original.kind) =
        readName { proj := q', lay := layout.map SourceAddr.toSlot } (n + 2)
          (entryCtx q') [] (slotName x v) false values values := by
  obtain ⟨original, _, hs, _, _, _, _, _, _, hslots⟩ := h.map_lookup hm here
  obtain ⟨slot, ht, _, hk⟩ := hslots v hv
  refine ⟨original, hs, ?_⟩
  have hi := findIdx_map SourceAddr.toSlot layout (([] : IPath), x, some v) hn ha
  simp only [SourceAddr.toSlot, sourceSlotName] at hi
  simp only [readName, entryCtx, Ctx.find, Ctx.files, ht, curState, Ctx.maps,
    Ctx.owner, Ctx.path, sourceReadRaw, hk]
  rw [hi]
  rfl

/-- One original initialization term, addressed by scalar name or map key. -/
abbrev SourceInitTerm := String × Option Int × Term

/-- Expand a source fill into source addresses, retaining its original term. -/
def sourceInitTerms (mk : MapKeys) (writes : List (String × Term)) : List SourceInitTerm :=
  writes.flatMap (fun wr =>
    match fillOf mk wr with
    | some (x, keys, value) => keys.map (fun key => (x, some key, value))
    | none => [(wr.1, none, wr.2)])

/-- The expanded target of an original initialization term. -/
def SourceInitTerm.toSlot (wr : SourceInitTerm) : String × Term :=
  (sourceSlotName wr.1 wr.2.1, wr.2.2)

/-- Source fills enumerate precisely the initialization terms used by
expansion, in the same order and with the same right-hand sides. -/
theorem sourceInitTerms_toSlots (mk : MapKeys) :
    ∀ writes : List (String × Term),
      (sourceInitTerms mk writes).map SourceInitTerm.toSlot = expandWrites mk writes
  | [] => rfl
  | wr :: rest => by
    have ih := sourceInitTerms_toSlots mk rest
    simp only [sourceInitTerms, expandWrites, List.flatMap_cons, List.map_append] at ih ⊢
    cases fillOf mk wr with
    | none => simp [SourceInitTerm.toSlot, sourceSlotName, ih]
    | some item =>
      obtain ⟨x, keys, value⟩ := item
      simp [SourceInitTerm.toSlot, sourceSlotName, List.map_map, Function.comp_def, ih]

/-- For writes to source-layout locations, a collision-free encoded layout
gives precisely the same application result and first fault. -/
theorem sourceApplyLoop_toSlots (layout : SourceLayout) :
    ∀ (writes : List SourceWrite) (values : Array Int) (done : List Nat),
      (layout.map SourceAddr.toSlot).Nodup →
      (∀ wr ∈ writes, wr.addr ∈ layout) →
      sourceApplyLoop layout writes values done =
        applyLoop (layout.map SourceAddr.toSlot) (writes.map SourceWrite.toSlot) values done
  | [], _, _, _, _ => rfl
  | wr :: rest, values, done, hn, hm => by
    have hi := findIdx_map SourceAddr.toSlot layout wr.addr hn (hm wr (by simp))
    have ih := fun values' done' =>
      sourceApplyLoop_toSlots layout rest values' done' hn
        (fun x hx => hm x (by simp [hx]))
    simp only [sourceApplyLoop, List.map_cons, applyLoop, SourceWrite.toSlot,
      SourceWrite.addr, SourceAddr.toSlot, sourceSlotName] at hi ⊢
    rw [hi]
    cases layout.findIdx? (· == (wr.path, wr.name, wr.key)) with
    | none => simp only
    | some i =>
      simp only
      split
      · rfl
      · split
        · rfl
        · exact ih _ _

/-- Applying source writes to related states gives the identical expanded
result, including the first duplicate or missing-state fault. -/
theorem sourceApplyWrites_values (s : SourceState) (lay : Layout) (slots : St)
    (writes : List SourceWrite) (hrel : s.Rel lay slots)
    (hn : lay.Nodup) (hm : ∀ wr ∈ writes, wr.addr ∈ s.layout) :
    (do let result ← sourceApplyWrites s writes; pure result.values) =
      applyWrites lay slots (writes.map SourceWrite.toSlot) := by
  rcases hrel with ⟨hl, hv⟩
  subst lay
  subst slots
  unfold applyWrites
  rw [← sourceApplyLoop_toSlots s.layout writes s.values [] hn hm]
  unfold sourceApplyWrites
  cases sourceApplyLoop s.layout writes s.values [] <;> rfl

/-- Evaluate one source write, keeping the source target intact. -/
def sourceEvalWrite (D : Decls) (kind : String → Res SKind) (path : IPath)
    (sc : Scope) (s : St) (name : String) (key : Option Int) (value : Term) : Res SourceWrite := do
  let k ← kind name
  let v ← eval .scopeFirst D termFuel sc s s value >>= encodeVal k
  pure { path, name, key, value := v }

/-- A source write and its slot write agree when their kind and RHS reads agree. -/
theorem sourceEvalWrite_toSlot (D : Decls) (kind : String → Res SKind)
    (w : World) (n : Nat) (c : Ctx) (sc : Scope) (ss se : St)
    (name : String) (key : Option Int) (value : Term)
    (hk : kind name = (match c.find (sourceSlotName name key) with
      | .state d => pure d.kind
      | _ => throw s!"refused: a write to {sourceSlotName name key}, which is no state of the module"))
    (he : eval .scopeFirst D termFuel sc ss ss value =
      eval .scopeFirst (decls w n c) termFuel sc se se value) :
    (do
      let wr ← sourceEvalWrite D kind c.path sc ss name key value
      pure wr.toSlot) =
    (do
      let k ← match c.find (sourceSlotName name key) with
        | .state d => pure d.kind
        | _ => throw s!"refused: a write to {sourceSlotName name key}, which is no state of the module"
      let v ← eval .scopeFirst (decls w n c) termFuel sc se se value >>= encodeVal k
      pure (c.path, sourceSlotName name key, v)) := by
  cases hc : c.find (sourceSlotName name key) <;> simp only [hc] at hk ⊢
  all_goals
    rw [← hk, ← he]
    unfold sourceEvalWrite
    cases hkind : kind name with
    | error e => rfl
    | ok k =>
      cases heval : eval .scopeFirst D termFuel sc ss ss value with
      | error e => rfl
      | ok v =>
        simp only [pure, Except.pure, bind, Except.bind]
        cases encodeVal k v <;> cases key <;> rfl

/-- A keyed source write uses the checked original kind; only its RHS value
still needs the source/expanded state relation. -/
theorem sourceMapWrite_toSlot {q q' : Project} {mk : MapKeys} {x : String} {ks : List Int}
    (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1))
    (v : Int) (hv : v ∈ ks) (D : Decls) (w : World) (n : Nat)
    (sc : Scope) (ss se : St) (value : Term)
    (he : eval .scopeFirst D termFuel sc ss ss value =
      eval .scopeFirst (decls w n (entryCtx q')) termFuel sc se se value) :
    (do
      let wr ← sourceEvalWrite D (sourceStateKind (closure q q.entry))
        (entryCtx q').path sc ss x (some v) value
      pure wr.toSlot) =
    (do
      let k ← match (entryCtx q').find (slotName x v) with
        | .state d => pure d.kind
        | _ => throw s!"refused: a write to {slotName x v}, which is no state of the module"
      let value ← eval .scopeFirst (decls w n (entryCtx q')) termFuel sc se se value >>= encodeVal k
      pure ((entryCtx q').path, slotName x v, value)) := by
  apply sourceEvalWrite_toSlot
  · simpa [sourceStateKind, sourceSlotName, entryCtx, Ctx.find] using h.map_slot_kind hm here v hv
  · exact he

/-- One source map read, independently of the generated function. -/
def sourceMapRead (read : String → Int → Res Val) (x : String) (ks : List Int) (v : Int) :
    Res Val :=
  if v ∈ ks then read x v else .error (unreachableFault lookupAbsent)

/-- A source map read agrees with the expanded call when the source value at
that key agrees with the expanded slot. This includes the absent-key fault. -/
theorem sourceMapRead_eq_eval {q q' : Project} {mk : MapKeys} {x : String} {ks : List Int}
    (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1))
    (read : String → Int → Res Val) (w : World) (n m : Nat)
    (o : Order) (sc : Scope) (s t : St) (a : Atom) (v : Int)
    (hk : ks.length + 3 ≤ termFuel)
    (ha : atomInt o (decls w (n + 3) (entryCtx q')) sc s t a = .ok v)
    (hvalue : v ∈ ks → read x v = readName w n (entryCtx q') [] (slotName x v) false s t) :
    sourceMapRead read x ks v =
      eval o (decls w (n + 3) (entryCtx q')) (m + 1) sc s t
        (.call [] (readFnName x) [a]) := by
  rw [h.map_read_eval hm here w n m o sc s t a v hk ha]
  unfold sourceMapRead
  split
  · rename_i hv
    exact hvalue hv
  · rfl

/-- A direct source map read agrees with the generated call for a related
layout, including the absent-key fault. The slot-value equality is derived
from the admitted expansion rather than supplied as an RHS hypothesis. -/
theorem Expands.source_map_read_eval {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1))
    (layout : SourceLayout) (values : St) (n m : Nat) (o : Order) (sc : Scope) (a : Atom) (v : Int)
    (hn : (layout.map SourceAddr.toSlot).Nodup)
    (ha : v ∈ ks → (([] : IPath), x, some v) ∈ layout)
    (hk : ks.length + 3 ≤ termFuel)
    (hkey : atomInt o
      (decls { proj := q', lay := layout.map SourceAddr.toSlot } (n + 5) (entryCtx q'))
      sc values values a = .ok v) :
    ∃ original,
      findDecl (closure q q.entry) x = .state original ∧
      sourceMapRead
          (fun y key => sourceReadRaw layout values ([], y, some key) >>= decodeVal original.kind)
          x ks v =
        eval o
          (decls { proj := q', lay := layout.map SourceAddr.toSlot } (n + 5) (entryCtx q'))
          (m + 1) sc values values (.call [] (readFnName x) [a]) := by
  obtain ⟨original, _, hs, _, _, _, _, _, _, _⟩ := h.map_lookup hm here
  refine ⟨original, hs, ?_⟩
  apply sourceMapRead_eq_eval h hm here _ _ (n + 2) m o sc values values a v hk hkey
  intro hv
  obtain ⟨original', hs', hvalue⟩ :=
    h.source_map_value hm here layout values v hv hn (ha hv) n
  rw [hs] at hs'
  cases hs'
  exact hvalue

/-- Evaluate the source key first, then read the original keyed location.
In particular, a key fault is returned before checking map membership. -/
def sourceMapCall (D : Decls) (o : Order) (sc : Scope) (s t : St)
    (layout : SourceLayout) (x : String) (ks : List Int) (kind : SKind)
    (a : Atom) : Res Val := do
  let v ← atomInt o D sc s t a
  sourceMapRead
    (fun y key => sourceReadRaw layout s ([], y, some key) >>= decodeVal kind)
    x ks v

/-- Literal and locally bound keys are independent of declaration semantics,
including the type error of a non-integer bound value. -/
theorem atomInt_scope_key (D E : Decls) (sc : Scope) (s t : St) (a : Atom)
    (localKey : match a with
      | .int _ => True
      | .name x => (sc.lookup x).isSome = true) :
    atomInt .scopeFirst D sc s t a = atomInt .scopeFirst E sc s t a := by
  cases a with
  | int v => rfl
  | name x =>
    cases h : sc.lookup x with
    | none => simp [h] at localKey
    | some v => simp [atomInt, bound, h]

/-- The direct source map call covers key-evaluation faults as well as present
and absent keys. Key correspondence remains a separate obligation; this lemma
does not assume that the key succeeds. -/
theorem Expands.source_map_call {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1))
    (layout : SourceLayout) (values : St) (n m : Nat) (o : Order)
    (sc : Scope) (a : Atom) (D : Decls)
    (hn : (layout.map SourceAddr.toSlot).Nodup)
    (ha : ∀ v ∈ ks, (([] : IPath), x, some v) ∈ layout)
    (hk : ks.length + 3 ≤ termFuel)
    (hkey : atomInt o D sc values values a =
      atomInt o (decls { proj := q', lay := layout.map SourceAddr.toSlot }
        (n + 5) (entryCtx q')) sc values values a) :
    ∃ original,
      findDecl (closure q q.entry) x = .state original ∧
      sourceMapCall D o sc values values layout x ks original.kind a =
        eval o (decls { proj := q', lay := layout.map SourceAddr.toSlot }
          (n + 5) (entryCtx q')) (m + 1) sc values values
          (.call [] (readFnName x) [a]) := by
  obtain ⟨original, _, hs, _, _, _, _, _, _, _⟩ := h.map_lookup hm here
  refine ⟨original, hs, ?_⟩
  cases hv : atomInt o D sc values values a with
  | error e =>
    have ht := hkey.symm.trans hv
    simp [sourceMapCall, hv, eval, resolvePath, atomsInt, ht, bind, Except.bind,
      pure, Except.pure]
  | ok v =>
    have ht := hkey.symm.trans hv
    obtain ⟨original', hs', he⟩ :=
      h.source_map_read_eval hm here layout values n m o sc a v hn (ha v) hk ht
    rw [hs] at hs'
    cases hs'
    simpa [sourceMapCall, hv, bind, Except.bind] using he

/-- An admitted map call with a literal or locally bound key needs no
declaration-equality premise. This includes absent keys and key type faults. -/
theorem Expands.source_map_call_local_key {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1))
    (layout : SourceLayout) (values : St) (n m : Nat)
    (sc : Scope) (a : Atom) (D : Decls)
    (hn : (layout.map SourceAddr.toSlot).Nodup)
    (ha : ∀ v ∈ ks, (([] : IPath), x, some v) ∈ layout)
    (hk : ks.length + 3 ≤ termFuel)
    (localKey : match a with
      | .int _ => True
      | .name y => (sc.lookup y).isSome = true) :
    ∃ original,
      findDecl (closure q q.entry) x = .state original ∧
      sourceMapCall D .scopeFirst sc values values layout x ks original.kind a =
        eval .scopeFirst (decls { proj := q', lay := layout.map SourceAddr.toSlot }
          (n + 5) (entryCtx q')) (m + 1) sc values values
          (.call [] (readFnName x) [a]) :=
  h.source_map_call hm here layout values n m .scopeFirst sc a D hn ha hk
    (atomInt_scope_key D _ sc values values a localKey)

/-- Parse one original write without constructing an expanded statement. -/
def sourceWriteTarget (mk : MapKeys) (v : Int) (wr : String × Term) :
    String × Option Int × Term :=
  match keyedOf mk wr with
  | some (x, _, e) => (x, some v, e)
  | none => (wr.1, none, wr.2)

/-- Encoding a source target gives the target used by the scalar rewrite. -/
theorem sourceWriteTarget_toSlot (mk : MapKeys) (v : Int) (wr : String × Term) :
    retarget mk v [wr] =
      [(let (name, key, value) := sourceWriteTarget mk v wr
        ((match key with | none => name | some k => slotName name k), value))] := by
  unfold sourceWriteTarget retarget
  cases h : keyedOf mk wr with
  | none => simp [h]
  | some entry =>
    obtain ⟨x, a, e⟩ := entry
    simp [h]

/-- Retargeting changes slot names but never changes the RHS selected from
each original write. Consequently binder freshness is independent of key. -/
theorem retarget_mentions_key_invariant (mk : MapKeys) (u v : Int) :
    ∀ writes : List (String × Term),
      (retarget mk u writes).any (fun wr => wr.2.mentions keyBinder) =
        (retarget mk v writes).any (fun wr => wr.2.mentions keyBinder)
  | [] => rfl
  | wr :: rest => by
    have ih := retarget_mentions_key_invariant mk u v rest
    unfold retarget at ih
    simp only [retarget, List.map_cons, List.any_cons, ih]
    cases keyedOf mk wr with
    | none => rfl
    | some entry =>
      obtain ⟨name, key, rhs⟩ := entry
      rfl

/-- Successful keyed rewriting already checked freshness for the retargeted
RHSs. The check at key zero suffices for every branch because retargeting
changes only the target names. -/
theorem rewriteStmt_keyed_fresh (mk : MapKeys) (writes : List (String × Term))
    (x : String) (a : Atom) (e : Term) (kw : List (String × Atom × Term))
    (rewritten : Stmt)
    (hkeyed : writes.filterMap (keyedOf mk) = (x, a, e) :: kw)
    (hrewrite : rewriteStmt mk (.next writes) = .ok rewritten) :
    ∀ u, ∀ wr ∈ retarget mk u writes, wr.2.mentions keyBinder = false := by
  have hzero : (retarget mk 0 writes).any (fun wr => wr.2.mentions keyBinder) = false := by
    cases hf : (retarget mk 0 writes).any (fun wr => wr.2.mentions keyBinder) with
    | false => rfl
    | true =>
      simp only [rewriteStmt, hkeyed, hf] at hrewrite
      split at hrewrite <;> cases hrewrite
  intro u wr hw
  have hu : (retarget mk u writes).any (fun wr => wr.2.mentions keyBinder) = false := by
    rw [retarget_mentions_key_invariant mk u 0 writes]
    exact hzero
  exact Bool.eq_false_iff.mpr ((List.any_eq_false.mp hu) wr hw)

/-- Whenever a generated key branch exists, its no-bare-map-name check
applies to each corresponding original write RHS. This lemma does not cover
an empty common domain, where the expansion contains no such branch. -/
theorem retarget_source_rhs_no_name (mk : MapKeys) (v : Int)
    (writes : List (String × Term)) (wr : String × Term) (x : String)
    (hw : wr ∈ writes)
    (h : (Stmt.next (retarget mk v writes)).usesName x = false) :
    (sourceWriteTarget mk v wr).2.2.usesName x = false := by
  simp only [Stmt.usesName] at h
  have hmem :
      (match keyedOf mk wr with
        | some (name, _, e) => (slotName name v, e)
        | none => wr) ∈ retarget mk v writes := by
    exact List.mem_map.mpr ⟨wr, hw, rfl⟩
  have hv := Bool.eq_false_iff.mpr ((List.any_eq_false.mp h) _ hmem)
  simp only [Bool.or_eq_false_iff] at hv
  unfold sourceWriteTarget
  cases hk : keyedOf mk wr with
  | none => simpa [hk] using hv.2
  | some entry =>
    obtain ⟨name, key, e⟩ := entry
    simpa [hk] using hv.2

/-- Encoding successful results preserves the first error and evaluation order of `mapM`. -/
theorem mapM_encode_exact {α β γ : Type} (f : α → Res β) (encode : β → γ) :
    ∀ xs : List α,
      (do let ys ← xs.mapM f; pure (ys.map encode)) =
        xs.mapM (fun x => do let y ← f x; pure (encode y))
  | [] => rfl
  | x :: xs => by
    simp only [List.mapM_cons]
    cases f x with
    | error e => rfl
    | ok y =>
      simp only [pure, Except.pure, bind, Except.bind]
      have ih := mapM_encode_exact f encode xs
      simp only [pure, Except.pure, bind, Except.bind] at ih
      cases hs : xs.mapM f with
      | error e =>
        simp only [hs] at ih
        rw [← ih]
      | ok ys =>
        simp only [hs] at ih
        rw [← ih]
        rfl

/-- Pointwise exact write correspondence lifts to an ordered list, including errors. -/
theorem mapM_encode_congr {α β γ : Type} (f : α → Res β) (g : α → Res γ)
    (encode : β → γ) (xs : List α)
    (h : ∀ x ∈ xs, (do let y ← f x; pure (encode y)) = g x) :
    (do let ys ← xs.mapM f; pure (ys.map encode)) = xs.mapM g := by
  rw [mapM_encode_exact]
  exact mapM_congr' xs h

/-- Continue after one source part and its encoded counterpart. Both the
first-step fault and faults in the continuation are preserved. -/
theorem sourceContinuation_toSlots
    (first : Res SourcePart) (sourceRest : SourcePart → Res (List SourcePart))
    (slotRest : Part → Res (List Part))
    (hrest : ∀ p, (do let ps ← sourceRest p; pure (ps.map SourcePart.toSlots)) =
      slotRest p.toSlots) :
    (do
      let p ← first
      let ps ← sourceRest p
      pure (ps.map SourcePart.toSlots)) =
    (do
      let p ← first
      slotRest p.toSlots) := by
  cases first with
  | error e => rfl
  | ok p => exact hrest p

/-- Read a source key as a value, before checking its type. -/
def sourceKeyValue (D : Decls) (sc : Scope) (s : St) : Atom → Res Val
  | .int v => pure (.int v)
  | .name x => evalRef .scopeFirst D sc s s [] x false

/-- The expanded key term reads exactly the value read by the source key,
before either side demands an integer. -/
theorem eval_atomTerm_value (D : Decls) (m : Nat) (sc : Scope) (s : St) (a : Atom) :
    eval .scopeFirst D (m + 1) sc s s (atomTerm a) = sourceKeyValue D sc s a := by
  cases a <;> rfl

/-- The first generated comparison preserves key-read and operand-type
faults, including a Boolean or set-valued key. -/
theorem eval_keyComparison (D : Decls) (m : Nat) (sc : Scope) (s : St)
    (a : Atom) (v : Int) :
    eval .scopeFirst D (m + 3) sc s s
        (.bin .eq (atomTerm a) (.int v)) =
      (do
        let value ← sourceKeyValue D sc s a
        op2 .eq value (.int v)) := by
  rw [eval_eq1, eval_atomTerm_value, eval_int1]
  rfl

/-- On a nonempty domain, the first key-guard fault is the complete
rewritten statement's fault; no later branch, RHS or continuation runs. -/
theorem exec_rewriteNext_first_key_fault
    (w : World) (n : Nat) (c : Ctx) (sc : Scope) (s : St) (p : Part)
    (mk : MapKeys) (a : Atom) (first : Int) (restKeys : List Int)
    (writes : List (String × Term)) (err : String) (hp : p.alive = true)
    (herr : (do let value ← sourceKeyValue (decls w (n + 1) c) sc s a
                op2 .eq value (.int first)) = .error err) :
    exec w (n + 3) c sc [rewriteNext mk a (first :: restKeys) writes] s p =
      .error err := by
  have hfirst : exec w (n + 2) c sc [keyBranch mk a writes first] s p = .error err := by
    obtain ⟨k, hk⟩ : ∃ k, termFuel = k + 4 :=
      ⟨termFuel - 4, by unfold termFuel; omega⟩
    rw [keyBranch, exec_chooseIn_one w n c sc _ _ _ s p hp, hk, eval_ite1,
      eval_keyComparison, herr]
    rfl
  rw [rewriteNext, exec_choose_one w (n + 1) c sc _ s p hp]
  simp only [List.map_cons, List.cons_append, List.mapM_cons, hfirst, bind, Except.bind]

/-- For a nonempty domain, a key must support comparison with an integer. -/
def sourceNonemptyKey (D : Decls) (sc : Scope) (s : St) (a : Atom) : Res Int := do
  let value ← sourceKeyValue D sc s a
  let _ ← op2 .eq value (.int 0)
  asInt value

/-- Any fault of an integer key comparison is also the source key check's
fault, independently of which integer was compared. -/
theorem sourceNonemptyKey_comparison_fault (D : Decls) (sc : Scope) (s : St)
    (a : Atom) (first : Int) (err : String)
    (h : (do let value ← sourceKeyValue D sc s a
             op2 .eq value (.int first)) = .error err) :
    sourceNonemptyKey D sc s a = .error err := by
  cases hv : sourceKeyValue D sc s a with
  | error e =>
    simp [sourceNonemptyKey, hv, bind, Except.bind] at h ⊢
    exact h
  | ok value =>
    cases value <;> simp_all [sourceNonemptyKey, op2,
      pure, Except.pure, bind, Except.bind]

/-- Conversely, a source key-check fault is the first generated comparison's
same fault, including the wrong-operand fault for non-integer values. -/
theorem sourceComparison_fault_of_nonemptyKey (D : Decls) (sc : Scope) (s : St)
    (a : Atom) (first : Int) (err : String)
    (h : sourceNonemptyKey D sc s a = .error err) :
    (do let value ← sourceKeyValue D sc s a
        op2 .eq value (.int first)) = .error err := by
  cases hv : sourceKeyValue D sc s a with
  | error e =>
    simp [sourceNonemptyKey, hv, bind, Except.bind] at h ⊢
    exact h
  | ok value =>
    cases value <;> simp_all [sourceNonemptyKey, op2, asInt,
      pure, Except.pure, bind, Except.bind] <;> rfl

/-- A key that `atomInt` reads successfully has the same nonempty-domain value. -/
theorem sourceNonemptyKey_of_atomInt (D : Decls) (sc : Scope) (s : St)
    (a : Atom) (v : Int) (ha : atomInt .scopeFirst D sc s s a = .ok v) :
    sourceNonemptyKey D sc s a = .ok v := by
  cases a with
  | int i =>
    simpa [atomInt, sourceNonemptyKey, sourceKeyValue, op2, asInt,
      pure, Except.pure, bind, Except.bind] using ha
  | name x =>
    cases hb : bound .scopeFirst D sc x with
    | none =>
      cases hr : D.read [] x false s s with
      | error e => simp [atomInt, hb, hr, bind, Except.bind] at ha
      | ok value =>
        cases value <;> simp_all [atomInt, sourceNonemptyKey, sourceKeyValue, evalRef,
          asInt, op2, pure, Except.pure, bind, Except.bind]
    | some value =>
      cases value <;> simp_all [atomInt, sourceNonemptyKey, sourceKeyValue, evalRef,
        asInt, op2, pure, Except.pure, bind, Except.bind]

/-- A successful source key comparison also gives the integer key expected by
the generated-branch theorem. Non-integer values cannot satisfy the premise. -/
theorem atomInt_of_sourceNonemptyKey (D : Decls) (sc : Scope) (s : St)
    (a : Atom) (v : Int) (ha : sourceNonemptyKey D sc s a = .ok v) :
    atomInt .scopeFirst D sc s s a = .ok v := by
  cases a with
  | int i =>
    simpa [atomInt, sourceNonemptyKey, sourceKeyValue, op2, asInt,
      pure, Except.pure, bind, Except.bind] using ha
  | name x =>
    cases hb : bound .scopeFirst D sc x with
    | none =>
      cases hr : D.read [] x false s s with
      | error e => simp [sourceNonemptyKey, sourceKeyValue, evalRef, hb, hr,
          bind, Except.bind] at ha
      | ok value =>
        cases value <;> simp_all [atomInt, sourceNonemptyKey, sourceKeyValue, evalRef,
          asInt, op2, pure, Except.pure, bind, Except.bind]
    | some value =>
      cases value <;> simp_all [atomInt, sourceNonemptyKey, sourceKeyValue, evalRef,
        asInt, op2, pure, Except.pure, bind, Except.bind]

/-- Direct interpretation of one keyed source `next`.

`D` and `kind` are the source expression and declaration interfaces. `ks` is the
intersection of the written maps' already-evaluated domains. No expanded body or
retargeted write is executed here. The caller supplies the accepted common key atom;
checking that all keyed writes use it belongs to the whole-body correspondence.
An empty intersection faults without reading the key; otherwise the source checks
the key's value as an integer comparison before checking membership. -/
def sourceKeyedNext (D : Decls) (kind : String → Res SKind) (path : IPath)
    (sc : Scope) (s : St) (p : SourcePart) (mk : MapKeys) (a : Atom)
    (ks : List Int) (ws : List (String × Term)) : Res SourcePart := do
  if !p.alive then pure p
  else
    if ks.isEmpty then throw (unreachableFault outsideDomain)
    let v ← sourceNonemptyKey D sc s a
    if !ks.contains v then throw (unreachableFault outsideDomain)
    let values ← ws.mapM (fun wr => do
      let (name, key, value) := sourceWriteTarget mk v wr
      sourceEvalWrite D kind path sc s name key value)
    pure { p with writes := p.writes ++ values }

/-- A key in the common domain belongs to every written map's domain. -/
theorem commonKeys_member (mk : MapKeys) (xs : List String) (x : String) (v : Int)
    (hx : x ∈ xs) (hv : v ∈ commonKeys mk xs) :
    v ∈ (mk.lookup x).getD [] := by
  cases xs with
  | nil => simp at hx
  | cons first rest =>
    simp only [commonKeys, List.mem_filter, List.all_eq_true] at hv
    rcases List.mem_cons.mp hx with heq | hx
    · subst x
      exact hv.1
    · have h := hv.2 x hx
      simpa using h

/-- A key in the checked intersection belongs to each written map's
admitted key domain; no independent membership assumption is needed. -/
theorem Expands.commonKeys_map_member {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    {names : List String} {v : Int} (hx : x ∈ names) (hv : v ∈ commonKeys mk names) :
    v ∈ ks := by
  have hlookup := mapKeys_lookup_of_mem mk x ks h.map_names_nodup hm
  have hmem := commonKeys_member mk names x v hx hv
  simpa [hlookup] using hmem

/-- Execute original statements with source writes. `D` supplies source name
and call evaluation at each fuel and context; connecting it to source states
and proving its correspondence to the expanded declarations is a separate
obligation. This interpreter never executes a rewritten body. -/
def sourceExec (w : World) (D : Nat → Ctx → Decls) (mk : MapKeys) :
    Nat → Ctx → Scope → List Stmt → St → SourcePart → Res (List SourcePart)
  | 0, _, _, _, _, _ => throw "depth: the statements are too deep"
  | _ + 1, _, _, [], _, p => pure [p]
  | n + 1, c, sc, stmt :: rest, s, p =>
    if !p.alive then pure [p]
    else
      let decl := D n c
      match stmt with
      | .require e => do
        let b ← eval .scopeFirst decl termFuel sc s s e >>= asBool
        if b then sourceExec w D mk n c sc rest s p else pure [{ p with alive := false }]
      | .assert nm e => do
        let b ← eval .scopeFirst decl termFuel sc s s e >>= asBool
        sourceExec w D mk n c sc rest s { p with events := (fullName c.path nm, b) :: p.events }
      | .letS x e => do
        let v ← eval .scopeFirst decl termFuel sc s s e
        sourceExec w D mk n c ((x, v) :: sc) rest s p
      | .next ws =>
        match ws.filterMap (keyedOf mk) with
        | [] => do
          let values ← ws.mapM (fun wr =>
            sourceEvalWrite decl (sourceStateKind c.files) c.path sc s wr.1 none wr.2)
          sourceExec w D mk n c sc rest s { p with writes := p.writes ++ values }
        | (x, a, e) :: kw => do
          if !((x, a, e) :: kw).all (fun k => k.2.1 == a) then
            throw "refused: a next block whose keyed writes have two keys"
          let p' ← sourceKeyedNext decl (sourceStateKind c.files) c.path sc s p mk a
            (commonKeys mk (((x, a, e) :: kw).map (·.1))) ws
          sourceExec w D mk n c sc rest s p'
      | .call path a args => do
        let ip ← resolvePath .scopeFirst decl sc s s path
        let argv ← atomsInt .scopeFirst decl sc s s args
        let c' ← descend w n c ip
        match c'.find a with
        | .action act =>
          if act.params.length != argv.length then
            throw s!"refused: a call of {a} with a wrong number of arguments"
          let sc' : Scope := act.params.zip (argv.map Val.int)
          let ps ← sourceExec w D mk n c' sc' act.body s
            { p with labels := p.labels ++ [(c'.path, a, argv)] }
          let rs ← ps.mapM (fun q => sourceExec w D mk n c sc rest s q)
          pure rs.flatten
        | _ => throw s!"refused: {a} is called and is no action"
      | .choose alts => do
        let pss ← alts.mapM (fun alt => sourceExec w D mk n c sc [alt] s p)
        let rs ← pss.flatten.mapM (fun q => sourceExec w D mk n c sc rest s q)
        pure rs.flatten
      | .chooseIn x dom body => do
        let vs ← eval .scopeFirst decl termFuel sc s s dom >>= asSet
        let pss ← vs.mapM (fun v => sourceExec w D mk n c ((x, .int v) :: sc) body s p)
        let rs ← pss.flatten.mapM (fun q => sourceExec w D mk n c sc rest s q)
        pure rs.flatten
      | .refuse r => throw s!"refused: {r}"

/-- A dead source path evaluates neither its key nor its writes. -/
theorem sourceKeyedNext_dead (D : Decls) (kind : String → Res SKind) (path : IPath)
    (sc : Scope) (s : St) (p : SourcePart) (mk : MapKeys) (a : Atom)
    (ks : List Int) (ws : List (String × Term)) (hp : p.alive = false) :
    sourceKeyedNext D kind path sc s p mk a ks ws = .ok p := by
  simp [sourceKeyedNext, hp, pure, Except.pure]

/-- An empty common domain faults without evaluating the key. -/
theorem sourceKeyedNext_empty (D : Decls) (kind : String → Res SKind) (path : IPath)
    (sc : Scope) (s : St) (p : SourcePart) (mk : MapKeys) (a : Atom)
    (ws : List (String × Term)) (hp : p.alive = true) :
    sourceKeyedNext D kind path sc s p mk a [] ws = .error (unreachableFault outsideDomain) := by
  simp [sourceKeyedNext, hp, bind, Except.bind]

/-- With an empty key set the generated outside branch evaluates neither the
key atom nor any write. Its guard is the literal `false`. -/
theorem exec_outsideBranch_empty (w : World) (n : Nat) (c : Ctx) (sc : Scope)
    (s : St) (p : Part) (a : Atom) (hp : p.alive = true) :
    exec w (n + 2) c sc [outsideBranch a []] s p =
      .error (unreachableFault outsideDomain) := by
  obtain ⟨k, hk⟩ : ∃ k, termFuel = k + 4 :=
    ⟨termFuel - 4, by unfold termFuel; omega⟩
  rw [outsideBranch, exec_chooseIn_one w n c sc _ _ _ s p hp, hk, eval_ite1]
  simp only [keyIn, eval_bool1, ok_bind, asBool, pure_ok, Bool.false_eq_true,
    ↓reduceIte, eval_oneSet, asSet, List.mapM_cons, List.mapM_nil]
  rw [exec_letS_unreachable w n c _ s p keyBinder outsideDomain hp]
  rfl

/-- The complete original body stops at an empty common domain. The common
key and every write RHS remain unevaluated, as does the continuation. -/
theorem sourceExec_keyed_empty_rest (w : World) (D : Nat → Ctx → Decls)
    (mk : MapKeys) (n : Nat) (c : Ctx) (sc : Scope) (s : St) (p : SourcePart)
    (writes : List (String × Term)) (rest : List Stmt)
    (x : String) (a : Atom) (e : Term) (kw : List (String × Atom × Term))
    (hp : p.alive = true)
    (hkeyed : writes.filterMap (keyedOf mk) = (x, a, e) :: kw)
    (hsame : ((x, a, e) :: kw).all (fun k => k.2.1 == a) = true)
    (hempty : commonKeys mk (((x, a, e) :: kw).map (·.1)) = []) :
    sourceExec w D mk (n + 1) c sc (.next writes :: rest) s p =
      .error (unreachableFault outsideDomain) := by
  simp only [sourceExec, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hkeyed, hsame, hempty, sourceKeyedNext_empty, pure_ok, bind, Except.bind]

/-- For a nonempty common domain, a source key fault stops the complete body
before any RHS or continuation is evaluated. -/
theorem sourceExec_keyed_key_fault_rest (w : World) (D : Nat → Ctx → Decls)
    (mk : MapKeys) (n : Nat) (c : Ctx) (sc : Scope) (s : St) (p : SourcePart)
    (writes : List (String × Term)) (rest : List Stmt)
    (x : String) (a : Atom) (e : Term) (kw : List (String × Atom × Term))
    (first : Int) (keys : List Int) (err : String) (hp : p.alive = true)
    (hkeyed : writes.filterMap (keyedOf mk) = (x, a, e) :: kw)
    (hsame : ((x, a, e) :: kw).all (fun k => k.2.1 == a) = true)
    (hkeys : commonKeys mk (((x, a, e) :: kw).map (·.1)) = first :: keys)
    (herr : sourceNonemptyKey (D n c) sc s a = .error err) :
    sourceExec w D mk (n + 1) c sc (.next writes :: rest) s p = .error err := by
  simp only [sourceExec, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hkeyed, hsame, hkeys, pure_ok, ok_bind]
  simp [sourceKeyedNext, hp, herr, pure, Except.pure, bind, Except.bind]

/-- An out-of-domain key stops the original complete body before evaluating
any RHS or continuation. -/
theorem sourceExec_keyed_outside_rest (w : World) (D : Nat → Ctx → Decls)
    (mk : MapKeys) (n : Nat) (c : Ctx) (sc : Scope) (s : St) (p : SourcePart)
    (writes : List (String × Term)) (rest : List Stmt)
    (x : String) (a : Atom) (e : Term) (kw : List (String × Atom × Term))
    (keys : List Int) (v : Int) (hp : p.alive = true)
    (hkeyed : writes.filterMap (keyedOf mk) = (x, a, e) :: kw)
    (hsame : ((x, a, e) :: kw).all (fun k => k.2.1 == a) = true)
    (hkeys : commonKeys mk (((x, a, e) :: kw).map (·.1)) = keys)
    (hvalue : sourceNonemptyKey (D n c) sc s a = .ok v) (hv : v ∉ keys) :
    sourceExec w D mk (n + 1) c sc (.next writes :: rest) s p =
      .error (unreachableFault outsideDomain) := by
  simp only [sourceExec, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hkeyed, hsame, hkeys, pure_ok, ok_bind]
  cases keys with
  | nil => simp [sourceKeyedNext, hp, bind, Except.bind]
  | cons first restKeys =>
    simp [sourceKeyedNext, hp, hvalue, hv, pure, Except.pure, bind, Except.bind]

/-- An out-of-domain source key faults before any right side is evaluated. -/
theorem sourceKeyedNext_outside (D : Decls) (kind : String → Res SKind) (path : IPath)
    (sc : Scope) (s : St) (p : SourcePart) (mk : MapKeys) (a : Atom)
    (ks : List Int) (ws : List (String × Term)) (v : Int)
    (hp : p.alive = true) (ha : sourceNonemptyKey D sc s a = .ok v) (hv : v ∉ ks) :
    sourceKeyedNext D kind path sc s p mk a ks ws = .error (unreachableFault outsideDomain) := by
  cases ks with
  | nil => simp [sourceKeyedNext, hp, bind, Except.bind]
  | cons k rest => simp [sourceKeyedNext, hp, ha, hv, pure, Except.pure, bind, Except.bind]

/-- For an outside key, the independent source rule and the rewrite give the same fault. -/
theorem sourceKeyedNext_rewrite_outside (w : World) (n : Nat) (c : Ctx) (sc : Scope)
    (s : St) (p : Part) (sp : SourcePart) (kind : String → Res SKind)
    (mk : MapKeys) (a : Atom) (ks : List Int) (ws : List (String × Term)) (v : Int)
    (hp : p.alive = true) (hsp : sp.alive = true) (hnd : ks.Nodup)
    (hk : ks.length + 5 ≤ termFuel)
    (ha : atomInt .scopeFirst (decls w (n + 1) c) sc s s a = .ok v)
    (hf : ∀ u ∈ ks, ∀ wr ∈ retarget mk u ws, wr.2.mentions keyBinder = false)
    (hv : v ∉ ks) :
    (match sourceKeyedNext (decls w (n + 1) c) kind c.path sc s sp mk a ks ws with
      | .ok result => .ok [result.toSlots]
      | .error e => .error e) =
      exec w (n + 3) c sc [rewriteNext mk a ks ws] s p := by
  rw [sourceKeyedNext_outside _ _ _ _ _ _ _ _ _ _ _ hsp
      (sourceNonemptyKey_of_atomInt _ _ _ _ _ ha) hv,
    exec_rewriteNext w n c sc s p mk a ks ws v hp hnd hk ha hf, if_neg hv]

theorem exec_next_single (w : World) (n : Nat) (c : Ctx) (sc : Scope)
    (ws : List (String × Term)) (s : St) (p : Part) (hp : p.alive = true) :
    exec w (n + 2) c sc [.next ws] s p =
      (do
        let vals ← nextValues w (n + 1) c sc s ws
        pure [{ p with writes := p.writes ++ vals }]) := by
  rw [exec]
  simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- For a successful in-domain key, ordered source-write correspondence gives
the entire single rewritten `next`, including a write-evaluation fault. -/
theorem sourceKeyedNext_rewrite_inside
    (D : Decls) (kind : String → Res SKind) (w : World) (n : Nat) (c : Ctx)
    (sc : Scope) (s : St) (sp : SourcePart) (mk : MapKeys)
    (a : Atom) (ks : List Int) (ws : List (String × Term)) (v : Int)
    (hp : sp.alive = true) (hnd : ks.Nodup) (hk : ks.length + 5 ≤ termFuel)
    (haSource : sourceNonemptyKey D sc s a = .ok v)
    (haSlot : atomInt .scopeFirst (decls w (n + 2) c) sc s s a = .ok v)
    (hf : ∀ u ∈ ks, ∀ wr ∈ retarget mk u ws, wr.2.mentions keyBinder = false)
    (hv : v ∈ ks)
    (hvalues :
      (do
        let values ← ws.mapM (fun wr => do
          let (name, key, value) := sourceWriteTarget mk v wr
          sourceEvalWrite D kind c.path sc s name key value)
        pure (values.map SourceWrite.toSlot)) =
      nextValues w (n + 1) c sc s (retarget mk v ws)) :
    (match sourceKeyedNext D kind c.path sc s sp mk a ks ws with
      | .ok result => .ok [result.toSlots]
      | .error e => .error e) =
      exec w (n + 4) c sc [rewriteNext mk a ks ws] s sp.toSlots := by
  have hp' : sp.toSlots.alive = true := hp
  rw [exec_rewriteNext w (n + 1) c sc s sp.toSlots mk a ks ws v hp' hnd hk haSlot hf,
    if_pos hv, exec_next_single w n c sc _ s sp.toSlots hp']
  have hne : ks.isEmpty = false := by
    cases ks with
    | nil => simp at hv
    | cons _ _ => rfl
  have hcontains : ks.contains v = true := by simpa using hv
  simp only [sourceKeyedNext, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hne, haSource, hcontains, pure, Except.pure, bind, Except.bind]
  cases hsrc : ws.mapM (fun wr => do
      let (name, key, value) := sourceWriteTarget mk v wr
      sourceEvalWrite D kind c.path sc s name key value) with
  | error e =>
    simp only [hsrc, bind, Except.bind] at hvalues
    rw [← hvalues]
  | ok values =>
    simp only [hsrc, pure, Except.pure, bind, Except.bind] at hvalues
    rw [← hvalues]
    simp [SourcePart.toSlots, List.map_append, hp]

/-- A scalar write followed by a continuation, without changing its evaluation order. -/
theorem exec_next_rest (w : World) (n : Nat) (c : Ctx) (sc : Scope)
    (ws : List (String × Term)) (rest : List Stmt) (s : St) (p : Part)
    (hp : p.alive = true) :
    exec w (n + 2) c sc (.next ws :: rest) s p =
      (do
        let ps ← exec w (n + 2) c sc [.next ws] s p
        let rs ← ps.mapM (fun q => exec w (n + 1) c sc rest s q)
        pure rs.flatten) := by
  rw [exec_next_single w n c sc ws s p hp]
  rw [exec]
  simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  calc
    _ = (do
      let vals ← nextValues w (n + 1) c sc s ws
      exec w (n + 1) c sc rest s { p with alive := true, writes := p.writes ++ vals }) := by
        apply congrArg (fun values : Res (List (IPath × String × Int)) =>
          values >>= fun vals =>
            exec w (n + 1) c sc rest s { p with alive := true, writes := p.writes ++ vals })
        unfold nextValues
        apply mapM_congr'
        intro wr _
        cases c.find wr.1 <;> rfl
    _ = _ := by
      cases hv : nextValues w (n + 1) c sc s ws with
      | error e => rfl
      | ok vals =>
        cases he : exec w (n + 1) c sc rest s
            { p with alive := true, writes := p.writes ++ vals } with
        | error e => simp [he, pure, Except.pure, bind, Except.bind]
        | ok ps => simp [he, pure, Except.pure, bind, Except.bind]

/-- A choice finishes its branch before running the remaining statements. -/
theorem exec_choose_rest (w : World) (n : Nat) (c : Ctx) (sc : Scope)
    (alts rest : List Stmt) (s : St) (p : Part) (hp : p.alive = true) :
    exec w (n + 2) c sc (.choose alts :: rest) s p =
      (do
        let ps ← exec w (n + 2) c sc [.choose alts] s p
        let rs ← ps.mapM (fun q => exec w (n + 1) c sc rest s q)
        pure rs.flatten) := by
  rw [exec_choose_one w n c sc alts s p hp]
  rw [exec]
  simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases alts.mapM (fun alt => exec w (n + 1) c sc [alt] s p) <;> rfl

/-- The first generated key comparison faults before the target continuation. -/
theorem exec_rewriteNext_key_fault_rest (w : World) (n : Nat) (c : Ctx) (sc : Scope)
    (s : St) (p : Part) (mk : MapKeys) (a : Atom) (first : Int) (keys : List Int)
    (writes : List (String × Term)) (rest : List Stmt) (err : String)
    (hp : p.alive = true)
    (herr : (do let value ← sourceKeyValue (decls w (n + 1) c) sc s a
                op2 .eq value (.int first)) = .error err) :
    exec w (n + 3) c sc (rewriteNext mk a (first :: keys) writes :: rest) s p =
      .error err := by
  have hc := exec_choose_rest w (n + 1) c sc
    ((first :: keys).map (keyBranch mk a writes) ++ [outsideBranch a (first :: keys)])
    rest s p hp
  change exec w (n + 3) c sc (rewriteNext mk a (first :: keys) writes :: rest) s p =
    (do
      let ps ← exec w (n + 3) c sc [rewriteNext mk a (first :: keys) writes] s p
      let rs ← ps.mapM (fun q => exec w (n + 2) c sc rest s q)
      pure rs.flatten) at hc
  rw [hc, exec_rewriteNext_first_key_fault w n c sc s p mk a first keys writes err hp herr]
  rfl

/-- The rewritten empty-domain statement faults before its caller
continuation, independently of the key, RHSs and incoming observations. -/
theorem exec_rewriteNext_empty_rest (w : World) (n : Nat) (c : Ctx) (sc : Scope)
    (s : St) (p : Part) (mk : MapKeys) (a : Atom) (writes : List (String × Term))
    (rest : List Stmt) (hp : p.alive = true) :
    exec w (n + 3) c sc (rewriteNext mk a [] writes :: rest) s p =
      .error (unreachableFault outsideDomain) := by
  have hs : exec w (n + 3) c sc [rewriteNext mk a [] writes] s p =
      .error (unreachableFault outsideDomain) := by
    rw [rewriteNext, exec_choose_one w (n + 1) c sc _ s p hp]
    simp only [List.map_nil, List.nil_append, List.mapM_cons,
      exec_outsideBranch_empty w n c sc s p a hp, bind, Except.bind]
  have hc := exec_choose_rest w (n + 1) c sc
    (([] : List Int).map (keyBranch mk a writes) ++ [outsideBranch a []]) rest s p hp
  change exec w (n + 3) c sc (rewriteNext mk a [] writes :: rest) s p =
    (do
      let ps ← exec w (n + 3) c sc [rewriteNext mk a [] writes] s p
      let rs ← ps.mapM (fun q => exec w (n + 2) c sc rest s q)
      pure rs.flatten) at hc
  rw [hc, hs]
  rfl

/-- Complete-body equality for an empty intersection, without any key or
RHS correspondence premise and with arbitrary prior labels and events. -/
theorem sourceExec_rewriteNext_empty_rest
    (sourceWorld targetWorld : World) (D : Nat → Ctx → Decls)
    (mk : MapKeys) (sourceFuel targetFuel : Nat) (sourceCtx targetCtx : Ctx)
    (sc : Scope) (s : St) (p : SourcePart)
    (writes : List (String × Term)) (sourceRest targetRest : List Stmt)
    (x : String) (a : Atom) (e : Term) (kw : List (String × Atom × Term))
    (hp : p.alive = true)
    (hkeyed : writes.filterMap (keyedOf mk) = (x, a, e) :: kw)
    (hsame : ((x, a, e) :: kw).all (fun k => k.2.1 == a) = true)
    (hempty : commonKeys mk (((x, a, e) :: kw).map (·.1)) = []) :
    (match sourceExec sourceWorld D mk (sourceFuel + 1) sourceCtx sc
        (.next writes :: sourceRest) s p with
      | .ok ps => .ok (ps.map SourcePart.toSlots)
      | .error err => .error err) =
      exec targetWorld (targetFuel + 3) targetCtx sc
        (rewriteNext mk a [] writes :: targetRest) s p.toSlots := by
  rw [sourceExec_keyed_empty_rest sourceWorld D mk sourceFuel sourceCtx sc s p
      writes sourceRest x a e kw hp hkeyed hsame hempty,
    exec_rewriteNext_empty_rest targetWorld targetFuel targetCtx sc s p.toSlots
      mk a writes targetRest hp]

/-- A dead incoming part bypasses both the original and rewritten
continuations, retaining all pending writes, labels and events. -/
theorem sourceExec_rewriteNext_dead_rest
    (sourceWorld targetWorld : World) (D : Nat → Ctx → Decls)
    (mk : MapKeys) (sourceFuel targetFuel : Nat) (sourceCtx targetCtx : Ctx)
    (sc : Scope) (s : St) (p : SourcePart)
    (writes : List (String × Term)) (sourceRest targetRest : List Stmt)
    (a : Atom) (keys : List Int) (hp : p.alive = false) :
    (match sourceExec sourceWorld D mk (sourceFuel + 1) sourceCtx sc
        (.next writes :: sourceRest) s p with
      | .ok ps => .ok (ps.map SourcePart.toSlots)
      | .error err => .error err) =
      exec targetWorld (targetFuel + 1) targetCtx sc
        (rewriteNext mk a keys writes :: targetRest) s p.toSlots := by
  simp [sourceExec, exec, hp, SourcePart.toSlots, pure, Except.pure]

/-- The keyed-write rewrite followed by an arbitrary continuation.

The write still runs at fuel `n + 1`; the continuation runs at `n + 2`.
Fuel refinement is needed to align this result with an unexpanded whole body.
-/
theorem exec_rewriteNext_rest (w : World) (n : Nat) (c : Ctx) (sc : Scope)
    (s : St) (p : Part) (mk : MapKeys) (a : Atom) (ks : List Int)
    (ws : List (String × Term)) (v : Int) (rest : List Stmt)
    (hp : p.alive = true) (hnd : ks.Nodup) (hk : ks.length + 5 ≤ termFuel)
    (ha : atomInt .scopeFirst (decls w (n + 1) c) sc s s a = .ok v)
    (hf : ∀ u ∈ ks, ∀ wr ∈ retarget mk u ws, wr.2.mentions keyBinder = false) :
    exec w (n + 3) c sc (rewriteNext mk a ks ws :: rest) s p =
      if v ∈ ks then
        (do
          let ps ← exec w (n + 1) c sc [.next (retarget mk v ws)] s p
          let rs ← ps.mapM (fun q => exec w (n + 2) c sc rest s q)
          pure rs.flatten)
      else .error (unreachableFault outsideDomain) := by
  have hc := exec_choose_rest w (n + 1) c sc
    (ks.map (keyBranch mk a ws) ++ [outsideBranch a ks]) rest s p hp
  change exec w (n + 3) c sc (rewriteNext mk a ks ws :: rest) s p =
    (do
      let ps ← exec w (n + 3) c sc [rewriteNext mk a ks ws] s p
      let rs ← ps.mapM (fun q => exec w (n + 2) c sc rest s q)
      pure rs.flatten) at hc
  rw [hc, exec_rewriteNext w n c sc s p mk a ks ws v hp hnd hk ha hf]
  by_cases hv : v ∈ ks
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv]
    rfl

/-- The rewrite preserves a resolved write and its entire continuation at greater fuel.
This includes faults in the continuation, not only successful paths. -/
theorem exec_rewriteNext_rest_fuel (w : World) (n : Nat) (c : Ctx) (sc : Scope)
    (s : St) (p : Part) (mk : MapKeys) (a : Atom) (ks : List Int)
    (ws : List (String × Term)) (v : Int) (rest : List Stmt)
    (hp : p.alive = true) (hnd : ks.Nodup) (hk : ks.length + 5 ≤ termFuel)
    (ha : atomInt .scopeFirst (decls w (n + 2) c) sc s s a = .ok v)
    (hf : ∀ u ∈ ks, ∀ wr ∈ retarget mk u ws, wr.2.mentions keyBinder = false)
    (hv : v ∈ ks) :
    FuelRefines
      (exec w (n + 2) c sc (.next (retarget mk v ws) :: rest) s p)
      (exec w (n + 4) c sc (rewriteNext mk a ks ws :: rest) s p) := by
  rw [exec_next_rest w n c sc _ rest s p hp,
    exec_rewriteNext_rest w (n + 1) c sc s p mk a ks ws v rest hp hnd hk ha hf,
    if_pos hv]
  apply FuelRefines.bind (FuelRefines.refl _)
  intro ps
  apply FuelRefines.bind
  · exact FuelRefines.mapM
      (fun q => exec_fuel w c sc rest s q (by omega)) ps
  · intro _
    exact FuelRefines.refl _

end Talia.Ref
