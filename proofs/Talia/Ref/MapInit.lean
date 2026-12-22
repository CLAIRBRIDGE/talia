import Talia.Ref.LiteralC3

namespace Talia.Ref

private theorem filterMap_as_flatMap {α β : Type} (f : α → Option β) (xs : List α) :
    xs.flatMap (fun x => (f x).toList) = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : f x <;> simp [hx, ih]

private theorem expandProject_init_blocks {q q' : Project} {mk : MapKeys}
    (h : expandProject mk q = .ok q') :
    (closure q' q'.entry).filterMap (·.init) =
      ((closure q q.entry).filterMap (·.init)).map (List.map (fillStmt mk)) := by
  have hgraph := (expandProject_sameUseGraph h).closure_names
  have hlookup : ∀ name,
      (q.file? name).map (fun f => (f.init.map (List.map (fillStmt mk))).toList) =
        (q'.file? name).map (fun f => f.init.toList) := by
    unfold expandProject at h
    cases hf : q.files.mapM (expandFile mk) with
    | error err => simp [hf, bind, Except.bind] at h
    | ok files =>
      simp only [hf, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      cases h
      exact fun name => mapM_find_observation (expandFile mk) (·.name) (·.name)
        (fun f => (f.init.map (List.map (fillStmt mk))).toList) (fun f => f.init.toList)
        (fun _ _ he => ⟨(expandFile_ok he).1, congrArg Option.toList (expandFile_ok he).2.2.2.2.2.1⟩)
        q.files files name hf
  unfold closure
  rw [← hgraph]
  simpa only [filterMap_as_flatMap, ← List.map_filterMap] using
    (filterMap_flatMap_observation q.file? q'.file?
      (fun f => (f.init.map (List.map (fillStmt mk))).toList) (fun f => f.init.toList) hlookup _).symm

private def collectInit (acc : List (String × Term)) : Stmt → Res (List (String × Term))
  | .next ws => .ok (acc ++ ws)
  | .refuse r => .error s!"refused: {r}"
  | _ => .error "refused: an init that is not a list of values"

private theorem collectInit_expand (mk : MapKeys) :
    ∀ (body : List Stmt) (acc : List (String × Term)),
      (body.map (fillStmt mk)).foldlM collectInit (expandWrites mk acc) =
        (do let writes ← body.foldlM collectInit acc; pure (expandWrites mk writes))
  | [], _ => rfl
  | st :: rest, acc => by
    cases st <;>
      simp [collectInit, fillStmt, bind, Except.bind, pure, Except.pure]
    case next writes =>
      rw [← show expandWrites mk (acc ++ writes) = expandWrites mk acc ++ expandWrites mk writes by
        simp [expandWrites]]
      exact collectInit_expand mk rest (acc ++ writes)

/-- Expansion preserves the actual entry `initWrites` result, including
block-count and statement faults, then expands fills in original order. -/
theorem Expands.entry_initWrites {q q' : Project} {mk : MapKeys} (h : Expands q mk q')
    {x : String} {keys : List Int} (hm : (x, keys) ∈ mk) :
    initWrites (entryCtx q') =
      (do let writes ← initWrites (entryCtx q); pure (expandWrites mk writes)) := by
  rcases h with ⟨_, he, _⟩ | ⟨_, _, _, _, _, he, _, _, _, _⟩
  · rw [he] at hm
    simp at hm
  · unfold initWrites
    have hb := expandProject_init_blocks he
    have hblocks : ((entryCtx q').files.filterMap (·.init)) =
        (((entryCtx q).files.filterMap (·.init)).map (List.map (fillStmt mk))) := hb
    rw [hblocks]
    cases (entryCtx q).files.filterMap (·.init) with
    | nil => rfl
    | cons body rest =>
      cases rest with
      | nil => exact collectInit_expand mk body []
      | cons next tail => rfl

/-- Initialization from the selected source entry's addresses and fill terms.
Each cell still evaluates in the expanded declaration environment, as M2
requires for indexed reads. Do not read `init` eagerly for an empty layout. -/
def sourceEntryInit (q : Project) (mk : MapKeys) (w : World) : Res St := do
  let vals ← (sourceEntryLayout q mk).mapM (fun addr => do
    let ws ← initWrites (entryCtx q)
    match ((sourceInitTerms mk ws).find?
      (fun wr => wr.toSlot.1 == addr.toSlot.2)).map (·.2.2) with
    | some e => eval .scopeFirst (decls w deepFuel (entryCtx w.proj)) termFuel [] #[] #[] e >>=
        encodeVal (kindIn (entryCtx w.proj) addr.toSlot.2)
    | none => throw s!"refused: no initial value for {fullName addr.toSlot.1 addr.toSlot.2}")
  pure vals.toArray

private theorem lookup_sourceInitTerms (name : String) :
    ∀ ws : List SourceInitTerm,
      (ws.map SourceInitTerm.toSlot).lookup name =
        (ws.find? (fun wr => wr.toSlot.1 == name)).map (·.2.2)
  | [] => rfl
  | wr :: rest => by
    obtain ⟨x, k, e⟩ := wr
    simp only [List.map_cons, SourceInitTerm.toSlot, List.lookup_cons, List.find?_cons]
    by_cases h : name = sourceSlotName x k
    · simp [h]
    · have hf : (name == sourceSlotName x k) = false := by simp [h]
      have hr : (sourceSlotName x k == name) = false := by simp [Ne.symm h]
      simpa only [hf, hr] using lookup_sourceInitTerms name rest

/-- On the actual layout, the checker computes exactly the source-entry
initialization recipe, with the same array order, first lookup and errors. -/
theorem Expands.entry_initState {q q' : Project} {mk : MapKeys} (h : Expands q mk q')
    {x : String} {keys : List Int} (hm : (x, keys) ∈ mk)
    {lay : Layout} (hlay : layoutOf q' = .ok lay) :
    initState { proj := q', lay := lay } = sourceEntryInit q mk { proj := q', lay := lay } := by
  let w : World := { proj := q', lay := lay }
  have hctx : allCtxs w 64 (entryCtx q') = .ok [entryCtx q'] := by
    change allCtxs w (63 + 1) (entryCtx q') = _
    rw [allCtxs]
    simp [h.expanded_entry_no_instances hm, bind, Except.bind, pure, Except.pure]
  have hsource := h.source_entry_layoutOf hm
  rw [hlay] at hsource
  change initState w = sourceEntryInit q mk w
  unfold initState
  change allCtxs w 64 (entryCtx w.proj) = .ok [entryCtx w.proj] at hctx
  rw [hctx, ok_bind]
  unfold sourceEntryInit
  apply congrArg (fun result : Res (List Int) => result >>= fun vals => pure vals.toArray)
  have hwlay : w.lay = (sourceEntryLayout q mk).map SourceAddr.toSlot := Except.ok.inj hsource
  rw [hwlay, List.mapM_map]
  apply mapM_congr'
  intro addr haddr
  have hp : addr.toSlot.1 = [] := by
    have hp' : addr.toSlot ∈ (sourceEntryLayout q mk).map SourceAddr.toSlot :=
      List.mem_map_of_mem haddr
    rw [sourceEntryLayout_toSlots] at hp'
    obtain ⟨_, _, he⟩ := List.mem_map.mp hp'
    exact (congrArg Prod.fst he).symm
  have hfind : [entryCtx w.proj].find? (fun c => c.path == addr.toSlot.1) =
      some (entryCtx q') := by simp [hp, w, entryCtx, Ctx.path]
  dsimp only [Function.comp_def]
  rw [hfind]
  change (do
    let ws ← initWrites (entryCtx q')
    match ws.lookup addr.toSlot.2 with
    | some e => eval .scopeFirst (decls w deepFuel (entryCtx q')) termFuel [] #[] #[] e >>=
        encodeVal (kindIn (entryCtx q') addr.toSlot.2)
    | none => throw s!"refused: no initial value for {fullName addr.toSlot.1 addr.toSlot.2}") = _
  rw [h.entry_initWrites hm]
  cases hw : initWrites (entryCtx q) with
  | error err => rfl
  | ok ws =>
    simp only [bind, Except.bind, pure, Except.pure]
    rw [← sourceInitTerms_toSlots, lookup_sourceInitTerms]

/-- The accepted expanded path starts at the state computed from the
selected source entry's fills, when the selected project declares maps.
The same path retains literal C3 at its checked step and action sites. -/
theorem checkClaim_sound_map_init {p : Project} {S C actual job : String} {trace : List Named}
    (h : checkClaim p S C actual job trace = .ok ()) :
    ∃ q mk q' lay stmts e rf s0 ns,
      selectProject p S C = .ok q ∧ expandMaps q = .ok (mk, q') ∧ Expands q mk q' ∧
      projectRefusals q' = [] ∧ layoutOf q' = .ok lay ∧ stepBlock q' = .ok stmts ∧
      EntryLiteralC3 q q' mk stmts ∧
      traceTarget { proj := q', lay := lay } actual job = .ok (e, rf) ∧
      toStates lay (statesFor e trace) = .ok (s0 :: ns.map (·.1)) ∧
      initState { proj := q', lay := lay } = .ok s0 ∧
      (mk ≠ [] → sourceEntryInit q mk { proj := q', lay := lay } = .ok s0) ∧
      Chain (nodeSys { proj := q', lay := lay } stmts) ((s0, false) :: ns) ∧
      EndFact { proj := q', lay := lay } stmts e rf (lastTwo none (s0, false) ns) := by
  obtain ⟨q, mk, q', lay, stmts, e, rf, s0, ns, hs, hx, he, hr, hl, hb, hc3, ht, hts,
    hi, hc, hf⟩ := checkClaim_sound_literal_c3 h
  refine ⟨q, mk, q', lay, stmts, e, rf, s0, ns, hs, hx, he, hr, hl, hb, hc3, ht, hts,
    hi, ?_, hc, hf⟩
  intro hmk
  cases mk with
  | nil => exact (hmk rfl).elim
  | cons m rest =>
    obtain ⟨x, keys⟩ := m
    rw [← he.entry_initState (x := x) (keys := keys) List.mem_cons_self hl]
    exact hi

end Talia.Ref
