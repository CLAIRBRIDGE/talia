import Talia.Ref.MapBody

namespace Talia.Ref

/-- The first-file lookup used by `closure` commutes with expansion. -/
private theorem expandProject_file_lookup {mk : MapKeys} {q q' : Project}
    (h : expandProject mk q = .ok q') (name : String) :
    (q.file? name).map (expandFile mk) =
      (q'.file? name).map (fun f => Except.ok f) := by
  unfold expandProject at h
  cases hfiles : q.files.mapM (expandFile mk) with
  | error err => simp [hfiles, bind, Except.bind] at h
  | ok files =>
    simp only [hfiles, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h
    cases h
    exact mapM_find_observation (expandFile mk) (·.name) (·.name)
      (expandFile mk) Except.ok (fun _ _ he => ⟨(expandFile_ok he).1, he.symm⟩)
      q.files files name hfiles

/-- A source entry file pairs with its actual expanded entry file,
including when the project list contains another file of the same name. -/
theorem Expands.entry_file_expanded {q q' : Project} {mk : MapKeys}
    (h : Expands q mk q') {x : String} {keys : List Int} (hm : (x, keys) ∈ mk)
    {f : File} (hf : f ∈ closure q q.entry) :
    ∃ g ∈ closure q' q'.entry, expandFile mk f = .ok g := by
  rcases h with ⟨_, he, _⟩ | ⟨_, _, _, _, _, he, _, _, _, _⟩
  · rw [he] at hm
    simp at hm
  · unfold closure at hf ⊢
    obtain ⟨name, hn, hfind⟩ := List.mem_filterMap.mp hf
    have hlookup := expandProject_file_lookup he name
    rw [hfind] at hlookup
    cases hg : q'.file? name with
    | none => simp [hg] at hlookup
    | some g =>
      refine ⟨g, List.mem_filterMap.mpr ⟨name, ?_, hg⟩, ?_⟩
      · rw [← (expandProject_sameUseGraph he).closure_names]
        exact hn
      · simpa [hg] using hlookup

private theorem entry_step_eq {q : Project} {f : File} (hf : f ∈ closure q q.entry)
    {body stmts : List Stmt} (hb : f.step = some body) (hs : stepBlock q = .ok stmts) :
    body = stmts := by
  have hm : body ∈ (closure q q.entry).filterMap (·.step) :=
    List.mem_filterMap.mpr ⟨f, hf, hb⟩
  unfold stepBlock at hs
  cases he : (closure q q.entry).filterMap (·.step) with
  | nil => simp [he] at hm
  | cons first rest =>
    cases rest with
    | nil =>
      simp only [he, List.mem_singleton] at hm
      rw [he] at hs
      cases hm
      exact Except.ok.inj hs
    | cons second tail => rw [he] at hs; cases hs

/-- A checked keyed-write occurrence in an expanded body. This records the
rewrite and its static proof obligations, not whether execution reaches it. -/
structure KeyedNextIn (mk : MapKeys) (a : Atom) (keys : List Int)
    (writes : List (String × Term)) (body : List Stmt) : Prop where
  occurs : StmtOccurs (rewriteNext mk a keys writes) body
  nodup : keys.Nodup
  guardFuel : keys.length + 5 ≤ termFuel
  fresh : ∀ u ∈ keys, ∀ wr ∈ retarget mk u writes, wr.2.mentions keyBinder = false

/-- Literal C3 at this occurrence, with the actual continuation budget.
The continuation takes the ordered `Part`s from the direct `next`. It runs
only if that `next` succeeds. Both sides use the same expanded interpreter. -/
theorem KeyedNextIn.exec_rest {mk : MapKeys} {a : Atom} {keys : List Int}
    {writes : List (String × Term)} {body : List Stmt}
    (h : KeyedNextIn mk a keys writes body)
    (w : World) (n : Nat) (c : Ctx) (sc : Scope) (s : St) (p : Part) (rest : List Stmt)
    (hp : p.alive = true) {v : Int}
    (ha : atomInt .scopeFirst (decls w (n + 1) c) sc s s a = .ok v) :
    exec w (n + 3) c sc (rewriteNext mk a keys writes :: rest) s p =
      if v ∈ keys then
        (do
          let ps ← exec w (n + 1) c sc [.next (retarget mk v writes)] s p
          let rs ← ps.mapM (fun part => exec w (n + 2) c sc rest s part)
          pure rs.flatten)
      else .error (unreachableFault outsideDomain) :=
  exec_rewriteNext_rest w n c sc s p mk a keys writes v rest hp h.nodup h.guardFuel ha h.fresh

private theorem bind_parts {α : Type} (write : Res (List Part))
    (tail : List Part → Res (List (List Part))) (finish : List Part → Res α) :
    (do
      let parts ← (do let ps ← write; let rs ← tail ps; pure rs.flatten)
      finish parts) =
    (do
      let ps ← write
      let rs ← tail ps
      finish rs.flatten) := by
  cases write with
  | error err => rfl
  | ok ps =>
    simp only [bind, Except.bind]
    cases tail ps <;> rfl

/-- C3 under a resolved `enabled` test whose action starts with the checked
rewrite. The callee sees only the zipped arguments. The test inspects
the live parts without applying their writes. -/
theorem KeyedNextIn.actionEnabled_head {mk : MapKeys} {a : Atom} {keys : List Int}
    {writes : List (String × Term)} {act : Action}
    (h : KeyedNextIn mk a keys writes act.body)
    (w : World) (n : Nat) (c callee : Ctx) (ip : IPath) (name : String)
    (argv : List Int) (s : St) (rest : List Stmt)
    (hbody : act.body = rewriteNext mk a keys writes :: rest)
    (hctx : descend w (n + 3) c ip = .ok callee)
    (hmaps : mapsAreStates callee = true)
    (hfind : callee.find name = .action act) (harity : act.params.length = argv.length)
    {v : Int}
    (hkey : atomInt .scopeFirst (decls w (n + 1) callee)
      (act.params.zip (argv.map Val.int)) s s a = .ok v) :
    let sc := act.params.zip (argv.map Val.int)
    actionEnabled w (n + 4) c ip name argv s =
      if v ∈ keys then
        (do
          let ps ← exec w (n + 1) callee sc [.next (retarget mk v writes)] s {}
          let rs ← ps.mapM (fun part => exec w (n + 2) callee sc rest s part)
          pure (rs.flatten.any (·.alive)))
      else .error (unreachableFault outsideDomain) := by
  simp only [actionEnabled, hctx, hmaps, hfind, harity, Bool.not_true,
    Bool.false_eq_true, bne_self_eq_false, ↓reduceIte, pure, Except.pure, bind, Except.bind, hbody]
  rw [h.exec_rest w n callee _ s {} rest rfl hkey]
  by_cases hv : v ∈ keys
  · simp only [if_pos hv]
    exact bind_parts _ _ (fun parts => pure (parts.any (·.alive)))
  · simp only [if_neg hv]

/-- C3 under a resolved statement call at an action's entry. The call label
precedes the action body; the action and caller tails keep their own scopes
and run in that order. A body fault skips the caller's continuation. -/
theorem KeyedNextIn.exec_call_head {mk : MapKeys} {a : Atom} {keys : List Int}
    {writes : List (String × Term)} {act : Action}
    (h : KeyedNextIn mk a keys writes act.body)
    (w : World) (n : Nat) (c callee : Ctx) (sc : Scope) (s : St) (p : Part)
    (path : List Seg) (ip : IPath) (name : String) (args : List Atom) (argv : List Int)
    (inner outer : List Stmt) (hp : p.alive = true)
    (hbody : act.body = rewriteNext mk a keys writes :: inner)
    (hpath : resolvePath .scopeFirst (decls w (n + 3) c) sc s s path = .ok ip)
    (hargs : atomsInt .scopeFirst (decls w (n + 3) c) sc s s args = .ok argv)
    (hctx : descend w (n + 3) c ip = .ok callee)
    (hfind : callee.find name = .action act) (harity : act.params.length = argv.length)
    {v : Int}
    (hkey : atomInt .scopeFirst (decls w (n + 1) callee)
      (act.params.zip (argv.map Val.int)) s s a = .ok v) :
    let localScope := act.params.zip (argv.map Val.int)
    let labelled := { p with labels := p.labels ++ [(callee.path, name, argv)] }
    exec w (n + 4) c sc (.call path name args :: outer) s p =
      if v ∈ keys then
        (do
          let ps ← exec w (n + 1) callee localScope [.next (retarget mk v writes)] s labelled
          let rs ← ps.mapM (fun part => exec w (n + 2) callee localScope inner s part)
          let out ← rs.flatten.mapM (fun part => exec w (n + 3) c sc outer s part)
          pure out.flatten)
      else .error (unreachableFault outsideDomain) := by
  dsimp only
  rw [exec]
  simp only [hp, Bool.not_true, Bool.false_eq_true, hpath, hargs, hctx, hfind, harity,
    bne_self_eq_false, ↓reduceIte, pure, Except.pure, bind, Except.bind, hbody]
  let labelled : Part := { p with alive := true, labels := p.labels ++ [(callee.path, name, argv)] }
  have hc := h.exec_rest w n callee _ s labelled inner rfl hkey
  dsimp only [labelled] at hc
  rw [hc]
  by_cases hv : v ∈ keys
  · simp only [if_pos hv]
    exact bind_parts _ _ (fun parts => do
      let out ← parts.mapM (fun part => exec w (n + 3) c sc outer s part)
      pure out.flatten)
  · simp only [if_neg hv]

/-- Successful body rewriting supplies the hypotheses of literal C3 at a
nested `next`, without a premise about its RHSs or the surrounding body. -/
theorem Expands.keyed_next_in {q q' : Project} {mk : MapKeys} (h : Expands q mk q')
    {source target : List Stmt} (hb : rewriteStmts mk source = .ok target)
    {writes : List (String × Term)} (hn : StmtOccurs (.next writes) source)
    {x : String} {a : Atom} {rhs : Term} {kw : List (String × Atom × Term)}
    (hk : writes.filterMap (keyedOf mk) = (x, a, rhs) :: kw) :
    KeyedNextIn mk a (commonKeys mk (((x, a, rhs) :: kw).map (·.1))) writes target := by
  obtain ⟨out, hout, hocc⟩ := rewriteStmts_occurs_rewrite mk hn target hb
  obtain ⟨_, _, hshape⟩ := rewriteStmt_keyed_shape mk writes x a rhs kw out hk hout
  have hfresh := rewriteStmt_keyed_fresh mk writes x a rhs kw out hk hout
  have ⟨hnd, hfuel⟩ := h.commonKeys_limits (((x, a, rhs) :: kw).map (·.1))
  subst out
  exact ⟨hocc, hnd, hfuel, fun u _ wr hw => hfresh u wr hw⟩

/-- Literal C3 applies to the actual expanded step selected by `stepBlock`,
not just to a body in an arbitrary file of the expanded project. -/
theorem Expands.entry_step_c3 {q q' : Project} {mk : MapKeys} (h : Expands q mk q')
    {name : String} {keys : List Int} (hm : (name, keys) ∈ mk)
    {f : File} (hf : f ∈ closure q q.entry) {body stmts : List Stmt}
    (hb : f.step = some body) (hs : stepBlock q' = .ok stmts)
    {writes : List (String × Term)} (hn : StmtOccurs (.next writes) body)
    {x : String} {a : Atom} {rhs : Term} {kw : List (String × Atom × Term)}
    (hk : writes.filterMap (keyedOf mk) = (x, a, rhs) :: kw) :
    KeyedNextIn mk a (commonKeys mk (((x, a, rhs) :: kw).map (·.1))) writes stmts := by
  obtain ⟨g, hg, he⟩ := h.entry_file_expanded hm hf
  obtain ⟨target, ht, hr⟩ := (expandFile_ok he).step_exists hb
  have heq := entry_step_eq hg ht hs
  subst stmts
  exact h.keyed_next_in hr hn hk

/-- The paired action lies in the expanded entry closure. Its parameter
list is unchanged; the key premise uses the scope at the reached site. -/
theorem Expands.entry_action_c3 {q q' : Project} {mk : MapKeys} (h : Expands q mk q')
    {name : String} {keys : List Int} (hm : (name, keys) ∈ mk)
    {f : File} (hf : f ∈ closure q q.entry) {act : Action} (ha : act ∈ f.actions)
    {writes : List (String × Term)} (hn : StmtOccurs (.next writes) act.body)
    {x : String} {a : Atom} {rhs : Term} {kw : List (String × Atom × Term)}
    (hk : writes.filterMap (keyedOf mk) = (x, a, rhs) :: kw) :
    ∃ g ∈ closure q' q'.entry, ∃ target ∈ g.actions,
      target.name = act.name ∧ target.params = act.params ∧
      rewriteStmts mk act.body = .ok target.body ∧
      KeyedNextIn mk a (commonKeys mk (((x, a, rhs) :: kw).map (·.1))) writes target.body := by
  obtain ⟨g, hg, he⟩ := h.entry_file_expanded hm hf
  obtain ⟨target, ht, hname, hparams, hr⟩ := expandFile_action_forward he ha
  exact ⟨g, hg, target, ht, hname, hparams, hr, h.keyed_next_in hr hn hk⟩

/-- The actual checked step and the paired entry actions carry literal C3
at their keyed-write occurrences. It does not assert that a trace visits
an occurrence, or that a source action name resolves without a clash. -/
structure EntryLiteralC3 (q q' : Project) (mk : MapKeys) (stmts : List Stmt) : Prop where
  step : ∀ {f body writes x a rhs kw},
    f ∈ closure q q.entry → f.step = some body → StmtOccurs (.next writes) body →
    writes.filterMap (keyedOf mk) = (x, a, rhs) :: kw →
    KeyedNextIn mk a (commonKeys mk (((x, a, rhs) :: kw).map (·.1))) writes stmts
  action : ∀ {f act writes x a rhs kw},
    f ∈ closure q q.entry → act ∈ f.actions → StmtOccurs (.next writes) act.body →
    writes.filterMap (keyedOf mk) = (x, a, rhs) :: kw →
    ∃ g ∈ closure q' q'.entry, ∃ target ∈ g.actions,
      target.name = act.name ∧ target.params = act.params ∧
      rewriteStmts mk act.body = .ok target.body ∧
      KeyedNextIn mk a (commonKeys mk (((x, a, rhs) :: kw).map (·.1))) writes target.body

theorem Expands.entry_literal_c3 {q q' : Project} {mk : MapKeys} (h : Expands q mk q')
    {stmts : List Stmt} (hs : stepBlock q' = .ok stmts) : EntryLiteralC3 q q' mk stmts := by
  have nonempty : ∀ {writes : List (String × Term)} {x a rhs kw},
      writes.filterMap (keyedOf mk) = (x, a, rhs) :: kw → ∃ m, m ∈ mk := by
    cases mk with
    | cons m rest => exact fun _ => ⟨m, List.mem_cons_self⟩
    | nil =>
      intro writes x a rhs kw hk
      have hnil : writes.filterMap (keyedOf []) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro wr _
        obtain ⟨name, e⟩ := wr
        cases e <;> simp [keyedOf]
      rw [hnil] at hk
      cases hk
  constructor
  · intro f body writes x a rhs kw hf hb hn hk
    obtain ⟨⟨m, ks⟩, hm⟩ := nonempty hk
    exact h.entry_step_c3 hm hf hb hs hn hk
  · intro f act writes x a rhs kw hf ha hn hk
    obtain ⟨⟨m, ks⟩, hm⟩ := nonempty hk
    exact h.entry_action_c3 hm hf ha hn hk

/-- A reached branch's canonical indexed RHS reads the actual expanded
slot. Both scopes return its decoded cell. The branch-key premise and the
read-key premise are separate; neither stands for evaluator agreement. -/
theorem Expands.entry_c3_indexed_value {q q' : Project} {mk : MapKeys}
    (h : Expands q mk q') {body : List Stmt} {guard : Atom} {branchKeys : List Int}
    {writes : List (String × Term)} (site : KeyedNextIn mk guard branchKeys writes body)
    {v : Int} (hv : v ∈ branchKeys)
    {dst x : String} {dstKeys ks : List Int} (hdst : (dst, dstKeys) ∈ mk)
    (hm : (x, ks) ∈ mk) (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1))
    {writeKey a : Atom} (hw : (readFnName dst, .letE keyBinder (atomTerm writeKey)
      (.call [] (readFnName x) [a])) ∈ writes)
    {lay : Layout} (hlay : layoutOf q' = .ok lay) (n : Nat) (sc : Scope) (s : St)
    {key : Int} (ha : atomInt .scopeFirst (decls { proj := q', lay := lay } (n + 5)
      (entryCtx q')) sc s s a = .ok key) (hk : key ∈ ks)
    {i : Nat} (hi : lay.findIdx? (· == (([] : IPath), slotName x key)) = some i)
    {raw : Int} (hraw : s[i]? = some raw) :
    let rhs := Term.call [] (readFnName x) [a]
    let D := decls { proj := q', lay := lay } (n + 5) (entryCtx q')
    (slotName dst v, rhs) ∈ retarget mk v writes ∧
      (([] : IPath), slotName x key) ∈ lay ∧
      ∃ slot, (entryCtx q').find (slotName x key) = .state slot ∧
        eval .scopeFirst D termFuel sc s s rhs = decodeVal slot.kind raw ∧
        eval .scopeFirst D termFuel ((keyBinder, .int 0) :: sc) s s rhs = decodeVal slot.kind raw := by
  let w : World := { proj := q', lay := lay }
  have hmem : (slotName dst v, Term.call [] (readFnName x) [a]) ∈ retarget mk v writes := by
    apply List.mem_map.mpr
    exact ⟨_, hw, by rw [h.keyedOf_canonical hdst writeKey]⟩
  have fresh := site.fresh v hv _ hmem
  have hentry := h.source_entry_layoutOf hm
  rw [hlay] at hentry
  have hslot : (([] : IPath), slotName x key) ∈ lay := by
    rw [Except.ok.inj hentry]
    exact List.mem_map.mpr ⟨_, h.source_entry_map_mem hm here hk, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hslots⟩ := h.map_lookup hm here
  obtain ⟨slot, hs, _, _⟩ := hslots key hk
  change (entryCtx q').find (slotName x key) = .state slot at hs
  obtain ⟨m, hterm⟩ : ∃ m, termFuel = m + 1 := ⟨termFuel - 1, by unfold termFuel; omega⟩
  have heval : eval .scopeFirst (decls w (n + 5) (entryCtx q')) termFuel sc s s
      (.call [] (readFnName x) [a]) = decodeVal slot.kind raw := by
    rw [hterm, readFn_eval w (n + 2) m (entryCtx q') .scopeFirst sc s s x ks a key
      (h.map_readFn hm here) (h.map_keys_termFuel hm) ha, if_pos hk]
    simp only [readName, hs, Bool.false_eq_true, ↓reduceIte]
    simp [curState, entryCtx, Ctx.maps, Ctx.owner, Ctx.path, w, hi, hraw,
      pure, Except.pure, bind, Except.bind]
  dsimp only
  refine ⟨hmem, hslot, slot, hs, heval, ?_⟩
  rw [eval_fresh _ _ _ _ _ _ _ _ fresh]
  exact heval

/-- Add literal C3 to the existing accepted expanded path. No reader-origin
or type-checker premise is needed. The original soundness theorem is unchanged. -/
theorem checkClaim_sound_literal_c3 {p : Project} {S C actual job : String} {trace : List Named}
    (h : checkClaim p S C actual job trace = .ok ()) :
    ∃ q mk q' lay stmts e rf s0 ns,
      selectProject p S C = .ok q ∧ expandMaps q = .ok (mk, q') ∧ Expands q mk q' ∧
      projectRefusals q' = [] ∧ layoutOf q' = .ok lay ∧ stepBlock q' = .ok stmts ∧
      EntryLiteralC3 q q' mk stmts ∧
      traceTarget { proj := q', lay := lay } actual job = .ok (e, rf) ∧
      toStates lay (statesFor e trace) = .ok (s0 :: ns.map (·.1)) ∧
      initState { proj := q', lay := lay } = .ok s0 ∧
      Chain (nodeSys { proj := q', lay := lay } stmts) ((s0, false) :: ns) ∧
      EndFact { proj := q', lay := lay } stmts e rf (lastTwo none (s0, false) ns) := by
  obtain ⟨q, _, _, hsel, _, _, _, _, _, _, _, _, _, _, _, _, mk, q', hx, he, hr,
    lay, stmts, e, rf, sts, hl, hb, ht, _, hts, s0, ns, hi, rfl, hc, hf⟩ := checkClaim_sound h
  exact ⟨q, mk, q', lay, stmts, e, rf, s0, ns, hsel, hx, he, hr, hl, hb,
    he.entry_literal_c3 hb, ht, hts, hi, hc, hf⟩

end Talia.Ref
