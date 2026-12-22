import Talia.Ref.Init
import Talia.Ref.MapBody
import Talia.Ref.Steps
import Talia.MapValues

namespace Talia.Ref

def SourceState.mapValue (s : SourceState) (path : IPath) (name : String) (keys : List Int) :
    MapValue Int Int :=
  let read := fun k => s.get? (path, name, some k)
  let dom := fun k => (read k).isSome
  ⟨dom, fun k => (read k).getD 0, MapValue.keyCount (keys.filter dom)⟩

theorem SourceState.mapValue_get (s : SourceState) (path : IPath) (name : String) (keys : List Int)
    (k : Int) : (s.mapValue path name keys).get? k = s.get? (path, name, some k) := by
  cases h : s.get? (path, name, some k) <;> simp [SourceState.mapValue, MapValue.get?, h]

theorem SourceState.get_present {s : SourceState} (full : s.values.size = s.layout.length)
    (a : SourceAddr) : (s.get? a).isSome = true ↔ a ∈ s.layout := by
  unfold SourceState.get?
  generalize h : s.layout.findIdx? (· == a) = idx
  have any : idx.isSome = s.layout.any (· == a) := by rw [← h, List.findIdx?_isSome]
  have mem : idx.isSome = true ↔ a ∈ s.layout := by
    rw [any]
    simp [List.any_eq_true]
  cases idx with
  | none => simpa using mem
  | some i =>
    have hi := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
    have valid : i < s.values.size := by simpa only [full] using hi
    simpa [Array.getElem?_eq_getElem valid] using mem

theorem Expands.source_entry_key_iff {q q' : Project} {mk : MapKeys}
    (expands : Expands q mk q') {name : String} {keys : List Int} (hk : mk.lookup name = some keys)
    (here : name ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1)) (k : Int) :
    (([] : IPath), name, some k) ∈ sourceEntryLayout q mk ↔ k ∈ keys := by
  constructor
  · intro h
    obtain ⟨f, _, hin⟩ := List.mem_flatMap.mp h
    obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hin
    cases kd : mk.lookup d.name with
    | none => simp [sourceStateAddrs, kd] at hd
    | some ks =>
      simp only [sourceStateAddrs, kd] at hd
      obtain ⟨j, hj, he⟩ := List.mem_map.mp hd
      have dn : d.name = name := congrArg (fun a : SourceAddr => a.2.1) he
      have jk : j = k := Option.some.inj (congrArg (fun a : SourceAddr => a.2.2) he)
      rw [dn, hk] at kd
      cases kd
      exact jk ▸ hj
  · exact fun h => expands.source_entry_map_mem (mapKeys_lookup_member _ _ _ hk) here h

def entryMapValue (q : Project) (mk : MapKeys) (name : String) (keys : List Int) (s : St) :
    MapValue Int Int :=
  (SourceState.mk (sourceEntryLayout q mk) s).mapValue [] name keys

theorem entryMapValue_get (q : Project) (mk : MapKeys) (name : String) (keys : List Int)
    (s : St) (k : Int) :
    (entryMapValue q mk name keys s).get? k =
      (SourceState.mk (sourceEntryLayout q mk) s).get? ([], name, some k) :=
  SourceState.mapValue_get _ _ _ _ _

theorem Expands.entryMapValue_domain {q q' : Project} {mk : MapKeys}
    (expands : Expands q mk q') {name : String} {keys : List Int} (hk : mk.lookup name = some keys)
    (here : name ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1)) {s : St}
    (full : s.size = (sourceEntryLayout q mk).length) :
    ∀ k, (entryMapValue q mk name keys s).dom k = true ↔ k ∈ keys := by
  intro k
  exact (SourceState.get_present (s := ⟨sourceEntryLayout q mk, s⟩) full _).trans
    (expands.source_entry_key_iff hk here k)

theorem succOf_keeps_size (w : World) (stmts : List Stmt) (s : St) :
    AllOk (fun r => ∀ o ∈ r.outs, o.next.size = s.size) (succOf w stmts s) := by
  unfold succOf
  refine AllOk.bind (AllOk.any _) (fun ps _ => ?_)
  refine AllOk.bind (AllOk.mapM _ _ (fun part _ => ?_)) (fun outs ho => AllOk.ret ho)
  refine AllOk.bind (applyLoop_size w.lay part.writes s []) (fun t size => ?_)
  exact AllOk.bind (AllOk.any _) (fun stop _ => AllOk.ret (show
    ({ next := t, labels := part.labels, stop := stop } : StepOut).next.size = s.size from size))

theorem nodeSys_reachable_size (w : World) (stmts : List Stmt) :
    StateJob (nodeSys w stmts) (fun node => node.1.size = w.lay.length) := by
  apply Sys.Reach.induct
  · rintro node ⟨s, init, rfl⟩
    exact initState_size w s init
  · rintro old new _ hold ⟨_, r, ok, out, mem, rfl⟩
    exact (succOf_keeps_size w stmts old.1 r ok out mem).trans hold

theorem Expands.entryMapValue_reachable_domain {q q' : Project} {mk : MapKeys}
    (expands : Expands q mk q') {name : String} {keys : List Int} (hk : mk.lookup name = some keys)
    (here : name ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1)) (stmts : List Stmt)
    {lay : Layout} (actual : layoutOf q' = .ok lay) :
    StateJob (nodeSys ⟨q', lay⟩ stmts)
      (fun node => ∀ k, (entryMapValue q mk name keys node.1).dom k = true ↔ k ∈ keys) := by
  intro node reach
  apply expands.entryMapValue_domain hk here
  have same := Except.ok.inj (actual.symm.trans (expands.source_entry_layoutOf
    (mapKeys_lookup_member _ _ _ hk)))
  simpa [same] using nodeSys_reachable_size _ _ node reach

theorem Expands.entryMapValue_reachable_size {q q' : Project} {mk : MapKeys}
    (expands : Expands q mk q') {name : String} {keys : List Int} (hk : mk.lookup name = some keys)
    (here : name ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1)) (stmts : List Stmt)
    {lay : Layout} (actual : layoutOf q' = .ok lay) :
    StateJob (nodeSys ⟨q', lay⟩ stmts)
      (fun node => (entryMapValue q mk name keys node.1).size = MapValue.keyCount keys) := by
  intro node reach
  have hmem := expands.entryMapValue_reachable_domain hk here stmts actual node reach
  change MapValue.keyCount (keys.filter (entryMapValue q mk name keys node.1).dom) = _
  rw [List.filter_eq_self.mpr (fun k hk => (hmem k).mpr hk)]

end Talia.Ref
