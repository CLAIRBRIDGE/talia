import Talia.Ref.MapValue
import Talia.SymbolicContext

namespace Talia.FiniteKeys

open MapValue (Exact Covers SlotFact domainArray initialized insert replace MapEq MapEqOn
  MapRefines FixedDomain keyCount)

abbrev MapTerm (V : Type) := MapValue Int V

abbrev NestedMap (V : Type) := MapTerm (MapTerm V)

theorem domain_array_exact {K : Type} [DecidableEq K] (keys : List K) :
    Exact (domainArray keys) keys :=
  MapValue.domainArray_mem keys

theorem init_key_fact {P V E : Type} {paths : List P} {guard : P → Prop}
    {keys : List Int} {values : P → Int → V} {rest : P → E}
    {actions : List (SymbolicAction (MapTerm V × E))} {s : MapTerm V × E}
    (initial : (SymbolicProgram.mapInit paths guard keys values rest actions).system.toSys.init s) :
    StateKeyFact Prod.fst s keys := by
  obtain ⟨_, _, taken⟩ := initial
  rw [taken.2]
  exact domain_array_exact keys

theorem insert_value_keys {V : Type} {m : MapTerm V} {keys : List Int}
    (h : Exact m.dom keys) (key : Int) (v : V) :
    Exact (insert m key v).dom (key :: keys) := by
  intro k
  by_cases hk : k = key
  · simp [MapValue.insert, upd, hk]
  · simp [MapValue.insert, upd, hk, h k]

theorem insert_existing_value_keys {V : Type} {m : MapTerm V} {keys : List Int}
    (h : Exact m.dom keys) {key : Int} (hk : key ∈ keys) (v : V) :
    Exact (insert m key v).dom keys := by
  intro k
  rw [insert_value_keys h key v k, List.mem_cons]
  exact ⟨fun hm => hm.elim (fun e => e.symm ▸ hk) id, Or.inr⟩

theorem replace_value_keys {V : Type} {m : MapTerm V} {keys : List Int}
    (h : Exact m.dom keys) (key : Int) (v : V) : Exact (replace m key v).dom keys := h

section Writes

variable {P V E : Type} {id : Nat}
variable {guard : MapTerm V × E → Prop} {rest : MapTerm V × E → E}
variable {p : SymbolicProgram P (MapTerm V × E)} {s t : MapTerm V × E}

theorem insert_keys {keys : List Int} {key : MapTerm V × E → Int} {v : MapTerm V × E → V}
    (step : p.system.step s (SymbolicAction.mapWrite id guard (fun x => insert x.1 (key x) (v x)) rest) t)
    (h : StateKeyFact Prod.fst s keys) : StateKeyFact Prod.fst t (key s :: keys) := by
  unfold StateKeyFact
  rw [p.map_write_read step]
  exact insert_value_keys h (key s) (v s)

theorem insert_existing_keys {keys : List Int} {key : MapTerm V × E → Int} {v : MapTerm V × E → V}
    (step : p.system.step s (SymbolicAction.mapWrite id guard (fun x => insert x.1 (key x) (v x)) rest) t)
    (h : StateKeyFact Prod.fst s keys) (hk : key s ∈ keys) : StateKeyFact Prod.fst t keys := by
  unfold StateKeyFact
  rw [p.map_write_read step]
  exact insert_existing_value_keys h hk (v s)

theorem replace_keys {keys : List Int} {key : MapTerm V × E → Int} {v : MapTerm V × E → V}
    (step : p.system.step s (SymbolicAction.mapWrite id guard (fun x => replace x.1 (key x) (v x)) rest) t)
    (h : StateKeyFact Prod.fst s keys) : StateKeyFact Prod.fst t keys := by
  unfold StateKeyFact
  rw [p.map_write_read step]
  exact replace_value_keys h (key s) (v s)

end Writes

theorem select_row_keys {S V : Type} {read : S → NestedMap V} {s : S} {outer : List Int}
    {rows : Int → List Int} (h : StateKeyFact read s outer) (hr : StateRowFacts read s outer rows)
    {i : Int} (hi : (read s).dom i = true) : StateKeyFact (fun x => (read x).value i) s (rows i) :=
  hr i ((h i).mp hi)

theorem select_symbolic_cases {S V : Type} {read : S → NestedMap V} {s : S} {outer : List Int}
    {rows : Int → List Int} (h : StateKeyFact read s outer) (hr : StateRowFacts read s outer rows)
    (i : Int) :
    (read s).dom i = true ↔
      ∃ j ∈ outer, i = j ∧ StateKeyFact (fun x => (read x).value i) s (rows j) := by
  constructor
  · intro hi
    exact ⟨i, (h i).mp hi, rfl, select_row_keys h hr hi⟩
  · rintro ⟨j, hj, he, _⟩
    subst j
    exact (h i).mpr hj

theorem select_uniform_keys {S V : Type} {read : S → NestedMap V} {s : S} {outer keys : List Int}
    (h : StateKeyFact read s outer) (hr : StateRowFacts read s outer (fun _ => keys))
    {i : Int} (hi : (read s).dom i = true) : StateKeyFact (fun x => (read x).value i) s keys :=
  select_row_keys h hr hi

theorem replace_row_value_keys {V : Type} {m : NestedMap V} {outer : List Int}
    {rows : Int → List Int} {i : Int} {row : MapTerm V} {newKeys : List Int}
    (hr : ∀ j ∈ outer, Exact (m.value j).dom (rows j)) (hn : Exact row.dom newKeys) :
    ∀ j ∈ outer, Exact ((replace m i row).value j).dom (upd rows i newKeys j) := by
  intro j hj
  by_cases h : j = i
  · simpa [MapValue.replace, upd, h] using hn
  · simpa [MapValue.replace, upd, h] using hr j hj

theorem replace_row_keys {P V E : Type} {p : SymbolicProgram P (NestedMap V × E)}
    {s t : NestedMap V × E} {id : Nat} {guard : NestedMap V × E → Prop}
    {rest : NestedMap V × E → E} {outer : List Int} {rows : Int → List Int}
    {i : NestedMap V × E → Int} {row : NestedMap V × E → MapTerm V} {newKeys : List Int}
    (step : p.system.step s (SymbolicAction.mapWrite id guard (fun x => replace x.1 (i x) (row x)) rest) t)
    (hr : StateRowFacts Prod.fst s outer rows) (hn : Exact (row s).dom newKeys) :
    StateRowFacts Prod.fst t outer (upd rows (i s) newKeys) := by
  intro j hj
  dsimp only [StateKeyFact]
  rw [p.map_write_read step]
  exact replace_row_value_keys hr hn j hj

theorem ite_keys {S V : Type} (cond : S → Bool) {a b : S → MapTerm V} {s : S}
    {ka kb : List Int} (ha : StateKeyFact a s ka) (hb : StateKeyFact b s kb) :
    StateKeyFact (fun x => if cond x then a x else b x) s (if cond s then ka else kb) := by
  cases hc : cond s
  · simpa [StateKeyFact, hc] using hb
  · simpa [StateKeyFact, hc] using ha

theorem ite_same_keys {S V : Type} (cond : S → Bool) {a b : S → MapTerm V} {s : S}
    {keys : List Int} (ha : StateKeyFact a s keys) (hb : StateKeyFact b s keys) :
    StateKeyFact (fun x => if cond x then a x else b x) s keys := by
  simpa using ite_keys cond ha hb

theorem ite_union_covers {S V : Type} (cond : S → Bool) {a b : S → MapTerm V} {s : S}
    {ka kb : List Int} (ha : StateKeyFact a s ka) (hb : StateKeyFact b s kb) :
    Covers (if cond s then a s else b s).dom (ka ++ kb) := by
  intro k hk
  have hm := (ite_keys cond ha hb k).mp hk
  cases hc : cond s
  · exact List.mem_append_right _ (by simpa [hc] using hm)
  · exact List.mem_append_left _ (by simpa [hc] using hm)

theorem slots_predicate {K : Type} {dom : K → Bool} {slots : List (K × Bool)}
    (h : SlotFact dom slots) (p : K → Prop) :
    (∀ k, dom k = true → p k) ↔
      (∀ k ∈ slots, k.2 = true → p k.1) := by
  constructor
  · intro hp ⟨key, present⟩ inh active
    change present = true at active
    cases active
    exact hp key ((h key).mpr inh)
  · intro hp key active
    exact hp (key, true) ((h key).mp active) rfl

theorem insert_value_slots {V : Type} {m : MapTerm V} {slots : List (Int × Bool)}
    (h : SlotFact m.dom slots) (key : Int) (v : V) (active : Bool) :
    SlotFact (if active then insert m key v else m).dom ((key, active) :: slots) := by
  intro k
  cases active
  · simp [h k]
  · by_cases same : k = key
    · simp [MapValue.insert, upd, same]
    · simp [MapValue.insert, upd, same, h k]

theorem slots_insert {P V E : Type} {p : SymbolicProgram P (MapTerm V × E)}
    {s t : MapTerm V × E} {id : Nat} {guard : MapTerm V × E → Prop}
    {rest : MapTerm V × E → E} {slots : List (Int × Bool)}
    {key : MapTerm V × E → Int} {v : MapTerm V × E → V} {active : MapTerm V × E → Bool}
    (step : p.system.step s
      (SymbolicAction.mapWrite id guard (fun x => if active x then insert x.1 (key x) (v x) else x.1) rest) t)
    (h : StateSlotFact (fun x => x.1.dom) s slots) :
    StateSlotFact (fun x => x.1.dom) t ((key s, active s) :: slots) := by
  dsimp only [StateSlotFact]
  rw [p.map_write_read step]
  exact insert_value_slots h (key s) (v s) (active s)

theorem slots_split {K : Type} (c : Bool) {a b : K → Bool}
    {ak bk : List (K × Bool)} (ha : SlotFact a ak) (hb : SlotFact b bk) :
    SlotFact (if c then a else b)
      (ak.map (fun (k, active) => (k, c && active)) ++
       bk.map (fun (k, active) => (k, !c && active))) := by
  intro k
  cases c <;> simp [ha k, hb k, List.mem_map]

theorem slots_same_domain {K : Type} {a b : K → Bool} {slots : List (K × Bool)}
    (h : SlotFact a slots) (same : a = b) : SlotFact b slots := by
  simpa [← same] using h

private theorem init_common_fact {P S : Type} {M : Sys S}
    {paths : List P} {guard : P → Prop} {written : P → S} {fact : S → Prop}
    (covered : InitPathsCover M paths guard written)
    (common : ∀ p ∈ paths, fact (written p)) {s : S} (initial : M.init s) : fact s := by
  obtain ⟨p, member, taken⟩ := covered s initial
  rw [taken.2]
  exact common p member

theorem init_common_slots {P S K : Type} {M : Sys S}
    {paths : List P} {guard : P → Prop} {written : P → S}
    (covered : InitPathsCover M paths guard written) (domain : S → K → Bool)
    (slots : List (K × Bool)) (common : ∀ p ∈ paths, StateSlotFact domain (written p) slots)
    {s : S} (initial : M.init s) : StateSlotFact domain s slots :=
  init_common_fact (fact := fun x => StateSlotFact domain x slots) covered common initial

theorem init_common_keys {P S K V : Type} {M : Sys S}
    {paths : List P} {guard : P → Prop} {written : P → S}
    (covered : InitPathsCover M paths guard written) (read : S → MapValue K V)
    (keys : List K) (common : ∀ p ∈ paths, StateKeyFact read (written p) keys)
    {s : S} (initial : M.init s) : StateKeyFact read s keys :=
  init_common_fact (fact := fun x => StateKeyFact read x keys) covered common initial

theorem checked_error_context {P S Aux : Type} (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints retained errors : List (SymbolicValuation S Aux → Prop))
    (unsat : ¬ ∃ v, SymbolicContext p depth constraints retained v ∧ ∃ e ∈ errors, e v)
    (v : SymbolicValuation S Aux) :
    SymbolicContext p depth constraints retained v ↔
      SymbolicContext p depth constraints (retained ++ errors) v := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, fun e he bad => ?_⟩
    rcases List.mem_append.mp he with old | new
    · exact h.2.2 e old bad
    · exact unsat ⟨v, h, e, new, bad⟩
  · intro h
    exact ⟨h.1, h.2.1, fun e he => h.2.2 e (List.mem_append_left _ he)⟩

theorem empty_row_slots {V : Type} (values : Int → V) (i : Int) :
    SlotFact (((fun _ : Int => initialized [] values) i).dom) [] := by
  intro key
  simp [initialized, domainArray]

theorem slots_rebind {K T : Type} (dom : K → Bool) (terms : List T)
    (before after : T → K × Bool)
    (same : ∀ term ∈ terms, after term = before term)
    (h : SlotFact dom (terms.map before)) : SlotFact dom (terms.map after) := by
  rw [List.map_congr_left same]
  exact h

theorem slots_merge_duplicate {K : Type} (dom : K → Bool) (key : K)
    (a b : Bool) (slots : List (K × Bool)) :
    SlotFact dom ((key, a) :: (key, b) :: slots) ↔
      SlotFact dom ((key, a || b) :: slots) := by
  cases a <;> cases b <;> simp [SlotFact]

theorem slots_replace_row_value {V : Type} {m : NestedMap V} {labels : List Int}
    {rows : Int → List (Int × Bool)} {key : Int} {row : MapTerm V} {keys : List (Int × Bool)}
    (h : ∀ i ∈ labels, SlotFact (m.value i).dom (rows i)) (hk : SlotFact row.dom keys) :
    ∀ i ∈ labels, SlotFact ((replace m key row).value i).dom (upd rows key keys i) := by
  intro i hi
  by_cases same : i = key
  · simpa [MapValue.replace, upd, same] using hk
  · simpa [MapValue.replace, upd, same] using h i hi

theorem slots_replace_row {P V E : Type} {p : SymbolicProgram P (NestedMap V × E)}
    {s t : NestedMap V × E} {id : Nat} {guard : NestedMap V × E → Prop}
    {rest : NestedMap V × E → E} {labels : List Int} {rows : Int → List (Int × Bool)}
    {key : NestedMap V × E → Int} {row : NestedMap V × E → MapTerm V} {keys : List (Int × Bool)}
    (step : p.system.step s (SymbolicAction.mapWrite id guard (fun x => replace x.1 (key x) (row x)) rest) t)
    (h : ∀ i ∈ labels, StateSlotFact (fun x => (x.1.value i).dom) s (rows i))
    (hk : SlotFact (row s).dom keys) :
    ∀ i ∈ labels, StateSlotFact (fun x => (x.1.value i).dom) t (upd rows (key s) keys i) := by
  intro i hi
  dsimp only [StateSlotFact]
  rw [p.map_write_read step]
  exact slots_replace_row_value h hk i hi

theorem slots_grow_row_value {V : Type} (m : NestedMap V) (i key : Int) (value : V)
    (slots : List (Int × Bool)) (fixed : Bool) (h : SlotFact (m.value i).dom slots) :
    SlotFact ((if fixed then replace m i (insert (m.value i) key value)
      else insert m i (insert (m.value i) key value)).value i).dom ((key, true) :: slots) := by
  have grown := insert_value_slots h key value true
  cases fixed <;> simpa [MapValue.insert, MapValue.replace, upd] using grown

theorem slots_grow_row {P V E : Type} {p : SymbolicProgram P (NestedMap V × E)}
    {s t : NestedMap V × E} {id : Nat} {guard : NestedMap V × E → Prop}
    {rest : NestedMap V × E → E} (i key : NestedMap V × E → Int) (value : NestedMap V × E → V)
    (slots : List (Int × Bool)) (fixed : Bool)
    (step : p.system.step s (SymbolicAction.mapWrite id guard
      (fun x => if fixed then replace x.1 (i x) (insert (x.1.value (i x)) (key x) (value x))
        else insert x.1 (i x) (insert (x.1.value (i x)) (key x) (value x))) rest) t)
    (h : StateSlotFact (fun x => (x.1.value (i s)).dom) s slots) :
    StateSlotFact (fun x => (x.1.value (i s)).dom) t ((key s, true) :: slots) := by
  dsimp only [StateSlotFact]
  rw [p.map_write_read step]
  exact slots_grow_row_value s.1 (i s) (key s) (value s) slots fixed h

theorem map_eq_on {K V : Type} (cmp : V → V → Prop) {a b : MapValue K V}
    {keys : List K} (h : Exact a.dom keys) : MapEq cmp a b ↔ MapEqOn cmp a b keys := by
  exact ⟨fun ⟨hd, hv⟩ => ⟨hd, fun k hk => hv k ((h k).mpr hk)⟩,
    fun ⟨hd, hv⟩ => ⟨hd, fun k hk => hv k ((h k).mp hk)⟩⟩

theorem map_eq_both {V : Type} (cmp : V → V → Prop) {a b : MapTerm V}
    {ka kb : List Int} (ha : Exact a.dom ka) (hb : Exact b.dom kb) :
    MapEq cmp a b ↔ MapEqOn cmp a b ka ∧ MapEqOn cmp a b kb := by
  have hright : MapEq cmp a b ↔ MapEqOn cmp a b kb := by
    constructor
    · intro ⟨hd, hv⟩
      exact ⟨hd, fun k hk => hv k (hd ▸ (hb k).mpr hk)⟩
    · intro ⟨hd, hv⟩
      exact ⟨hd, fun k hk => hv k ((hb k).mp (hd ▸ hk))⟩
  exact ⟨fun h => ⟨(map_eq_on cmp ha).mp h, hright.mp h⟩,
    fun h => (map_eq_on cmp ha).mpr h.1⟩

theorem nested_map_eq_on {S V : Type} (cmp : V → V → Prop) {a b : S → NestedMap V} {s : S}
    {outer : List Int} {rows : Int → List Int}
    (ha : StateKeyFact a s outer) (hr : StateRowFacts a s outer rows) :
    MapEq (MapEq cmp) (a s) (b s) ↔
      (a s).dom = (b s).dom ∧ ∀ i ∈ outer, MapEqOn cmp ((a s).value i) ((b s).value i) (rows i) := by
  rw [map_eq_on (MapEq cmp) ha]
  exact ⟨fun ⟨hd, hv⟩ => ⟨hd, fun i hi => (map_eq_on cmp (hr i hi)).mp (hv i hi)⟩,
    fun ⟨hd, hv⟩ => ⟨hd, fun i hi => (map_eq_on cmp (hr i hi)).mpr (hv i hi)⟩⟩

theorem guarded_on_cover {K : Type} {dom : K → Bool} {keys : List K}
    (cover : Covers dom keys) (p : K → Prop) :
    (∀ k, dom k = true → p k) ↔ ∀ k ∈ keys, dom k = true → p k :=
  ⟨fun h k _ => h k, fun h k hk => h k (cover k hk) hk⟩

theorem guarded_map_eq_on_cover {V : Type} (cmp : V → V → Prop) {a b : MapTerm V}
    {keys : List Int} (cover : Covers a.dom keys) :
    MapEq cmp a b ↔
      a.dom = b.dom ∧ ∀ k ∈ keys, a.dom k = true → cmp (a.value k) (b.value k) := by
  unfold MapEq
  rw [guarded_on_cover cover]

private theorem unguarded_on_exact {K : Type} {dom : K → Bool} {keys : List K}
    (exactKeys : Exact dom keys) (p : K → Prop) :
    (∀ k, dom k = true → p k) ↔ ∀ k ∈ keys, p k :=
  ⟨fun h k hk => h k ((exactKeys k).mpr hk),
    fun h k hk => h k ((exactKeys k).mp hk)⟩

theorem map_refinement_on {K V : Type} {m : MapValue K V} {keys : List K} (h : Exact m.dom keys)
    (keyOk : K → Prop) (valueOk : V → Prop) (sizeCheck : Prop) :
    MapRefines m keyOk valueOk sizeCheck ↔
      (0 ≤ m.size ∧ (∀ k ∈ keys, keyOk k ∧ valueOk (m.value k))) ∧ sizeCheck := by
  unfold MapRefines
  rw [unguarded_on_exact h]

theorem set_refinement_on {K : Type} {dom : K → Bool} {keys : List K}
    (h : Exact dom keys) (elementOk : K → Prop) :
    setRefines dom elementOk ↔ ∀ k ∈ keys, elementOk k :=
  unguarded_on_exact h elementOk

section Jobs

variable {S : Type} {M : Sys S} {full finite : S → Prop}

theorem state_job_on (same : ∀ s, M.Reach s → (full s ↔ finite s)) :
    StateJob M full ↔ StateJob M finite :=
  ⟨fun h s hs => (same s hs).mp (h s hs), fun h s hs => (same s hs).mpr (h s hs)⟩

theorem reach_job_on (same : ∀ s, M.Reach s → (full s ↔ finite s)) :
    ReachJob M full ↔ ReachJob M finite :=
  ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, (same s hs).mp h⟩,
   fun ⟨s, hs, h⟩ => ⟨s, hs, (same s hs).mpr h⟩⟩

theorem temporal_job_on (same : ∀ s, M.Reach s → (full s ↔ finite s))
    (fair : (Nat → S) → Prop) (goal : (Nat → Prop) → Prop) :
    TemporalJob M fair (fun σ => goal (fun i => full (σ i))) ↔
    TemporalJob M fair (fun σ => goal (fun i => finite (σ i))) := by
  have onRun : ∀ σ, M.Run σ → (fun i => full (σ i)) = (fun i => finite (σ i)) :=
    fun σ run => funext fun i => propext (same (σ i) (run.reach i))
  constructor <;> intro h σ run hf
  · rw [← onRun σ run]
    exact h σ run hf
  · rw [onRun σ run]
    exact h σ run hf

theorem fairness_job_on (same : ∀ s, M.Reach s → (full s ↔ finite s))
    (taken : S → S → Prop) (goal : (Nat → S) → Prop) :
    (TemporalJob M (WF full taken) goal ↔ TemporalJob M (WF finite taken) goal) ∧
    (TemporalJob M (SF full taken) goal ↔ TemporalJob M (SF finite taken) goal) := by
  have onRun : ∀ σ, M.Run σ → (fun i => full (σ i)) = (fun i => finite (σ i)) :=
    fun σ run => funext fun i => propext (same (σ i) (run.reach i))
  constructor <;> constructor <;> intro h σ run hf <;> apply h σ run
  · rwa [WF, onRun σ run]
  · rwa [WF, ← onRun σ run]
  · rwa [SF, onRun σ run]
  · rwa [SF, ← onRun σ run]

end Jobs

theorem key_fact_on_reach {P S K V : Type} {M : Sys S}
    {paths : List P} {guard : P → Prop} {written : P → S}
    (covered : InitPathsCover M paths guard written) (read : S → MapValue K V)
    (keys : List K) (common : ∀ p ∈ paths, StateKeyFact read (written p) keys)
    (keep : ∀ s t, M.Reach s → StateKeyFact read s keys → M.step s t → StateKeyFact read t keys) :
    StateJob M (fun s => StateKeyFact read s keys) :=
  Sys.Reach.induct (fun _ => init_common_keys covered read keys common) keep

theorem map_eq_jobs {S K V : Type} {M : Sys S} (a b : S → MapValue K V)
    (keys : List K) (cmp : V → V → Prop)
    (fact : StateJob M (fun s => StateKeyFact a s keys))
    (fair : (Nat → S) → Prop) (goal : (Nat → Prop) → Prop) :
    (StateJob M (fun s => MapEq cmp (a s) (b s)) ↔
      StateJob M (fun s => MapEqOn cmp (a s) (b s) keys)) ∧
    (ReachJob M (fun s => MapEq cmp (a s) (b s)) ↔
      ReachJob M (fun s => MapEqOn cmp (a s) (b s) keys)) ∧
    (TemporalJob M fair (fun σ => goal (fun i => MapEq cmp (a (σ i)) (b (σ i)))) ↔
      TemporalJob M fair (fun σ => goal (fun i => MapEqOn cmp (a (σ i)) (b (σ i)) keys))) := by
  have same s hs := map_eq_on cmp (b := b s) (fact s hs)
  exact ⟨state_job_on same, reach_job_on same, temporal_job_on same fair goal⟩

theorem initial_map_eq_jobs {P S K V : Type} {M : Sys S}
    {paths : List P} {guard : P → Prop} {written : P → S}
    (covered : InitPathsCover M paths guard written) (a b : S → MapValue K V)
    (keys : List K) (common : ∀ p ∈ paths, StateKeyFact a (written p) keys)
    (keep : ∀ s t, M.Reach s → StateKeyFact a s keys → M.step s t → StateKeyFact a t keys)
    (cmp : V → V → Prop) (fair : (Nat → S) → Prop) (goal : (Nat → Prop) → Prop) :
    (StateJob M (fun s => MapEq cmp (a s) (b s)) ↔
      StateJob M (fun s => MapEqOn cmp (a s) (b s) keys)) ∧
    (ReachJob M (fun s => MapEq cmp (a s) (b s)) ↔
      ReachJob M (fun s => MapEqOn cmp (a s) (b s) keys)) ∧
    (TemporalJob M fair (fun σ => goal (fun i => MapEq cmp (a (σ i)) (b (σ i)))) ↔
      TemporalJob M fair (fun σ => goal (fun i => MapEqOn cmp (a (σ i)) (b (σ i)) keys))) :=
  map_eq_jobs a b keys cmp (key_fact_on_reach covered a keys common keep) fair goal

theorem nested_map_eq_state_job {S V : Type} {M : Sys S} (a b : S → NestedMap V)
    (outer : S → List Int) (rows : S → Int → List Int) (cmp : V → V → Prop)
    (keys : StateJob M (fun s => StateKeyFact a s (outer s) ∧ StateRowFacts a s (outer s) (rows s))) :
    StateJob M (fun s => MapEq (MapEq cmp) (a s) (b s)) ↔
    StateJob M (fun s => (a s).dom = (b s).dom ∧
      ∀ i ∈ outer s, MapEqOn cmp ((a s).value i) ((b s).value i) (rows s i)) :=
  state_job_on (fun s hs => nested_map_eq_on cmp (keys s hs).1 (keys s hs).2)

theorem map_eq_step_job {S K V : Type} {M : Sys S} (read : S → MapValue K V)
    (keys : S → List K) (cmp : V → V → Prop)
    (fact : StateJob M (fun s => StateKeyFact read s (keys s))) :
    StepJob M (fun s t => MapEq cmp (read s) (read t)) ↔
    StepJob M (fun s t => MapEqOn cmp (read s) (read t) (keys s)) := by
  constructor <;> intro h s t hs hstep hchange
  · exact (map_eq_on cmp (fact s hs)).mp (h s t hs hstep hchange)
  · exact (map_eq_on cmp (fact s hs)).mpr (h s t hs hstep hchange)

theorem map_eq_fairness_jobs {S K V : Type} {M : Sys S} (a b : S → MapValue K V)
    (keys : List K) (cmp : V → V → Prop)
    (fact : StateJob M (fun s => StateKeyFact a s keys))
    (taken : S → S → Prop) (goal : (Nat → S) → Prop) :
    (TemporalJob M (WF (fun s => MapEq cmp (a s) (b s)) taken) goal ↔
      TemporalJob M (WF (fun s => MapEqOn cmp (a s) (b s) keys) taken) goal) ∧
    (TemporalJob M (SF (fun s => MapEq cmp (a s) (b s)) taken) goal ↔
      TemporalJob M (SF (fun s => MapEqOn cmp (a s) (b s) keys) taken) goal) :=
  fairness_job_on (fun s hs => map_eq_on cmp (fact s hs)) taken goal

theorem map_refinement_state_job {S K V : Type} {M : Sys S} (read : S → MapValue K V)
    (keys : S → List K) (fact : StateJob M (fun s => StateKeyFact read s (keys s)))
    (keyOk : K → Prop) (valueOk : V → Prop) (sizeCheck : S → Prop) :
    StateJob M (fun s => MapRefines (read s) keyOk valueOk (sizeCheck s)) ↔
    StateJob M (fun s => (0 ≤ (read s).size ∧ ∀ k ∈ keys s, keyOk k ∧ valueOk ((read s).value k))
      ∧ sizeCheck s) :=
  state_job_on (fun s hs => map_refinement_on (fact s hs) keyOk valueOk (sizeCheck s))

theorem set_refinement_state_job {S K : Type} {M : Sys S} (dom : S → K → Bool)
    (keys : S → List K) (fact : StateJob M (fun s => Exact (dom s) (keys s)))
    (elementOk : K → Prop) :
    StateJob M (fun s => setRefines (dom s) elementOk) ↔
    StateJob M (fun s => ∀ k ∈ keys s, elementOk k) :=
  state_job_on (fun s hs => set_refinement_on (fact s hs) elementOk)

theorem initial_slot_error_query {P S K Aux : Type} (p : Aux → SymbolicProgram P S)
    (dom : S → K → Bool) (slots : SymbolicValuation S Aux → List (K × Bool))
    (common : ∀ v branch, branch ∈ (p v.auxiliary).paths →
      StateSlotFact dom ((p v.auxiliary).written branch) (slots v))
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    (ok : SymbolicValuation S Aux → K → Prop) :
    (∃ v, SymbolicContext p 0 constraints retained v ∧
      ¬ (∀ k, dom (v.state 0) k = true → ok v k)) ↔
    (∃ v, SymbolicContext p 0 constraints retained v ∧
      ¬ (∀ k ∈ slots v, k.2 = true → ok v k.1)) := by
  have same : ∀ v, SymbolicContext p 0 constraints retained v →
      ((∀ k, dom (v.state 0) k = true → ok v k) ↔ ∀ k ∈ slots v, k.2 = true → ok v k.1) :=
    fun v hv => slots_predicate
      (init_common_slots (p v.auxiliary).init_cover dom (slots v) (common v) hv.1.1) (ok v)
  exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, fun hf => h ((same v hv).mpr hf)⟩,
    fun ⟨v, hv, h⟩ => ⟨v, hv, fun hp => h ((same v hv).mp hp)⟩⟩

theorem domain_array_decide {K : Type} [DecidableEq K] (keys : List K) (k : K) :
    domainArray keys k = decide (k ∈ keys) := by
  have h := MapValue.domainArray_mem keys k
  by_cases hk : k ∈ keys
  · simpa [hk] using h.mpr hk
  · cases hd : domainArray keys k
    · simp [hk]
    · exact (hk (h.mp hd)).elim

theorem fixed_domain_array {K V : Type} [DecidableEq K] (m : MapValue K V) (keys : List K) :
    FixedDomain m keys ↔ m.dom = domainArray keys ∧ m.size = keyCount keys := by
  constructor
  · intro ⟨_, h, hs⟩
    exact ⟨funext fun k => (h k).trans (domain_array_decide keys k).symm, hs⟩
  · intro ⟨hd, hs⟩
    rw [FixedDomain, hd]
    exact ⟨fun k hk => (MapValue.domainArray_mem keys k).mpr hk, domain_array_decide keys, hs⟩

theorem fixed_domain_array_error {V : Type} (m : MapTerm V) (keys : List Int)
    (active : Prop) :
    (active ∧ ¬ FixedDomain m keys) ↔
      (active ∧ ¬ (m.dom = domainArray keys ∧ m.size = Int.ofNat keys.eraseDups.length)) := by
  rw [fixed_domain_array m keys, MapValue.int_keyCount]

def rangeMembers (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map (fun i : Nat => lo + (i : Int))

theorem range_members_mem (lo hi k : Int) : k ∈ rangeMembers lo hi ↔ lo ≤ k ∧ k ≤ hi := by
  unfold rangeMembers
  constructor
  · intro h
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi'
    omega
  · intro ⟨l, h⟩
    refine List.mem_map.mpr ⟨(k - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

def restrictArray {K : Type} [DecidableEq K] (dom : K → Bool) (members : List K) : K → Bool :=
  members.foldl (fun a m => upd a m (dom m)) (fun _ => false)

theorem restrict_array_apply {K : Type} [DecidableEq K] (dom : K → Bool) (members : List K) (k : K) :
    restrictArray dom members k = if k ∈ members then dom k else false := by
  unfold restrictArray
  have step : ∀ (ms : List K) (a : K → Bool),
      ms.foldl (fun a m => upd a m (dom m)) a k = if k ∈ ms then dom k else a k := by
    intro ms
    induction ms with
    | nil => intro a; simp
    | cons m ms ih =>
      intro a
      rw [List.foldl_cons, ih]
      by_cases hk : k ∈ ms
      · simp [hk]
      · by_cases e : k = m
        · subst e; simp [upd]
        · simp [hk, e, upd]
  rw [step]

theorem restrict_array_cover {K : Type} [DecidableEq K] (dom : K → Bool) (members : List K) :
    dom = restrictArray dom members ↔ Covers dom members := by
  constructor
  · intro h k hk
    have := congrFun h k
    rw [restrict_array_apply] at this
    by_cases m : k ∈ members
    · exact m
    · rw [if_neg m] at this
      rw [hk] at this
      cases this
  · intro cover
    funext k
    rw [restrict_array_apply]
    by_cases m : k ∈ members
    · rw [if_pos m]
    · rw [if_neg m]
      cases hk : dom k
      · rfl
      · exact absurd (cover k hk) m

theorem range_refinement_written (dom : Int → Bool) (lo hi : Int) (p : Int → Prop) :
    (∀ b, dom b = true → (lo ≤ b ∧ b ≤ hi) ∧ p b) ↔
      dom = restrictArray dom (rangeMembers lo hi) ∧
        ∀ m ∈ rangeMembers lo hi, dom m = true → (lo ≤ m ∧ m ≤ hi) ∧ p m := by
  constructor
  · intro h
    refine ⟨(restrict_array_cover dom _).mpr fun k hk => (range_members_mem lo hi k).mpr (h k hk).1,
      fun m _ hm => h m hm⟩
  · rintro ⟨eq, body⟩
    exact (guarded_on_cover ((restrict_array_cover dom _).mp eq) _).mpr body

theorem range_refinement_map {V : Type} (m : MapTerm V) (lo hi : Int) (p : Int → V → Prop) :
    (∀ b, m.dom b = true → (lo ≤ b ∧ b ≤ hi) ∧ p b (m.value b)) ↔
      m.dom = restrictArray m.dom (rangeMembers lo hi) ∧
        ∀ k ∈ rangeMembers lo hi, m.dom k = true → (lo ≤ k ∧ k ≤ hi) ∧ p k (m.value k) :=
  range_refinement_written m.dom lo hi (fun b => p b (m.value b))

section RefJobs

variable {q q' : Ref.Project} {declarations : Ref.MapKeys} {name : String} {keys : List Int}
variable {lay : Ref.Layout} {stmts : List Ref.Stmt}

private theorem reachable_fixed_domain_array (expands : Ref.Expands q declarations q')
    (layout : Ref.layoutOf q' = .ok lay) (declared : declarations.lookup name = some keys)
    (entry : name ∈ ((Ref.closure q q.entry).flatMap (·.maps)).map (·.1)) :
    StateJob (Ref.nodeSys ⟨q', lay⟩ stmts) (fun node =>
      let value := Ref.entryMapValue q declarations name keys node.1
      value.dom = domainArray keys ∧ value.size = keyCount keys) := by
  intro node reachable
  have present := expands.entryMapValue_reachable_domain declared entry stmts layout node reachable
  refine ⟨funext fun k => Bool.eq_iff_iff.mpr ((present k).trans (MapValue.domainArray_mem keys k).symm),
    expands.entryMapValue_reachable_size declared entry stmts layout node reachable⟩

theorem fixed_domain_state_job (expands : Ref.Expands q declarations q')
    (layout : Ref.layoutOf q' = .ok lay) (steps : Ref.stepBlock q' = .ok stmts)
    (declared : declarations.lookup name = some keys)
    (entry : name ∈ ((Ref.closure q q.entry).flatMap (·.maps)).map (·.1)) :
    let system := Ref.nodeSys ⟨q', lay⟩ ((Ref.stepBlock q').toOption.getD [])
    StateJob system (fun node => FixedDomain (Ref.entryMapValue q declarations name keys node.1) keys) ↔
    StateJob system (fun node =>
      let value := Ref.entryMapValue q declarations name keys node.1
      value.dom = domainArray keys ∧ value.size = Int.ofNat keys.eraseDups.length) := by
  simp only [steps, Except.toOption, Option.getD_some]
  have finite := reachable_fixed_domain_array (stmts := stmts) expands layout declared entry
  constructor
  · intro _ node reachable
    obtain ⟨dom, size⟩ := finite node reachable
    exact ⟨dom, size.trans (MapValue.int_keyCount keys)⟩
  · intro _ node reachable
    exact (fixed_domain_array _ keys).mpr (finite node reachable)

theorem fixed_domain_error_job (expands : Ref.Expands q declarations q')
    (layout : Ref.layoutOf q' = .ok lay) (steps : Ref.stepBlock q' = .ok stmts)
    (declared : declarations.lookup name = some keys)
    (entry : name ∈ ((Ref.closure q q.entry).flatMap (·.maps)).map (·.1)) (active : Ref.Node → Prop) :
    let system := Ref.nodeSys ⟨q', lay⟩ ((Ref.stepBlock q').toOption.getD [])
    ReachJob system (fun node =>
      active node ∧ ¬ FixedDomain (Ref.entryMapValue q declarations name keys node.1) keys) ↔
    ReachJob system (fun node =>
      let value := Ref.entryMapValue q declarations name keys node.1
      active node ∧ ¬ (value.dom = domainArray keys ∧ value.size = Int.ofNat keys.eraseDups.length)) := by
  simp only [steps, Except.toOption, Option.getD_some]
  apply reach_job_on
  intro node reachable
  have finite := reachable_fixed_domain_array expands layout declared entry node reachable
  have full := (fixed_domain_array _ keys).mpr finite
  have counted := finite.2.trans (MapValue.int_keyCount keys)
  exact ⟨fun h => (h.2 full).elim, fun h => (h.2 ⟨finite.1, counted⟩).elim⟩

end RefJobs

theorem upper_bound_not_enough :
    ∃ (a b : MapTerm Int) (keys : List Int),
      Covers a.dom keys ∧ Covers b.dom keys ∧
        MapEq Eq a b ∧ ¬ MapEqOn Eq a b keys := by
  let a : MapTerm Int := initialized [0] (fun _ => 0)
  let b : MapTerm Int := initialized [0] (fun k => if k = 1 then 1 else 0)
  have cover : Covers a.dom [0, 1] := by
    intro k hk
    have hm := (MapValue.domainArray_mem [0] k).mp hk
    have he : k = 0 := by simpa using hm
    simp [he]
  refine ⟨a, b, [0, 1], cover, cover, ⟨rfl, ?_⟩, ?_⟩
  · intro k hk
    have he : k = 0 := by simpa using (MapValue.domainArray_mem [0] k).mp hk
    subst k
    decide
  · intro h
    have bad := h.2 1 (by simp)
    exact (by decide : ¬ (0 : Int) = 1) bad

theorem ite_union_not_exact :
    ¬ Exact (if true then initialized [0] (fun _ => (0 : Int))
             else initialized [1] (fun _ => 0)).dom (([0] : List Int) ++ [1]) := by
  intro h
  have bad := (h 1).mpr (by simp)
  exact (by decide : ¬ domainArray [0] 1 = true) bad

theorem initial_guard_not_enough :
    ∃ (M : Sys Bool) (s : Bool) (paths : List Unit) (guard : Unit → Prop) (written : Unit → Bool),
      M.init s ∧ (∀ x, M.init x → ∃ p ∈ paths, guard p) ∧
      (∀ p ∈ paths, StateSlotFact (fun (x : Bool) (_ : Unit) => x) (written p) [((), true)]) ∧
      ¬ StateSlotFact (fun (x : Bool) (_ : Unit) => x) s [((), true)] := by
  refine ⟨⟨fun s => s = false, fun _ _ => False⟩, false, [()], fun _ => True, fun _ => true,
    rfl, fun _ _ => ⟨(), by simp, trivial⟩, ?_, ?_⟩
  · intro _ _ k
    cases k
    simp
  · intro h
    exact Bool.noConfusion ((h ()).mpr (by simp))

end Talia.FiniteKeys
