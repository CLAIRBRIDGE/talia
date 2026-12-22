import Talia.ContextDefinitions
import Talia.ContextPlaces

namespace Talia
namespace EncoderSimplifications

def RangeFits {V : Type} (fits : Bool) (inRange : V → Prop) (value : V) : Prop :=
  fits = true ↔ inRange value

section ClosedRange

variable {X V : Type} {value : V} {inRange : V → Prop} {fits : Bool}

theorem closed_range_site_iff {scope : X → Prop} {valueAt : X → V} (agrees : RangeFits fits inRange value)
    (closed : ClosedOn scope valueAt value) (active : X → Prop) {x : X} (hx : scope x) :
    (active x ∧ ¬ inRange (valueAt x)) ↔ (active x ∧ fits = false) := by
  rw [closed x hx, ← (show fits = true ↔ inRange value from agrees)]
  cases fits <;> simp

private theorem range_query_on {context : X → Prop} {valueAt : X → V}
    (agrees : RangeFits fits inRange value) (closed : ClosedOn context valueAt value) (active : X → Prop) :
    (∃ x, context x ∧ active x ∧ ¬ inRange (valueAt x)) ↔ (∃ x, context x ∧ active x) ∧ fits = false := by
  constructor
  · rintro ⟨x, h, site⟩
    obtain ⟨enabled, bad⟩ := (closed_range_site_iff agrees closed active h).mp site
    exact ⟨⟨x, h, enabled⟩, bad⟩
  · rintro ⟨⟨x, h, enabled⟩, bad⟩
    exact ⟨x, h, (closed_range_site_iff agrees closed active h).mpr ⟨enabled, bad⟩⟩

variable {P S Aux : Type}

theorem closed_range_query_iff (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints retained : List (SymbolicValuation S Aux → Prop)) {valueAt : SymbolicValuation S Aux → V}
    (agrees : RangeFits fits inRange value)
    (closed : ClosedOn (SymbolicContext p depth constraints retained) valueAt value)
    (active : SymbolicValuation S Aux → Prop) :
    (∃ v, SymbolicContext p depth constraints retained v ∧ active v ∧ ¬ inRange (valueAt v)) ↔
      (∃ v, SymbolicContext p depth constraints retained v ∧ active v) ∧ fits = false :=
  range_query_on agrees closed active

theorem closed_range_preserves {p : Aux → SymbolicProgram P S} {depth : Nat}
    {valueAt : SymbolicValuation S Aux → V} (agrees : RangeFits fits inRange value)
    (closed : ClosedOn (SymbolicValuation.OnPath p depth) valueAt value)
    (active : SymbolicValuation S Aux → Prop) :
    BoundedRewrite p depth (fun v => active v ∧ ¬ inRange (valueAt v)) (fun v => active v ∧ fits = false) :=
  bounded_rewrite fun _ h => closed_range_site_iff agrees closed active h

theorem closed_range_jobs {M : Sys S} {valueAt : S → V} (agrees : RangeFits fits inRange value)
    (closed : ClosedOn M.Reach valueAt value) (active : S → Prop) :
    JobRewrite M (fun s => active s ∧ ¬ inRange (valueAt s)) (fun s => active s ∧ fits = false) :=
  job_rewrite fun _ h => closed_range_site_iff agrees closed active h

theorem drop_valid_range_site (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    {valueAt : SymbolicValuation S Aux → V} (agrees : RangeFits fits inRange value)
    (closed : ClosedOn (SymbolicValuation.OnPath p depth) valueAt value)
    (active : SymbolicValuation S Aux → Prop) (valid : fits = true) (v : SymbolicValuation S Aux) :
    SymbolicContext p depth constraints ((fun w => active w ∧ ¬ inRange (valueAt w)) :: retained) v ↔
      SymbolicContext p depth constraints retained v := by
  constructor
  · exact fun h => ⟨h.1, h.2.1, fun e he => h.2.2 e (List.mem_cons_of_mem _ he)⟩
  · refine fun h => ⟨h.1, h.2.1, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · intro bad
      have noError := (closed_range_site_iff agrees closed active h.1).mp bad
      exact Bool.noConfusion (valid.symm.trans noError.2)
    · exact h.2.2 e he

theorem defined_range_error_iff {Free Env : Type} (defs : ContextDefinitions Env)
    (agrees : RangeFits fits inRange value) (active : Free → Env → Prop) (read : Free × Env → V)
    (defined : ClosedOn (fun _ => True) (fun free => read (free, defs.value)) value) :
    (∃ free env, defs.Equations env ∧ active free env ∧ ¬ inRange (read (free, env))) ↔
      (∃ free, active free defs.value) ∧ fits = false := by
  rw [defs.range_error_iff active (fun free env => inRange (read (free, env)))]
  simpa only [true_and] using
    range_query_on (context := fun _ => True) agrees defined (fun free => active free defs.value)

end ClosedRange

theorem free_range_can_change_answer :
    ∃ (valueAt : Bool → Bool) (inRange : Bool → Prop) (fits : Bool),
      RangeFits fits inRange false ∧ ¬ ClosedOn (fun _ => True) valueAt false ∧
      ¬ ∀ x, (True ∧ ¬ inRange (valueAt x)) ↔ (True ∧ fits = false) := by
  refine ⟨id, fun b => b = false, true, ⟨fun _ => rfl, fun _ => rfl⟩,
    fun h => Bool.noConfusion (h true trivial), fun h => ?_⟩
  have bad := (h true).mp ⟨trivial, Bool.noConfusion⟩
  exact Bool.noConfusion bad.2

section Members

variable {K : Type} {dom : K → Bool} {members : List K} (body : K → Prop)

theorem forall_members_iff (exactMembers : MapValue.Exact dom members) :
    setRefines dom body ↔ ∀ k ∈ members, body k :=
  FiniteKeys.set_refinement_on exactMembers body

theorem exists_members_iff (exactMembers : MapValue.Exact dom members) :
    (∃ k, dom k = true ∧ body k) ↔ ∃ k ∈ members, body k :=
  ⟨fun ⟨k, hk, h⟩ => ⟨k, (exactMembers k).mp hk, h⟩,
    fun ⟨k, hk, h⟩ => ⟨k, (exactMembers k).mpr hk, h⟩⟩

theorem member_error_iff (exactMembers : MapValue.Exact dom members) (active : Prop) :
    (active ∧ ∃ k, dom k = true ∧ body k) ↔ active ∧ ∃ k ∈ members, body k :=
  and_congr Iff.rfl (exists_members_iff body exactMembers)

theorem forall_cover_iff (cover : MapValue.Covers dom members) :
    setRefines dom body ↔ ∀ k ∈ members, dom k = true → body k :=
  FiniteKeys.guarded_on_cover cover body

theorem exists_cover_iff (cover : MapValue.Covers dom members) :
    (∃ k, dom k = true ∧ body k) ↔ ∃ k ∈ members, dom k = true ∧ body k :=
  ⟨fun ⟨k, hk, h⟩ => ⟨k, cover k hk, hk, h⟩, fun ⟨k, _, hk, h⟩ => ⟨k, hk, h⟩⟩

theorem forall_list_iff_conjunction (items : List K) :
    (∀ k ∈ items, body k) ↔ items.foldr (fun k rest => body k ∧ rest) True := by
  induction items with
  | nil => simp
  | cons k items ih => simp only [List.forall_mem_cons, List.foldr_cons, ih]

theorem exists_list_iff_disjunction (items : List K) :
    (∃ k ∈ items, body k) ↔ items.foldr (fun k rest => body k ∨ rest) False := by
  induction items with
  | nil => simp
  | cons k items ih =>
    rw [List.foldr_cons, ← ih]
    constructor
    · rintro ⟨x, hx, h⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, h⟩
    · rintro (h | ⟨x, hx, h⟩)
      · exact ⟨k, List.mem_cons_self, h⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

def ItemsGuard {K : Type} (dom : K → Bool) (items : List K) (guard : K → Prop) : Prop :=
  MapValue.Covers dom items ∧ ∀ k ∈ items, guard k ↔ dom k = true

theorem exact_items_guard (exactMembers : MapValue.Exact dom members) :
    ItemsGuard dom members (fun _ => True) :=
  ⟨fun k hk => (exactMembers k).mp hk, fun k hk => ⟨fun _ => (exactMembers k).mpr hk, fun _ => trivial⟩⟩

theorem cover_items_guard (cover : MapValue.Covers dom members) :
    ItemsGuard dom members (fun k => dom k = true) :=
  ⟨cover, fun _ _ => Iff.rfl⟩

theorem written_forall_iff {guard : K → Prop} (h : ItemsGuard dom members guard) :
    setRefines dom body ↔ ∀ k ∈ members, guard k → body k := by
  rw [forall_cover_iff body h.1]
  exact ⟨fun f k hk g => f k hk ((h.2 k hk).mp g), fun f k hk d => f k hk ((h.2 k hk).mpr d)⟩

theorem written_exists_iff {guard : K → Prop} (h : ItemsGuard dom members guard) :
    (∃ k, dom k = true ∧ body k) ↔ ∃ k ∈ members, guard k ∧ body k := by
  rw [exists_cover_iff body h.1]
  exact ⟨fun ⟨k, hk, d, b⟩ => ⟨k, hk, (h.2 k hk).mpr d, b⟩,
    fun ⟨k, hk, g, b⟩ => ⟨k, hk, (h.2 k hk).mp g, b⟩⟩

theorem nested_members_iff {A : Type} {outer : A → Bool} {outerItems : List A}
    {innerDomain : A → K → Bool} (innerItems : A → List K)
    (outerExact : MapValue.Exact outer outerItems)
    (innerExact : ∀ x ∈ outerItems, MapValue.Exact (innerDomain x) (innerItems x))
    (test : A → K → Prop) :
    (setRefines outer fun x => setRefines (innerDomain x) (test x)) ↔
      ∀ x ∈ outerItems, ∀ k ∈ innerItems x, test x k := by
  rw [forall_members_iff _ outerExact]
  exact ⟨fun h x hx => (forall_members_iff _ (innerExact x hx)).mp (h x hx),
    fun h x hx => (forall_members_iff _ (innerExact x hx)).mpr (h x hx)⟩

theorem nested_exists_iff {A : Type} {outer : A → Bool} {outerItems : List A}
    {innerDomain : A → K → Bool} (innerItems : A → List K)
    (outerExact : MapValue.Exact outer outerItems)
    (innerExact : ∀ x ∈ outerItems, MapValue.Exact (innerDomain x) (innerItems x))
    (test : A → K → Prop) :
    (∃ x, outer x = true ∧ ∃ k, innerDomain x k = true ∧ test x k) ↔
      ∃ x ∈ outerItems, ∃ k ∈ innerItems x, test x k := by
  rw [exists_members_iff _ outerExact]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (exists_members_iff _ (innerExact x hx)).mp h⟩,
    fun ⟨x, hx, h⟩ => ⟨x, hx, (exists_members_iff _ (innerExact x hx)).mpr h⟩⟩

theorem guarded_nest_forall_iff {A : Type} {outer : A → Bool} {outerItems : List A}
    {outerGuard : A → Prop} {innerDomain : A → K → Bool} {innerItems : A → List K}
    {innerGuard : A → K → Prop} (outerOk : ItemsGuard outer outerItems outerGuard)
    (innerOk : ∀ x, outer x = true → ItemsGuard (innerDomain x) (innerItems x) (innerGuard x))
    (test : A → K → Prop) :
    (setRefines outer fun x => setRefines (innerDomain x) (test x)) ↔
      ∀ x ∈ outerItems, outerGuard x → ∀ k ∈ innerItems x, innerGuard x k → test x k := by
  rw [written_forall_iff _ outerOk]
  constructor
  · intro h x hx g
    exact (written_forall_iff _ (innerOk x ((outerOk.2 x hx).mp g))).mp (h x hx g)
  · intro h x hx g
    exact (written_forall_iff _ (innerOk x ((outerOk.2 x hx).mp g))).mpr (h x hx g)

theorem guarded_nest_exists_iff {A : Type} {outer : A → Bool} {outerItems : List A}
    {outerGuard : A → Prop} {innerDomain : A → K → Bool} {innerItems : A → List K}
    {innerGuard : A → K → Prop} (outerOk : ItemsGuard outer outerItems outerGuard)
    (innerOk : ∀ x, outer x = true → ItemsGuard (innerDomain x) (innerItems x) (innerGuard x))
    (test : A → K → Prop) :
    (∃ x, outer x = true ∧ ∃ k, innerDomain x k = true ∧ test x k) ↔
      ∃ x ∈ outerItems, outerGuard x ∧ ∃ k ∈ innerItems x, innerGuard x k ∧ test x k := by
  rw [written_exists_iff _ outerOk]
  constructor
  · rintro ⟨x, hx, g, h⟩
    exact ⟨x, hx, g, (written_exists_iff _ (innerOk x ((outerOk.2 x hx).mp g))).mp h⟩
  · rintro ⟨x, hx, g, h⟩
    exact ⟨x, hx, g, (written_exists_iff _ (innerOk x ((outerOk.2 x hx).mp g))).mpr h⟩

theorem nested_pairs_mem {A : Type} {outerItems : List A} {innerItems : A → List K} {x : A} {k : K} :
    (x, k) ∈ (outerItems.flatMap fun a => (innerItems a).map (a, ·)) ↔
      x ∈ outerItems ∧ k ∈ innerItems x := by
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨ha, hb⟩
  · rintro ⟨hx, hk⟩
    exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨k, hk, rfl⟩⟩

theorem nested_forall_pairs_iff {A : Type} {outer : A → Bool} {outerItems : List A}
    {innerDomain : A → K → Bool} (innerItems : A → List K)
    (outerExact : MapValue.Exact outer outerItems)
    (innerExact : ∀ x ∈ outerItems, MapValue.Exact (innerDomain x) (innerItems x))
    (test : A → K → Prop) :
    (setRefines outer fun x => setRefines (innerDomain x) (test x)) ↔
      (outerItems.flatMap fun x => (innerItems x).map (x, ·)).foldr
        (fun pair rest => test pair.1 pair.2 ∧ rest) True := by
  rw [nested_members_iff innerItems outerExact innerExact,
    ← forall_list_iff_conjunction (fun pair : A × K => test pair.1 pair.2)]
  constructor
  · rintro h ⟨x, k⟩ member
    obtain ⟨hx, hk⟩ := nested_pairs_mem.mp member
    exact h x hx k hk
  · exact fun h x hx k hk => h (x, k) (nested_pairs_mem.mpr ⟨hx, hk⟩)

theorem nested_exists_pairs_iff {A : Type} {outer : A → Bool} {outerItems : List A}
    {innerDomain : A → K → Bool} (innerItems : A → List K)
    (outerExact : MapValue.Exact outer outerItems)
    (innerExact : ∀ x ∈ outerItems, MapValue.Exact (innerDomain x) (innerItems x))
    (test : A → K → Prop) :
    (∃ x, outer x = true ∧ ∃ k, innerDomain x k = true ∧ test x k) ↔
      (outerItems.flatMap fun x => (innerItems x).map (x, ·)).foldr
        (fun pair rest => test pair.1 pair.2 ∨ rest) False := by
  rw [nested_exists_iff innerItems outerExact innerExact,
    ← exists_list_iff_disjunction (fun pair : A × K => test pair.1 pair.2)]
  constructor
  · rintro ⟨x, hx, k, hk, h⟩
    exact ⟨(x, k), nested_pairs_mem.mpr ⟨hx, hk⟩, h⟩
  · rintro ⟨⟨x, k⟩, member, h⟩
    obtain ⟨hx, hk⟩ := nested_pairs_mem.mp member
    exact ⟨x, hx, k, hk, h⟩

end Members

section Quantifiers

variable {P S Aux K : Type}

theorem finite_quantifiers_preserve {p : Aux → SymbolicProgram P S} {depth : Nat}
    (domain : SymbolicValuation S Aux → K → Bool) (items : SymbolicValuation S Aux → List K)
    (exactMembers : ∀ v, v.OnPath p depth → MapValue.Exact (domain v) (items v))
    (test : SymbolicValuation S Aux → K → Prop) :
    BoundedRewrite p depth (fun v => setRefines (domain v) (test v)) (fun v => ∀ k ∈ items v, test v k) ∧
    BoundedRewrite p depth (fun v => ∃ k, domain v k = true ∧ test v k)
      (fun v => ∃ k ∈ items v, test v k) :=
  ⟨bounded_rewrite fun v h => forall_members_iff (test v) (exactMembers v h),
    bounded_rewrite fun v h => exists_members_iff (test v) (exactMembers v h)⟩

theorem guarded_quantifiers_preserve {p : Aux → SymbolicProgram P S} {depth : Nat}
    (domain : SymbolicValuation S Aux → K → Bool) (items : SymbolicValuation S Aux → List K)
    (guard : SymbolicValuation S Aux → K → Prop)
    (written : ∀ v, v.OnPath p depth → ItemsGuard (domain v) (items v) (guard v))
    (test : SymbolicValuation S Aux → K → Prop) :
    BoundedRewrite p depth (fun v => setRefines (domain v) (test v))
      (fun v => ∀ k ∈ items v, guard v k → test v k) ∧
    BoundedRewrite p depth (fun v => ∃ k, domain v k = true ∧ test v k)
      (fun v => ∃ k ∈ items v, guard v k ∧ test v k) :=
  ⟨bounded_rewrite fun v h => written_forall_iff (test v) (written v h),
    bounded_rewrite fun v h => written_exists_iff (test v) (written v h)⟩

theorem guarded_quantifiers_jobs {M : Sys S} (domain : S → K → Bool) (items : S → List K)
    (guard : S → K → Prop) (written : ∀ s, M.Reach s → ItemsGuard (domain s) (items s) (guard s))
    (test : S → K → Prop) :
    JobRewrite M (fun s => setRefines (domain s) (test s)) (fun s => ∀ k ∈ items s, guard s k → test s k) ∧
    JobRewrite M (fun s => ∃ k, domain s k = true ∧ test s k)
      (fun s => ∃ k ∈ items s, guard s k ∧ test s k) :=
  ⟨job_rewrite fun s h => written_forall_iff (test s) (written s h),
    job_rewrite fun s h => written_exists_iff (test s) (written s h)⟩

end Quantifiers

section Sites

variable {X K : Type}

def writtenSites (active : X → Prop) (items : List (X → K)) (guard : X → K → Prop)
    (body : (X → K) → List (X → K → Prop)) : List (X → Prop) :=
  items.flatMap fun t => (body t).map fun c x => (active x ∧ guard x (t x)) ∧ c x (t x)

def quantifiedSites (active : X → Prop) (domain : X → K → Bool) (body : List (X → K → Prop)) :
    List (X → Prop) :=
  body.map fun c x => ∃ k, domain x k = true ∧ ((active x ∧ domain x k = true) ∧ c x k)

theorem member_sites_iff {active : X → Prop} {domain : X → K → Bool} {items : List (X → K)}
    {guard : X → K → Prop} {x : X} (h : ItemsGuard (domain x) (items.map (· x)) (guard x))
    (c : X → K → Prop) :
    (∃ t ∈ items, (active x ∧ guard x (t x)) ∧ c x (t x)) ↔
      ∃ k, domain x k = true ∧ ((active x ∧ domain x k = true) ∧ c x k) := by
  constructor
  · rintro ⟨t, ht, ⟨a, g⟩, e⟩
    have d := (h.2 (t x) (List.mem_map_of_mem ht)).mp g
    exact ⟨t x, d, ⟨a, d⟩, e⟩
  · rintro ⟨k, d, ⟨a, _⟩, e⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (h.1 k d)
    exact ⟨t, ht, ⟨a, (h.2 (t x) (List.mem_map_of_mem ht)).mpr d⟩, e⟩

theorem written_sites_error_iff {active : X → Prop} {domain : X → K → Bool} {items : List (X → K)}
    {guard : X → K → Prop} {x : X} (h : ItemsGuard (domain x) (items.map (· x)) (guard x))
    {body : (X → K) → List (X → K → Prop)} {error : X → K → Prop}
    (means : ∀ t ∈ items, domain x (t x) = true → ((∃ c ∈ body t, c x (t x)) ↔ error x (t x))) :
    (∃ e ∈ writtenSites active items guard body, e x) ↔
      active x ∧ ∃ k, domain x k = true ∧ error x k := by
  simp only [writtenSites, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, c, hc, rfl⟩, ⟨a, g⟩, site⟩
    have d := (h.2 (t x) (List.mem_map_of_mem ht)).mp g
    exact ⟨a, t x, d, (means t ht d).mp ⟨c, hc, site⟩⟩
  · rintro ⟨a, k, d, err⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (h.1 k d)
    obtain ⟨c, hc, site⟩ := (means t ht d).mpr err
    exact ⟨_, ⟨t, ht, c, hc, rfl⟩, ⟨a, (h.2 (t x) (List.mem_map_of_mem ht)).mpr d⟩, site⟩

theorem quantified_sites_error_iff {active : X → Prop} {domain : X → K → Bool}
    {body : List (X → K → Prop)} {error : X → K → Prop} {x : X}
    (means : ∀ k, domain x k = true → ((∃ c ∈ body, c x k) ↔ error x k)) :
    (∃ e ∈ quantifiedSites active domain body, e x) ↔
      active x ∧ ∃ k, domain x k = true ∧ error x k := by
  simp only [quantifiedSites, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, k, d, ⟨a, _⟩, site⟩
    exact ⟨a, k, d, (means k d).mp ⟨c, hc, site⟩⟩
  · rintro ⟨a, k, d, err⟩
    obtain ⟨c, hc, site⟩ := (means k d).mpr err
    exact ⟨_, ⟨c, hc, rfl⟩, k, d, ⟨a, d⟩, site⟩

def SitesMean (domain : X → K → Bool) (items : List (X → K))
    (written : (X → K) → List (X → K → Prop)) (quantified : List (X → K → Prop))
    (error : X → K → Prop) (x : X) : Prop :=
  (∀ t ∈ items, domain x (t x) = true → ((∃ c ∈ written t, c x (t x)) ↔ error x (t x))) ∧
  ∀ k, domain x k = true → ((∃ c ∈ quantified, c x k) ↔ error x k)

theorem flat_sites_mean (domain : X → K → Bool) (items : List (X → K)) (body : List (X → K → Prop))
    (x : X) : SitesMean domain items (fun _ => body) body (fun x k => ∃ c ∈ body, c x k) x :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem written_sites_iff {active : X → Prop} {domain : X → K → Bool} {items : List (X → K)}
    {guard : X → K → Prop} {x : X} (h : ItemsGuard (domain x) (items.map (· x)) (guard x))
    {written : (X → K) → List (X → K → Prop)} {quantified : List (X → K → Prop)}
    {error : X → K → Prop} (means : SitesMean domain items written quantified error x) :
    ((∃ e ∈ writtenSites active items guard written, e x) ↔
      ∃ e ∈ quantifiedSites active domain quantified, e x) ∧
    ((∀ e ∈ writtenSites active items guard written, ¬ e x) ↔
      ∀ e ∈ quantifiedSites active domain quantified, ¬ e x) := by
  have any := (written_sites_error_iff (active := active) h means.1).trans
    (quantified_sites_error_iff (active := active) means.2).symm
  refine ⟨any, ?_⟩
  constructor
  · intro none e he bad
    obtain ⟨f, hf, bf⟩ := any.mpr ⟨e, he, bad⟩
    exact none f hf bf
  · intro none e he bad
    obtain ⟨f, hf, bf⟩ := any.mp ⟨e, he, bad⟩
    exact none f hf bf

theorem let_site_iff {B : Type} (bind : X → B) (active : X → B → Prop) (c : X → B → Prop)
    (free : ∀ x b b', active x b ↔ active x b') (outer : X → B) (x : X) :
    (active x (bind x) ∧ c x (bind x)) ↔ (active x (outer x) ∧ c x (bind x)) := by
  rw [free x (bind x) (outer x)]

theorem captured_let_changes_site :
    ∃ (bind outer : Unit → Bool) (active c : Unit → Bool → Prop),
      ¬ ((active () (bind ()) ∧ c () (bind ())) ↔ (active () (outer ()) ∧ c () (bind ()))) :=
  ⟨fun _ => false, fun _ => true, fun _ b => b = true, fun _ _ => True,
    fun h => Bool.noConfusion (h.mpr ⟨rfl, trivial⟩).1⟩

variable {P S Aux : Type}

theorem retained_sites_iff (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints before after : List (SymbolicValuation S Aux → Prop))
    {active : SymbolicValuation S Aux → Prop} {domain : SymbolicValuation S Aux → K → Bool}
    {items : List (SymbolicValuation S Aux → K)} {guard : SymbolicValuation S Aux → K → Prop}
    {written : (SymbolicValuation S Aux → K) → List (SymbolicValuation S Aux → K → Prop)}
    {quantified : List (SymbolicValuation S Aux → K → Prop)}
    {error : SymbolicValuation S Aux → K → Prop}
    (h : ∀ v, v.OnPath p depth → ItemsGuard (domain v) (items.map (· v)) (guard v))
    (means : ∀ v, v.OnPath p depth → SitesMean domain items written quantified error v)
    (v : SymbolicValuation S Aux) :
    SymbolicContext p depth constraints (before ++ writtenSites active items guard written ++ after) v ↔
      SymbolicContext p depth constraints
        (before ++ quantifiedSites active domain quantified ++ after) v := by
  constructor
  · rintro ⟨path, hc, hr⟩
    refine ⟨path, hc, ?_⟩
    simp only [List.forall_mem_append] at hr ⊢
    exact ⟨⟨hr.1.1, ((written_sites_iff (h v path) (means v path)).2).mp hr.1.2⟩, hr.2⟩
  · rintro ⟨path, hc, hr⟩
    refine ⟨path, hc, ?_⟩
    simp only [List.forall_mem_append] at hr ⊢
    exact ⟨⟨hr.1.1, ((written_sites_iff (h v path) (means v path)).2).mpr hr.1.2⟩, hr.2⟩

theorem retained_sites_iff_in_context (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints before after : List (SymbolicValuation S Aux → Prop))
    {active : SymbolicValuation S Aux → Prop} {domain : SymbolicValuation S Aux → K → Bool}
    {items : List (SymbolicValuation S Aux → K)} {guard : SymbolicValuation S Aux → K → Prop}
    {written : (SymbolicValuation S Aux → K) → List (SymbolicValuation S Aux → K → Prop)}
    {quantified : List (SymbolicValuation S Aux → K → Prop)}
    {error : SymbolicValuation S Aux → K → Prop}
    (h : ∀ v, v.OnPath p depth → (∀ c ∈ constraints, c v) → (∀ e ∈ before ++ after, ¬ e v) →
      ItemsGuard (domain v) (items.map (· v)) (guard v) ∧
        SitesMean domain items written quantified error v)
    (v : SymbolicValuation S Aux) :
    SymbolicContext p depth constraints (before ++ writtenSites active items guard written ++ after) v ↔
      SymbolicContext p depth constraints
        (before ++ quantifiedSites active domain quantified ++ after) v := by
  constructor
  · rintro ⟨path, hc, hr⟩
    refine ⟨path, hc, ?_⟩
    simp only [List.forall_mem_append] at hr ⊢
    obtain ⟨g, m⟩ := h v path hc (by simp only [List.forall_mem_append]; exact ⟨hr.1.1, hr.2⟩)
    exact ⟨⟨hr.1.1, ((written_sites_iff g m).2).mp hr.1.2⟩, hr.2⟩
  · rintro ⟨path, hc, hr⟩
    refine ⟨path, hc, ?_⟩
    simp only [List.forall_mem_append] at hr ⊢
    obtain ⟨g, m⟩ := h v path hc (by simp only [List.forall_mem_append]; exact ⟨hr.1.1, hr.2⟩)
    exact ⟨⟨hr.1.1, ((written_sites_iff g m).2).mpr hr.1.2⟩, hr.2⟩

theorem sites_error_query_iff (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    {active : SymbolicValuation S Aux → Prop} {domain : SymbolicValuation S Aux → K → Bool}
    {items : List (SymbolicValuation S Aux → K)} {guard : SymbolicValuation S Aux → K → Prop}
    {written : (SymbolicValuation S Aux → K) → List (SymbolicValuation S Aux → K → Prop)}
    {quantified : List (SymbolicValuation S Aux → K → Prop)}
    {error : SymbolicValuation S Aux → K → Prop}
    (h : ∀ v, SymbolicContext p depth constraints retained v →
      ItemsGuard (domain v) (items.map (· v)) (guard v))
    (means : ∀ v, SymbolicContext p depth constraints retained v →
      SitesMean domain items written quantified error v) :
    (∃ v, SymbolicContext p depth constraints retained v ∧
      ∃ e ∈ writtenSites active items guard written, e v) ↔
    (∃ v, SymbolicContext p depth constraints retained v ∧
      ∃ e ∈ quantifiedSites active domain quantified, e v) :=
  ⟨fun ⟨v, c, s⟩ => ⟨v, c, ((written_sites_iff (h v c) (means v c)).1).mp s⟩,
    fun ⟨v, c, s⟩ => ⟨v, c, ((written_sites_iff (h v c) (means v c)).1).mpr s⟩⟩

end Sites

section Pairs

variable {X K : Type}

def PairCover (dom : K → Bool) (items : List (Prop × K)) : Prop :=
  (∀ i ∈ items, i.1 → dom i.2 = true) ∧ ∀ k, dom k = true → ∃ i ∈ items, i.1 ∧ i.2 = k

theorem items_guard_pairs {dom : K → Bool} {members : List K} {guard : K → Prop}
    (h : ItemsGuard dom members guard) : PairCover dom (members.map fun k => (guard k, k)) := by
  refine ⟨fun i hi g => ?_, fun k d => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    exact (h.2 k hk).mp g
  · exact ⟨(guard k, k), List.mem_map_of_mem (h.1 k d), (h.2 k (h.1 k d)).mpr d, rfl⟩

theorem pair_forall_iff {dom : K → Bool} {items : List (Prop × K)} (h : PairCover dom items)
    (body : K → Prop) : setRefines dom body ↔ ∀ i ∈ items, i.1 → body i.2 := by
  constructor
  · exact fun f i hi g => f i.2 (h.1 i hi g)
  · intro f k d
    obtain ⟨i, hi, g, e⟩ := h.2 k d
    rw [← e]
    exact f i hi g

theorem pair_exists_iff {dom : K → Bool} {items : List (Prop × K)} (h : PairCover dom items)
    (body : K → Prop) : (∃ k, dom k = true ∧ body k) ↔ ∃ i ∈ items, i.1 ∧ body i.2 := by
  constructor
  · rintro ⟨k, d, b⟩
    obtain ⟨i, hi, g, e⟩ := h.2 k d
    exact ⟨i, hi, g, by rw [e]; exact b⟩
  · rintro ⟨i, hi, g, b⟩
    exact ⟨i.2, h.1 i hi g, b⟩

theorem pair_nest_forall_iff {A : Type} {outer : A → Bool} {outerItems : List (Prop × A)}
    {innerDomain : A → K → Bool} {innerItems : A → List (Prop × K)}
    (outerOk : PairCover outer outerItems)
    (innerOk : ∀ x, outer x = true → PairCover (innerDomain x) (innerItems x)) (test : A → K → Prop) :
    (setRefines outer fun x => setRefines (innerDomain x) (test x)) ↔
      ∀ i ∈ outerItems, i.1 → ∀ j ∈ innerItems i.2, j.1 → test i.2 j.2 := by
  rw [pair_forall_iff outerOk]
  constructor
  · intro h i hi g
    exact (pair_forall_iff (innerOk i.2 (outerOk.1 i hi g)) _).mp (h i hi g)
  · intro h i hi g
    exact (pair_forall_iff (innerOk i.2 (outerOk.1 i hi g)) _).mpr (h i hi g)

theorem pair_nest_exists_iff {A : Type} {outer : A → Bool} {outerItems : List (Prop × A)}
    {innerDomain : A → K → Bool} {innerItems : A → List (Prop × K)}
    (outerOk : PairCover outer outerItems)
    (innerOk : ∀ x, outer x = true → PairCover (innerDomain x) (innerItems x)) (test : A → K → Prop) :
    (∃ x, outer x = true ∧ ∃ k, innerDomain x k = true ∧ test x k) ↔
      ∃ i ∈ outerItems, i.1 ∧ ∃ j ∈ innerItems i.2, j.1 ∧ test i.2 j.2 := by
  rw [pair_exists_iff outerOk]
  constructor
  · rintro ⟨i, hi, g, h⟩
    exact ⟨i, hi, g, (pair_exists_iff (innerOk i.2 (outerOk.1 i hi g)) _).mp h⟩
  · rintro ⟨i, hi, g, h⟩
    exact ⟨i, hi, g, (pair_exists_iff (innerOk i.2 (outerOk.1 i hi g)) _).mpr h⟩

def pairsAt (items : List ((X → Prop) × (X → K))) (x : X) : List (Prop × K) :=
  items.map fun it => (it.1 x, it.2 x)

def pairSites (active : X → Prop) (items : List ((X → Prop) × (X → K)))
    (written : ((X → Prop) × (X → K)) → List (X → K → Prop)) : List (X → Prop) :=
  items.flatMap fun it => (written it).map fun c x => (active x ∧ it.1 x) ∧ c x (it.2 x)

def PairSitesMean (domain : X → K → Bool) (items : List ((X → Prop) × (X → K)))
    (written : ((X → Prop) × (X → K)) → List (X → K → Prop)) (quantified : List (X → K → Prop))
    (error : X → K → Prop) (x : X) : Prop :=
  (∀ it ∈ items, it.1 x → ((∃ c ∈ written it, c x (it.2 x)) ↔ error x (it.2 x))) ∧
  ∀ k, domain x k = true → ((∃ c ∈ quantified, c x k) ↔ error x k)

theorem written_sites_as_pairs (active : X → Prop) (items : List (X → K)) (guard : X → K → Prop)
    (written : (X → K) → List (X → K → Prop)) :
    writtenSites active items guard written =
      pairSites active (items.map fun t => (fun x => guard x (t x), t)) (fun it => written it.2) := by
  simp [writtenSites, pairSites, List.flatMap_map]

theorem pair_sites_error_iff {active : X → Prop} {domain : X → K → Bool}
    {items : List ((X → Prop) × (X → K))} {x : X} (h : PairCover (domain x) (pairsAt items x))
    {written : ((X → Prop) × (X → K)) → List (X → K → Prop)} {error : X → K → Prop}
    (means : ∀ it ∈ items, it.1 x → ((∃ c ∈ written it, c x (it.2 x)) ↔ error x (it.2 x))) :
    (∃ e ∈ pairSites active items written, e x) ↔ active x ∧ ∃ k, domain x k = true ∧ error x k := by
  simp only [pairSites, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨it, hit, c, hc, rfl⟩, ⟨a, g⟩, site⟩
    exact ⟨a, it.2 x, h.1 _ (List.mem_map_of_mem hit) g, (means it hit g).mp ⟨c, hc, site⟩⟩
  · rintro ⟨a, k, d, err⟩
    obtain ⟨i, hi, g, rfl⟩ := h.2 k d
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hi
    obtain ⟨c, hc, site⟩ := (means it hit g).mpr err
    exact ⟨_, ⟨it, hit, c, hc, rfl⟩, ⟨a, g⟩, site⟩

theorem pair_sites_iff {active : X → Prop} {domain : X → K → Bool}
    {items : List ((X → Prop) × (X → K))} {x : X} (h : PairCover (domain x) (pairsAt items x))
    {written : ((X → Prop) × (X → K)) → List (X → K → Prop)} {quantified : List (X → K → Prop)}
    {error : X → K → Prop} (means : PairSitesMean domain items written quantified error x) :
    ((∃ e ∈ pairSites active items written, e x) ↔
      ∃ e ∈ quantifiedSites active domain quantified, e x) ∧
    ((∀ e ∈ pairSites active items written, ¬ e x) ↔
      ∀ e ∈ quantifiedSites active domain quantified, ¬ e x) := by
  have any := (pair_sites_error_iff (active := active) h means.1).trans
    (quantified_sites_error_iff (active := active) means.2).symm
  refine ⟨any, ?_⟩
  constructor
  · intro none e he bad
    obtain ⟨f, hf, bf⟩ := any.mpr ⟨e, he, bad⟩
    exact none f hf bf
  · intro none e he bad
    obtain ⟨f, hf, bf⟩ := any.mp ⟨e, he, bad⟩
    exact none f hf bf

variable {P S Aux : Type}

theorem retained_pair_sites_iff (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints before after : List (SymbolicValuation S Aux → Prop))
    {active : SymbolicValuation S Aux → Prop} {domain : SymbolicValuation S Aux → K → Bool}
    {items : List ((SymbolicValuation S Aux → Prop) × (SymbolicValuation S Aux → K))}
    {written : ((SymbolicValuation S Aux → Prop) × (SymbolicValuation S Aux → K)) →
      List (SymbolicValuation S Aux → K → Prop)}
    {quantified : List (SymbolicValuation S Aux → K → Prop)}
    {error : SymbolicValuation S Aux → K → Prop}
    (h : ∀ v, v.OnPath p depth → PairCover (domain v) (pairsAt items v))
    (means : ∀ v, v.OnPath p depth → PairSitesMean domain items written quantified error v)
    (v : SymbolicValuation S Aux) :
    SymbolicContext p depth constraints (before ++ pairSites active items written ++ after) v ↔
      SymbolicContext p depth constraints
        (before ++ quantifiedSites active domain quantified ++ after) v := by
  constructor
  · rintro ⟨path, hc, hr⟩
    refine ⟨path, hc, ?_⟩
    simp only [List.forall_mem_append] at hr ⊢
    exact ⟨⟨hr.1.1, ((pair_sites_iff (h v path) (means v path)).2).mp hr.1.2⟩, hr.2⟩
  · rintro ⟨path, hc, hr⟩
    refine ⟨path, hc, ?_⟩
    simp only [List.forall_mem_append] at hr ⊢
    exact ⟨⟨hr.1.1, ((pair_sites_iff (h v path) (means v path)).2).mpr hr.1.2⟩, hr.2⟩

theorem retained_pair_sites_iff_in_context (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints before after : List (SymbolicValuation S Aux → Prop))
    {active : SymbolicValuation S Aux → Prop} {domain : SymbolicValuation S Aux → K → Bool}
    {items : List ((SymbolicValuation S Aux → Prop) × (SymbolicValuation S Aux → K))}
    {written : ((SymbolicValuation S Aux → Prop) × (SymbolicValuation S Aux → K)) →
      List (SymbolicValuation S Aux → K → Prop)}
    {quantified : List (SymbolicValuation S Aux → K → Prop)}
    {error : SymbolicValuation S Aux → K → Prop}
    (h : ∀ v, v.OnPath p depth → (∀ c ∈ constraints, c v) → (∀ e ∈ before ++ after, ¬ e v) →
      PairCover (domain v) (pairsAt items v) ∧ PairSitesMean domain items written quantified error v)
    (v : SymbolicValuation S Aux) :
    SymbolicContext p depth constraints (before ++ pairSites active items written ++ after) v ↔
      SymbolicContext p depth constraints
        (before ++ quantifiedSites active domain quantified ++ after) v := by
  constructor
  · rintro ⟨path, hc, hr⟩
    refine ⟨path, hc, ?_⟩
    simp only [List.forall_mem_append] at hr ⊢
    obtain ⟨g, m⟩ := h v path hc (by simp only [List.forall_mem_append]; exact ⟨hr.1.1, hr.2⟩)
    exact ⟨⟨hr.1.1, ((pair_sites_iff g m).2).mp hr.1.2⟩, hr.2⟩
  · rintro ⟨path, hc, hr⟩
    refine ⟨path, hc, ?_⟩
    simp only [List.forall_mem_append] at hr ⊢
    obtain ⟨g, m⟩ := h v path hc (by simp only [List.forall_mem_append]; exact ⟨hr.1.1, hr.2⟩)
    exact ⟨⟨hr.1.1, ((pair_sites_iff g m).2).mpr hr.1.2⟩, hr.2⟩

theorem pair_sites_error_query_iff (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    {active : SymbolicValuation S Aux → Prop} {domain : SymbolicValuation S Aux → K → Bool}
    {items : List ((SymbolicValuation S Aux → Prop) × (SymbolicValuation S Aux → K))}
    {written : ((SymbolicValuation S Aux → Prop) × (SymbolicValuation S Aux → K)) →
      List (SymbolicValuation S Aux → K → Prop)}
    {quantified : List (SymbolicValuation S Aux → K → Prop)}
    {error : SymbolicValuation S Aux → K → Prop}
    (h : ∀ v, SymbolicContext p depth constraints retained v → PairCover (domain v) (pairsAt items v))
    (means : ∀ v, SymbolicContext p depth constraints retained v →
      PairSitesMean domain items written quantified error v) :
    (∃ v, SymbolicContext p depth constraints retained v ∧ ∃ e ∈ pairSites active items written, e v) ↔
    (∃ v, SymbolicContext p depth constraints retained v ∧
      ∃ e ∈ quantifiedSites active domain quantified, e v) :=
  ⟨fun ⟨v, c, s⟩ => ⟨v, c, ((pair_sites_iff (h v c) (means v c)).1).mp s⟩,
    fun ⟨v, c, s⟩ => ⟨v, c, ((pair_sites_iff (h v c) (means v c)).1).mpr s⟩⟩

theorem pair_quantifiers_preserve {p : Aux → SymbolicProgram P S} {depth : Nat}
    (domain : SymbolicValuation S Aux → K → Bool) (items : SymbolicValuation S Aux → List (Prop × K))
    (cover : ∀ v, v.OnPath p depth → PairCover (domain v) (items v))
    (test : SymbolicValuation S Aux → K → Prop) :
    BoundedRewrite p depth (fun v => setRefines (domain v) (test v))
      (fun v => ∀ i ∈ items v, i.1 → test v i.2) ∧
    BoundedRewrite p depth (fun v => ∃ k, domain v k = true ∧ test v k)
      (fun v => ∃ i ∈ items v, i.1 ∧ test v i.2) :=
  ⟨bounded_rewrite fun v h => pair_forall_iff (cover v h) (test v),
    bounded_rewrite fun v h => pair_exists_iff (cover v h) (test v)⟩

theorem pair_quantifiers_jobs {M : Sys S} (domain : S → K → Bool) (items : S → List (Prop × K))
    (cover : ∀ s, M.Reach s → PairCover (domain s) (items s)) (test : S → K → Prop) :
    JobRewrite M (fun s => setRefines (domain s) (test s)) (fun s => ∀ i ∈ items s, i.1 → test s i.2) ∧
    JobRewrite M (fun s => ∃ k, domain s k = true ∧ test s k)
      (fun s => ∃ i ∈ items s, i.1 ∧ test s i.2) :=
  ⟨job_rewrite fun s h => pair_forall_iff (cover s h) (test s),
    job_rewrite fun s h => pair_exists_iff (cover s h) (test s)⟩

end Pairs

section Trivial

variable {K V : Type}

theorem set_trivial_iff (dom : K → Bool) (elementOk : K → Prop) (trivial : ∀ k, elementOk k) :
    setRefines dom elementOk ↔ True :=
  ⟨fun _ => True.intro, fun _ k _ => trivial k⟩

variable (m : MapValue K V) (keyOk : K → Prop) (valueOk : V → Prop) (sizeCheck : Prop)

theorem map_trivial_key_iff (trivial : ∀ k, keyOk k) :
    m.MapRefines keyOk valueOk sizeCheck ↔
      (0 ≤ m.size ∧ (∀ k, m.dom k = true → valueOk (m.value k))) ∧ sizeCheck :=
  ⟨fun ⟨⟨hn, h⟩, hs⟩ => ⟨⟨hn, fun k hk => (h k hk).2⟩, hs⟩,
    fun ⟨⟨hn, h⟩, hs⟩ => ⟨⟨hn, fun k hk => ⟨trivial k, h k hk⟩⟩, hs⟩⟩

theorem map_trivial_value_iff (trivial : ∀ v, valueOk v) :
    m.MapRefines keyOk valueOk sizeCheck ↔
      (0 ≤ m.size ∧ (∀ k, m.dom k = true → keyOk k)) ∧ sizeCheck :=
  ⟨fun ⟨⟨hn, h⟩, hs⟩ => ⟨⟨hn, fun k hk => (h k hk).1⟩, hs⟩,
    fun ⟨⟨hn, h⟩, hs⟩ => ⟨⟨hn, fun k hk => ⟨h k hk, trivial (m.value k)⟩⟩, hs⟩⟩

theorem map_trivial_both_iff (keys : ∀ k, keyOk k) (values : ∀ v, valueOk v) :
    m.MapRefines keyOk valueOk sizeCheck ↔ 0 ≤ m.size ∧ sizeCheck := by
  rw [map_trivial_key_iff m keyOk valueOk sizeCheck keys]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun k _ => values (m.value k)⟩, h.2⟩⟩

end Trivial

section TrivialPlaces

variable {P S Aux K V : Type}
variable (elementOk keyOk : K → Prop) (valueOk : V → Prop)

theorem trivial_refinements_preserve (p : Aux → SymbolicProgram P S) (depth : Nat)
    (domain : SymbolicValuation S Aux → K → Bool) (map : SymbolicValuation S Aux → MapValue K V)
    (sizeCheck : SymbolicValuation S Aux → Prop)
    (elements : ∀ k, elementOk k) (keys : ∀ k, keyOk k) (values : ∀ v, valueOk v) :
    BoundedRewrite p depth (fun v => setRefines (domain v) elementOk) (fun _ => True) ∧
    BoundedRewrite p depth (fun v => (map v).MapRefines keyOk valueOk (sizeCheck v))
      (fun v => 0 ≤ (map v).size ∧ sizeCheck v) :=
  ⟨bounded_rewrite fun v _ => set_trivial_iff (domain v) elementOk elements,
    bounded_rewrite fun v _ => map_trivial_both_iff (map v) keyOk valueOk (sizeCheck v) keys values⟩

theorem trivial_refinements_jobs (M : Sys S) (domain : S → K → Bool) (map : S → MapValue K V)
    (sizeCheck : S → Prop) (elements : ∀ k, elementOk k) (keys : ∀ k, keyOk k)
    (values : ∀ v, valueOk v) :
    JobRewrite M (fun s => setRefines (domain s) elementOk) (fun _ => True) ∧
    JobRewrite M (fun s => (map s).MapRefines keyOk valueOk (sizeCheck s))
      (fun s => 0 ≤ (map s).size ∧ sizeCheck s) :=
  ⟨job_rewrite fun s _ => set_trivial_iff (domain s) elementOk elements,
    job_rewrite fun s _ => map_trivial_both_iff (map s) keyOk valueOk (sizeCheck s) keys values⟩

theorem trivial_map_key_preserves (p : Aux → SymbolicProgram P S) (depth : Nat)
    (map : SymbolicValuation S Aux → MapValue K V) (sizeCheck : SymbolicValuation S Aux → Prop)
    (keys : ∀ k, keyOk k) :
    BoundedRewrite p depth (fun v => (map v).MapRefines keyOk valueOk (sizeCheck v))
      (fun v => (0 ≤ (map v).size ∧ (∀ k, (map v).dom k = true → valueOk ((map v).value k))) ∧
        sizeCheck v) :=
  bounded_rewrite fun v _ => map_trivial_key_iff (map v) keyOk valueOk (sizeCheck v) keys

theorem trivial_map_value_preserves (p : Aux → SymbolicProgram P S) (depth : Nat)
    (map : SymbolicValuation S Aux → MapValue K V) (sizeCheck : SymbolicValuation S Aux → Prop)
    (values : ∀ v, valueOk v) :
    BoundedRewrite p depth (fun v => (map v).MapRefines keyOk valueOk (sizeCheck v))
      (fun v => (0 ≤ (map v).size ∧ (∀ k, (map v).dom k = true → keyOk k)) ∧ sizeCheck v) :=
  bounded_rewrite fun v _ => map_trivial_value_iff (map v) keyOk valueOk (sizeCheck v) values

end TrivialPlaces

theorem subset_can_change_answers :
    let dom := fun _ : Bool => true
    let items := [false]
    (∀ k ∈ items, dom k = true) ∧
      (∀ k ∈ items, k = false) ∧ ¬ setRefines dom (· = false) ∧
      (∃ k, dom k = true ∧ k = true) ∧ ¬ (∃ k ∈ items, k = true) := by
  exact ⟨fun _ _ => rfl, fun _ h => List.mem_singleton.mp h,
    fun h => Bool.noConfusion (h true rfl), ⟨true, rfl, rfl⟩,
    fun ⟨k, hk, h⟩ => Bool.noConfusion (h.symm.trans (List.mem_singleton.mp hk))⟩

theorem some_values_not_trivial :
    (∃ b : Bool, b = false) ∧ ¬ setRefines (fun _ => true) (· = (false : Bool)) :=
  ⟨⟨false, rfl⟩, fun h => Bool.noConfusion (h true rfl)⟩

end EncoderSimplifications
end Talia
