import Talia.FiniteKeys

namespace Talia

open MapValue

inductive DomainStores (K : Type) where
  | empty
  | store (base : DomainStores K) (key : K) (active present : Bool)

def DomainStores.eval {K : Type} [DecidableEq K] : DomainStores K → K → Bool
  | .empty => fun _ => false
  | .store base key active present =>
    if active then upd base.eval key present else base.eval

def DomainStores.candidates {K : Type} : DomainStores K → List K
  | .empty => []
  | .store base key _ _ => key :: base.candidates

theorem DomainStores.covers {K : Type} [DecidableEq K] (chain : DomainStores K) :
    Covers chain.eval chain.candidates := by
  intro k h
  induction chain with
  | empty => cases h
  | store base key active present ih =>
    by_cases same : k = key
    · exact List.mem_cons.mpr (Or.inl same)
    · exact List.mem_cons.mpr (Or.inr (ih (by cases active <;> simpa [DomainStores.eval, upd, same] using h)))

def DomainStores.keyCheck {K : Type} [DecidableEq K] (chain : DomainStores K)
    (keys : List K) : Prop :=
  (∀ k ∈ keys, chain.eval k = true) ∧
    ∀ k ∈ chain.candidates, chain.eval k = true → k ∈ keys

theorem DomainStores.keyCheck_iff_domain {K : Type} [DecidableEq K] (chain : DomainStores K)
    (keys : List K) : chain.keyCheck keys ↔ chain.eval = domainArray keys := by
  constructor
  · intro ⟨required, allowed⟩
    funext k
    exact Bool.eq_iff_iff.mpr ((Iff.intro (fun h => allowed k (chain.covers k h) h)
      (required k)).trans (domainArray_mem keys k).symm)
  · intro same
    rw [keyCheck, same]
    exact ⟨fun k => (domainArray_mem keys k).mpr, fun k _ => (domainArray_mem keys k).mp⟩

def MapValue.proposedFixedCheck {K V : Type} [DecidableEq K] (keys : List K)
    (m : MapValue K V) (shape : Option (DomainStores K)) : Prop :=
  match shape with
  | none => m.FixedDomain keys
  | some chain => chain.keyCheck keys ∧ m.size = keyCount keys

theorem MapValue.proposedFixedCheck_iff {K V : Type} [DecidableEq K] (keys : List K)
    (m : MapValue K V) (shape : Option (DomainStores K))
    (sound : ∀ c, shape = some c → c.eval = m.dom) :
    m.proposedFixedCheck keys shape ↔ m.FixedDomain keys := by
  cases shape with
  | none => rfl
  | some c =>
    change (c.keyCheck keys ∧ m.size = keyCount keys) ↔ m.FixedDomain keys
    rw [c.keyCheck_iff_domain, sound c rfl, FiniteKeys.fixed_domain_array]

theorem DomainStores.untaken_candidate_not_required :
    ∃ c : DomainStores Bool, c.keyCheck [] ∧ true ∈ c.candidates ∧ true ∉ ([] : List Bool) := by
  refine ⟨.store .empty true false true, ?_, by simp [candidates], by simp⟩
  exact (keyCheck_iff_domain _ []).mpr rfl

theorem MapValue.initialized_get {K V : Type} [DecidableEq K] (keys : List K)
    (values : K → V) (k : K) :
    (initialized keys values).get? k = if k ∈ keys then some (values k) else none := by
  simp [MapValue.get?, initialized, FiniteKeys.domain_array_decide]

theorem MapValue.initialized_eq {K V : Type} [DecidableEq K] (keys : List K)
    (cmp : V → V → Prop) (a b : K → V) :
    MapEq cmp (initialized keys a) (initialized keys b) ↔ ∀ k ∈ keys, cmp (a k) (b k) := by
  rw [FiniteKeys.map_eq_on cmp (FiniteKeys.domain_array_exact keys)]
  simp [MapEqOn, initialized]

theorem MapValue.absent_cells_can_differ :
    ∃ a b : MapValue Bool Bool, MapEq Eq a b ∧ a.value false ≠ b.value false := by
  refine ⟨initialized [true] id, initialized [true] (fun _ => true), ?_, by decide⟩
  apply (initialized_eq [true] Eq id (fun _ => true)).mpr
  intro k hk
  simpa using hk

theorem MapValue.initialized_refines {K V : Type} [DecidableEq K] (keys : List K)
    (a : K → V) (keyOk : K → Prop) (valueOk : V → Prop) (sizeCheck : Prop) :
    MapRefines (initialized keys a) keyOk valueOk sizeCheck ↔
      (0 ≤ keyCount keys ∧ (∀ k ∈ keys, keyOk k ∧ valueOk (a k))) ∧ sizeCheck :=
  FiniteKeys.map_refinement_on (FiniteKeys.domain_array_exact keys) keyOk valueOk sizeCheck

def MapValue.fixedAccessError {K V : Type} (m : MapValue K V) (active : Prop) (key : K) : Prop :=
  active ∧ m.dom key = false

theorem MapValue.initialized_access_error {K V : Type} [DecidableEq K] (keys : List K)
    (values : K → V) (active : Prop) (key : K) :
    (initialized keys values).fixedAccessError active key ↔ active ∧ key ∉ keys := by
  simp [fixedAccessError, initialized, FiniteKeys.domain_array_decide]

theorem MapValue.initialized_insert_fixed {K V : Type} [DecidableEq K] (keys : List K)
    (values : K → V) (key : K) (v : V) :
    (insert (initialized keys values) key v).FixedDomain keys ↔ key ∈ keys := by
  constructor
  · intro fixed
    have added : (insert (initialized keys values) key v).dom key = true := by simp [MapValue.insert, upd]
    exact (domainArray_mem keys key).mp (((FiniteKeys.fixed_domain_array _ _).mp fixed).1 ▸ added)
  · intro hk
    have haveKey := (domainArray_mem keys key).mpr hk
    apply (FiniteKeys.fixed_domain_array _ _).mpr
    refine ⟨?_, by simp [MapValue.insert, initialized, haveKey]⟩
    funext k
    by_cases same : k = key
    · simp [MapValue.insert, initialized, upd, same, haveKey]
    · simp [MapValue.insert, initialized, upd, same]

theorem MapValue.outside_replace_needs_access_error :
    let m := initialized ([] : List Bool) fun _ => (0 : Nat)
    (replace m true 1).FixedDomain [] ∧ m.fixedAccessError True true := by
  constructor
  · exact (FiniteKeys.fixed_domain_array _ _).mpr ⟨rfl, rfl⟩
  · exact ⟨trivial, rfl⟩

structure FixedMapDecl (Name K : Type) where
  name : Name
  keys : List K

structure FixedStateRep (Raw Built : Type) where
  Asserts : Raw → Prop
  encode : Raw → Built
  decode : Built → Raw
  decode_asserts : ∀ s, Asserts (decode s)
  encode_decode : ∀ s, encode (decode s) = s
  decode_encode : ∀ {s}, Asserts s → decode (encode s) = s

theorem FixedStateRep.decode_injective {Raw Built : Type} (r : FixedStateRep Raw Built)
    {s t : Built} (h : r.decode s = r.decode t) : s = t := by
  simpa only [r.encode_decode] using congrArg r.encode h

abbrev NamedMapFamilyState (Name : Type) (K V : Name → Type) (E : Type) :=
  ((n : Name) → MapValue (K n) (V n)) × E

abbrev NamedMapState (Name K V E : Type) :=
  NamedMapFamilyState Name (fun _ => K) (fun _ => V) E

abbrev FixedMapDecl.ValueState {Name K : Type} (d : FixedMapDecl Name K) (V E : Type) :=
  (K → V) × (({ n : Name // n ≠ d.name } → MapValue K V) × E)

def FixedMapDecl.Asserts {Name K V E : Type} [DecidableEq K] (d : FixedMapDecl Name K)
    (s : NamedMapState Name K V E) : Prop :=
  (s.1 d.name).FixedDomain d.keys

def FixedMapDecl.encode {Name K V E : Type} (d : FixedMapDecl Name K)
    (s : NamedMapState Name K V E) : d.ValueState V E :=
  ((s.1 d.name).value, fun n => s.1 n.val, s.2)

def FixedMapDecl.decode {Name K V E : Type} [DecidableEq Name] [DecidableEq K]
    (d : FixedMapDecl Name K) (s : d.ValueState V E) : NamedMapState Name K V E :=
  (fun n => if same : n = d.name then initialized d.keys s.1 else s.2.1 ⟨n, same⟩, s.2.2)

theorem FixedMapDecl.decode_asserts {Name K V E : Type} [DecidableEq Name] [DecidableEq K]
    (d : FixedMapDecl Name K) (s : d.ValueState V E) :
    d.Asserts (d.decode s) := by
  apply (FiniteKeys.fixed_domain_array _ _).mpr
  simp [decode, initialized]

theorem FixedMapDecl.encode_decode {Name K V E : Type} [DecidableEq Name] [DecidableEq K]
    (d : FixedMapDecl Name K) (s : d.ValueState V E) :
    d.encode (d.decode s) = s := by
  obtain ⟨a, other, e⟩ := s
  simp [encode, decode, initialized]
  funext n
  simp [n.property]

theorem FixedMapDecl.decode_encode {Name K V E : Type} [DecidableEq Name] [DecidableEq K]
    (d : FixedMapDecl Name K) {s : NamedMapState Name K V E} (ok : d.Asserts s) :
    d.decode (d.encode s) = s := by
  apply Prod.ext
  · funext n
    by_cases h : n = d.name
    · subst n
      obtain ⟨dom, size⟩ := (FiniteKeys.fixed_domain_array _ _).mp ok
      simp only [decode, encode, initialized]
      cases hm : s.1 d.name with
      | mk ds vals sz =>
        simp only [hm] at dom size
        simp [dom, size]
    · simp [decode, encode, h]
  · rfl

theorem FixedMapDecl.decode_injective {Name K V E : Type} [DecidableEq Name] [DecidableEq K]
    (d : FixedMapDecl Name K) {s t : d.ValueState V E} (h : d.decode s = d.decode t) : s = t := by
  simpa only [d.encode_decode] using congrArg d.encode h

def FixedMapDecl.representation {Name K V E : Type} [DecidableEq Name] [DecidableEq K]
    (d : FixedMapDecl Name K) : FixedStateRep (NamedMapState Name K V E) (d.ValueState V E) where
  Asserts := d.Asserts
  encode := d.encode
  decode := d.decode
  decode_asserts := d.decode_asserts
  encode_decode := d.encode_decode
  decode_encode := d.decode_encode

theorem Ref.Expands.entryMapValue_constructed {q q' : Ref.Project} {declarations : Ref.MapKeys}
    {name : String} {keys : List Int} (expands : Ref.Expands q declarations q')
    (declared : declarations.lookup name = some keys)
    (entry : name ∈ ((Ref.closure q q.entry).flatMap (·.maps)).map (·.1))
    {stmts : List Ref.Stmt} (steps : Ref.stepBlock q' = .ok stmts)
    {lay : Ref.Layout} (actual : Ref.layoutOf q' = .ok lay) :
    StateJob (Ref.nodeSys ⟨q', lay⟩ ((Ref.stepBlock q').toOption.getD [])) (fun n =>
      let m := Ref.entryMapValue q declarations name keys n.1
      initialized keys m.value = m) := by
  simp only [steps, Except.toOption, Option.getD_some]
  intro node reachable
  have fact := expands.entryMapValue_reachable_domain declared entry stmts actual node reachable
  have size := expands.entryMapValue_reachable_size declared entry stmts actual node reachable
  have dom : (Ref.entryMapValue q declarations name keys node.1).dom = domainArray keys :=
    funext fun k => Bool.eq_iff_iff.mpr ((fact k).trans (domainArray_mem keys k).symm)
  cases hm : Ref.entryMapValue q declarations name keys node.1 with
  | mk ds vals sz => simp [initialized, hm] at dom size ⊢; simp [dom, size]

end Talia
