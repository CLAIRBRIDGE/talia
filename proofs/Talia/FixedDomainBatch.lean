import Talia.FixedDomain

namespace Talia

structure FixedMapDecls (Name : Type) (K : Name → Type) where
  names : List Name
  keys : (n : Name) → List (K n)

namespace FixedMapDecls

open MapValue

variable {Name E : Type} {K V : Name → Type} [DecidableEq Name] [∀ n, DecidableEq (K n)]
variable (d : FixedMapDecls Name K)

def lookup (n : Name) : Option (List (K n)) :=
  if n ∈ d.names then some (d.keys n) else none

abbrev ValueState (V : Name → Type) (E : Type) :=
  (((n : {n : Name // (d.lookup n).isSome}) → K n.val → V n.val) ×
    ((n : {n : Name // d.lookup n = none}) → MapValue (K n.val) (V n.val))) × E

def Asserts (s : NamedMapFamilyState Name K V E) : Prop :=
  ∀ n keys, d.lookup n = some keys → (s.1 n).FixedDomain keys

def encode (s : NamedMapFamilyState Name K V E) : d.ValueState V E :=
  ((fun n => (s.1 n).value, fun n => s.1 n), s.2)

def decode (s : d.ValueState V E) : NamedMapFamilyState Name K V E :=
  (fun n => match h : d.lookup n with
    | some keys => initialized keys (s.1.1 ⟨n, by simp [h]⟩)
    | none => s.1.2 ⟨n, h⟩, s.2)

theorem decode_fixed (s : d.ValueState V E) {n : Name} {keys : List (K n)}
    (h : d.lookup n = some keys) :
    (d.decode s).1 n = initialized keys (s.1.1 ⟨n, by simp [h]⟩) := by
  unfold decode
  dsimp only
  split
  next ks other =>
    have eq := Option.some.inj (other.symm.trans h)
    subst ks
    rfl
  next other => exact (Option.noConfusion (h.symm.trans other))

theorem decode_free (s : d.ValueState V E) {n : Name} (h : d.lookup n = none) :
    (d.decode s).1 n = s.1.2 ⟨n, h⟩ := by
  unfold decode
  dsimp only
  split
  next ks other => exact (Option.noConfusion (h.symm.trans other))
  next _ => rfl

theorem decode_asserts (s : d.ValueState V E) : d.Asserts (d.decode s) := by
  intro n keys h
  rw [d.decode_fixed s h]
  exact (FiniteKeys.fixed_domain_array _ _).mpr ⟨rfl, rfl⟩

theorem encode_decode (s : d.ValueState V E) : d.encode (d.decode s) = s := by
  apply Prod.ext
  · apply Prod.ext
    · funext n
      obtain ⟨keys, h⟩ := Option.isSome_iff_exists.mp n.property
      change ((d.decode s).1 n.val).value = s.1.1 n
      rw [d.decode_fixed s h]
      rfl
    · funext n
      change (d.decode s).1 n.val = s.1.2 n
      rw [d.decode_free s n.property]
  · rfl

theorem decode_encode {s : NamedMapFamilyState Name K V E} (valid : d.Asserts s) :
    d.decode (d.encode s) = s := by
  apply Prod.ext
  · funext n
    cases h : d.lookup n with
    | none => rw [d.decode_free _ h]; rfl
    | some ks =>
      rw [d.decode_fixed _ h]
      change initialized ks (s.1 n).value = s.1 n
      obtain ⟨dom, size⟩ := (FiniteKeys.fixed_domain_array _ _).mp (valid n ks h)
      cases hm : s.1 n with
      | mk ds vals sz =>
        simp only [hm] at dom size
        simp [initialized, dom, size]
  · rfl

def representation : FixedStateRep (NamedMapFamilyState Name K V E) (d.ValueState V E) :=
  ⟨d.Asserts, d.encode, d.decode, d.decode_asserts, d.encode_decode, fun h => d.decode_encode h⟩

theorem invalid_iff_named {s : NamedMapFamilyState Name K V E} :
    ¬ d.Asserts s ↔ ∃ n keys, d.lookup n = some keys ∧ ¬ (s.1 n).FixedDomain keys := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro n keys declared
    exact Classical.byContradiction fun missing => no ⟨n, keys, declared, missing⟩
  · rintro ⟨n, keys, declared, bad⟩ all
    exact bad (all n keys declared)

theorem decode_value (s : d.ValueState V E) {n : Name} {keys : List (K n)}
    (outer : d.lookup n = some keys) (k : K n) :
    ((d.decode s).1 n).value k = s.1.1 ⟨n, by simp [outer]⟩ k := by
  rw [d.decode_fixed s outer]
  rfl

theorem decode_nested_row {J W : Name → Type}
    (s : d.ValueState (fun n => MapValue (J n) (W n)) E)
    {n : Name} {keys : List (K n)} (outer : d.lookup n = some keys) (k : K n) :
    ((d.decode s).1 n).value k = s.1.1 ⟨n, by simp [outer]⟩ k :=
  d.decode_value s outer k

structure NamedErrors (P Name S : Type) where
  initial : P → Name → Prop
  step : SymbolicAction S → S → Name → Prop

variable {P : Type}
local notation "Raw" => NamedMapFamilyState Name K V E
local notation "rep" => d.representation (V := V) (E := E)
variable (p : SymbolicProgram P (NamedMapFamilyState Name K V E))
variable (errors : FixedWriteErrors P (NamedMapFamilyState Name K V E))

def collectErrors (sites : NamedErrors P Name Raw) : FixedWriteErrors P Raw where
  initial b := ∃ n keys, d.lookup n = some keys ∧ sites.initial b n
  step a s := ∃ n keys, d.lookup n = some keys ∧ sites.step a s n

theorem named_error_iff {s : Raw} (reported : Name → Prop)
    (exactAt : ∀ n keys, d.lookup n = some keys → (reported n ↔ ¬ (s.1 n).FixedDomain keys)) :
    (∃ n keys, d.lookup n = some keys ∧ reported n) ↔ ¬ d.Asserts s := by
  rw [d.invalid_iff_named]
  exact ⟨fun ⟨n, k, hk, he⟩ => ⟨n, k, hk, (exactAt n k hk).mp he⟩,
    fun ⟨n, k, hk, he⟩ => ⟨n, k, hk, (exactAt n k hk).mpr he⟩⟩

theorem writeErrorsExact_of_named (sites : NamedErrors P Name Raw)
    (init : ∀ b ∈ p.paths, p.guard b → ∀ n keys, d.lookup n = some keys →
      (sites.initial b n ↔ ¬ ((p.written b).1 n).FixedDomain keys))
    (step : ∀ a ∈ p.actions, a.id ≠ 0 → ∀ s, d.Asserts s → a.guard s →
      ∀ n keys, d.lookup n = some keys → (sites.step a s n ↔ ¬ ((a.next s).1 n).FixedDomain keys)) :
    FixedStateRep.WriteErrorsExact rep p (d.collectErrors sites) :=
  ⟨fun b hb guard => d.named_error_iff _ (init b hb guard),
    fun a ha id s valid guard => d.named_error_iff _ (step a ha id s valid guard)⟩

theorem simultaneous_proposal (a : SymbolicAction Raw) {s : Raw}
    (before : d.Asserts s) (after : d.Asserts (a.next s)) :
    d.decode ((FixedStateRep.buildAction rep errors a).next (d.encode s)) = a.next s := by
  change d.decode (d.encode (a.next (d.decode (d.encode s)))) = _
  rw [d.decode_encode before, d.decode_encode after]

abbrev WriteErrorsExact := FixedStateRep.WriteErrorsExact rep p errors
abbrev asserted := FixedStateRep.asserted rep p
abbrev built := FixedStateRep.built rep p errors

theorem stateJob_built : type_of% (FixedStateRep.stateJob_built rep p errors) :=
  FixedStateRep.stateJob_built rep p errors
theorem reachJob_built : type_of% (FixedStateRep.reachJob_built rep p errors) :=
  FixedStateRep.reachJob_built rep p errors
theorem stepJob_built : type_of% (FixedStateRep.stepJob_built rep p errors) :=
  FixedStateRep.stepJob_built rep p errors
theorem temporalJob_built : type_of% (FixedStateRep.temporalJob_built rep p errors) :=
  FixedStateRep.temporalJob_built rep p errors
theorem fairnessJobs_built : type_of% (FixedStateRep.fairnessJobs_built rep p errors) :=
  FixedStateRep.fairnessJobs_built rep p errors

variable {Aux : Type}
variable (program : Aux → SymbolicProgram P (NamedMapFamilyState Name K V E))
variable (sites : Aux → FixedWriteErrors P (NamedMapFamilyState Name K V E))

theorem builtContext_iff : type_of% (FixedStateRep.builtContext_iff rep program sites) :=
  FixedStateRep.builtContext_iff rep program sites
theorem encode_bounded_run : type_of% (FixedStateRep.encode_bounded_run rep program sites) :=
  FixedStateRep.encode_bounded_run rep program sites
theorem bounded_check_built : type_of% (FixedStateRep.bounded_check_built rep program sites) :=
  FixedStateRep.bounded_check_built rep program sites
theorem initial_error_query_built : type_of% (FixedStateRep.initial_error_query_built rep program sites) :=
  FixedStateRep.initial_error_query_built rep program sites
theorem bounded_step_error_built : type_of% (FixedStateRep.bounded_step_error_built rep program sites) :=
  FixedStateRep.bounded_step_error_built rep program sites

end FixedMapDecls
end Talia
