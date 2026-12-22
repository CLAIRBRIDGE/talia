import Talia.Core

namespace Talia

def MapValue.get? {K V : Type} (m : MapValue K V) (key : K) : Option V :=
  if m.dom key then some (m.value key) else none

def MapValue.Exact {K : Type} (dom : K → Bool) (keys : List K) : Prop :=
  ∀ k, dom k = true ↔ k ∈ keys

def MapValue.Covers {K : Type} (dom : K → Bool) (keys : List K) : Prop :=
  ∀ k, dom k = true → k ∈ keys

def MapValue.SlotFact {K : Type} (dom : K → Bool) (slots : List (K × Bool)) : Prop :=
  ∀ k, dom k = true ↔ (k, true) ∈ slots

def MapValue.domainArray {K : Type} [DecidableEq K] : List K → K → Bool
  | [] => fun _ => false
  | k :: ks => upd (domainArray ks) k true

theorem MapValue.domainArray_mem {K : Type} [DecidableEq K] (keys : List K) (k : K) :
    domainArray keys k = true ↔ k ∈ keys := by
  induction keys with
  | nil => simp [domainArray]
  | cons key keys ih =>
    by_cases h : k = key <;> simp [domainArray, upd, h, ih]

def MapValue.keyCount {K : Type} [DecidableEq K] (keys : List K) : Int :=
  Int.ofNat (keys.eraseDupsBy fun x y => decide (x = y)).length

theorem MapValue.int_keyCount (keys : List Int) : keyCount keys = Int.ofNat keys.eraseDups.length := by
  have eqTest : (fun x y : Int => decide (x = y)) = (fun x y => x == y) := by
    funext x y
    by_cases h : x = y <;> simp [h]
  simp only [keyCount, List.eraseDups, eqTest]

def MapValue.initialized {K V : Type} [DecidableEq K] (keys : List K) (values : K → V) :
    MapValue K V :=
  ⟨domainArray keys, values, keyCount keys⟩

def MapValue.insert {K V : Type} [DecidableEq K] (m : MapValue K V) (key : K) (v : V) :
    MapValue K V :=
  ⟨upd m.dom key true, upd m.value key v, m.size + (if m.dom key then 0 else 1)⟩

def MapValue.replace {K V : Type} [DecidableEq K] (m : MapValue K V) (key : K) (v : V) :
    MapValue K V :=
  { m with value := upd m.value key v }

def MapValue.MapEq {K V : Type} (cmp : V → V → Prop) (a b : MapValue K V) : Prop :=
  a.dom = b.dom ∧ ∀ k, a.dom k = true → cmp (a.value k) (b.value k)

def MapValue.MapEqOn {K V : Type} (cmp : V → V → Prop) (a b : MapValue K V) (keys : List K) :
    Prop :=
  a.dom = b.dom ∧ ∀ k ∈ keys, cmp (a.value k) (b.value k)

def MapValue.MapRefines {K V : Type} (m : MapValue K V) (keyOk : K → Prop)
    (valueOk : V → Prop) (sizeCheck : Prop) : Prop :=
  (0 ≤ m.size ∧ (∀ k, m.dom k = true → keyOk k ∧ valueOk (m.value k))) ∧ sizeCheck

def MapValue.cardinalityCheck {K V : Type} (m : MapValue K V) (candidates : List K) : Prop :=
  m.size = (candidates.map fun k => if m.dom k then (1 : Int) else 0).sum

def setRefines {K : Type} (dom : K → Bool) (elementOk : K → Prop) : Prop :=
  ∀ k, dom k = true → elementOk k

def MapValue.FixedDomain {K V : Type} [DecidableEq K] (m : MapValue K V) (keys : List K) : Prop :=
  (∀ k ∈ keys, m.dom k = true) ∧ (∀ k, m.dom k = decide (k ∈ keys)) ∧
    m.size = keyCount keys

end Talia
