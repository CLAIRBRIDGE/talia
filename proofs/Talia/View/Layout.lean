import Talia.Core

namespace Talia.Layout

structure Diagram where
  states : Nat
  initial : List Nat
  arrows : List (Nat × Nat)

def Diagram.toLSys (D : Diagram) : LSys (Fin D.states) Nat :=
  ⟨fun s => s.val ∈ D.initial, fun a k b => D.arrows[k]? = some (a.val, b.val)⟩

theorem Diagram.step_iff (D : Diagram) (a b : Fin D.states) (k : Nat) :
    D.toLSys.step a k b ↔ D.arrows[k]? = some (a.val, b.val) := Iff.rfl

def Diagram.Closed (D : Diagram) : Prop :=
  (∀ i ∈ D.initial, i < D.states) ∧ ∀ p ∈ D.arrows, p.1 < D.states ∧ p.2 < D.states

def Diagram.closedCheck (D : Diagram) : Bool :=
  D.initial.all (fun i => decide (i < D.states)) &&
    D.arrows.all fun p => decide (p.1 < D.states) && decide (p.2 < D.states)

theorem Diagram.closedCheck_iff (D : Diagram) : D.closedCheck = true ↔ D.Closed := by
  simp only [Diagram.closedCheck, Diagram.Closed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

theorem Diagram.arrow_step (D : Diagram) (h : D.Closed) (k : Nat) (f t : Nat) (hk : D.arrows[k]? = some (f, t)) :
    ∃ a b : Fin D.states, a.val = f ∧ b.val = t ∧ D.toLSys.step a k b := by
  have hm : (f, t) ∈ D.arrows := List.mem_of_getElem? hk
  obtain ⟨hf, ht⟩ := h.2 _ hm
  exact ⟨⟨f, hf⟩, ⟨t, ht⟩, rfl, rfl, hk⟩

inductive Item where
  | state (i : Nat)
  | pass
  | label (k : Nat)
  deriving DecidableEq, Repr

structure Layered where
  items : List Item
  slots : List (List Nat)
  chains : List (List Nat)
  reversed : List Bool
  returns : List Bool := []
  lanes : List Nat := []

def Layered.slot (L : Layered) (s : Nat) : List Nat := L.slots.getD s []

def pairs : List Nat → List (Nat × Nat)
  | a :: b :: l => (a, b) :: pairs (b :: l)
  | _ => []

def SlotsLayered (L : Layered) : Prop :=
  L.slots.flatten.Nodup ∧ (∀ i, i < L.items.length → i ∈ L.slots.flatten) ∧
    ∀ c ∈ L.chains, ∀ p ∈ pairs c, ∃ s, s + 1 < L.slots.length ∧ p.1 ∈ L.slot s ∧ p.2 ∈ L.slot (s + 1)

def slotsLayeredCheck (L : Layered) : Bool :=
  decide L.slots.flatten.Nodup && (List.range L.items.length).all (fun i => decide (i ∈ L.slots.flatten)) &&
    L.chains.all fun c => (pairs c).all fun p =>
      (List.range L.slots.length).any fun s =>
        decide (s + 1 < L.slots.length) && decide (p.1 ∈ L.slot s) && decide (p.2 ∈ L.slot (s + 1))

theorem slotsLayeredCheck_iff (L : Layered) : slotsLayeredCheck L = true ↔ SlotsLayered L := by
  simp only [slotsLayeredCheck, SlotsLayered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨nd, all⟩, ch⟩
    refine ⟨nd, all, fun c hc p hp => ?_⟩
    obtain ⟨s, _, ⟨⟨h1, h2⟩, h3⟩⟩ := ch c hc p hp
    exact ⟨s, h1, h2, h3⟩
  · rintro ⟨nd, all, ch⟩
    refine ⟨⟨nd, all⟩, fun c hc p hp => ?_⟩
    obtain ⟨s, h1, h2, h3⟩ := ch c hc p hp
    exact ⟨s, by omega, ⟨h1, h2⟩, h3⟩

def stateItem (L : Layered) (i : Nat) : Option Nat :=
  (List.range L.items.length).find? fun j => decide (L.items[j]? = some (Item.state i))

def ends (D : Diagram) (L : Layered) (k : Nat) : Option (Nat × Nat) :=
  match D.arrows[k]? with
  | none => none
  | some (f, t) =>
    if L.returns.getD k false then none else if L.reversed.getD k false then some (t, f) else some (f, t)

def ChainsEnd (D : Diagram) (L : Layered) : Prop :=
  L.chains.length = D.arrows.length ∧ L.reversed.length = D.arrows.length ∧
    ∀ k, k < D.arrows.length → ∀ f t, ends D L k = some (f, t) →
      (f = t → L.chains.getD k [] = []) ∧
      (f ≠ t → (L.chains.getD k []).head? = stateItem L f ∧ (L.chains.getD k []).getLast? = stateItem L t ∧
        (stateItem L f).isSome)

def chainsEndCheck (D : Diagram) (L : Layered) : Bool :=
  decide (L.chains.length = D.arrows.length) && decide (L.reversed.length = D.arrows.length) &&
    (List.range D.arrows.length).all fun k =>
      match ends D L k with
      | none => true
      | some (f, t) =>
        if f = t then decide (L.chains.getD k [] = [])
        else decide ((L.chains.getD k []).head? = stateItem L f) &&
          decide ((L.chains.getD k []).getLast? = stateItem L t) && (stateItem L f).isSome

theorem chainsEndCheck_iff (D : Diagram) (L : Layered) : chainsEndCheck D L = true ↔ ChainsEnd D L := by
  simp only [chainsEndCheck, ChainsEnd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, fun k hk f t he => ?_⟩
    have hk' := h k hk
    rw [he] at hk'
    by_cases eq : f = t
    · simp only [eq, if_true, decide_eq_true_eq] at hk'
      exact ⟨fun _ => hk', fun ne => absurd eq ne⟩
    · simp only [eq, if_false, Bool.and_eq_true, decide_eq_true_eq] at hk'
      exact ⟨fun e => absurd e eq, fun _ => ⟨hk'.1.1, hk'.1.2, hk'.2⟩⟩
  · rintro ⟨h1, h2, h⟩
    refine ⟨⟨h1, h2⟩, fun k hk => ?_⟩
    cases he : ends D L k with
    | none => rfl
    | some ft =>
      obtain ⟨f, t⟩ := ft
      have hk' := h k hk f t he
      by_cases eq : f = t
      · simp only [eq, if_true, decide_eq_true_eq]
        exact hk'.1 eq
      · simp only [eq, if_false, Bool.and_eq_true, decide_eq_true_eq]
        obtain ⟨a, b, c⟩ := hk'.2 eq
        exact ⟨⟨a, b⟩, c⟩

def ItemsNamed (L : Layered) : Prop :=
  (∀ u ∈ L.slots.flatten, u < L.items.length) ∧ ∀ c ∈ L.chains, ∀ u ∈ c, u < L.items.length

instance (L : Layered) : Decidable (ItemsNamed L) := by
  unfold ItemsNamed
  infer_instance

def WellLayered (L : Layered) : Prop := SlotsLayered L ∧ ItemsNamed L

def wellLayeredCheck (L : Layered) : Bool := slotsLayeredCheck L && decide (ItemsNamed L)

theorem wellLayeredCheck_iff (L : Layered) : wellLayeredCheck L = true ↔ WellLayered L := by
  simp only [wellLayeredCheck, WellLayered, Bool.and_eq_true, slotsLayeredCheck_iff, decide_eq_true_eq]

def InOneChain (L : Layered) (j : Nat) : Prop :=
  ((List.range L.chains.length).filter fun k => decide (j ∈ L.chains.getD k [])).length = 1

def ItemFits (D : Diagram) (L : Layered) (j : Nat) : Item → Prop
  | .state i => i < D.states ∧ ∀ j', j' < L.items.length → L.items[j']? = some (.state i) → j' = j
  | .label k => k < D.arrows.length ∧ j ∈ L.chains.getD k [] ∧ InOneChain L j
  | .pass => InOneChain L j

instance (D : Diagram) (L : Layered) (j : Nat) (it : Item) : Decidable (ItemFits D L j it) := by
  cases it <;> unfold ItemFits <;> unfold InOneChain <;> infer_instance

def ItemAt (D : Diagram) (L : Layered) (j : Nat) : Prop :=
  match L.items[j]? with
  | some it => ItemFits D L j it
  | none => False

instance (D : Diagram) (L : Layered) (j : Nat) : Decidable (ItemAt D L j) := by
  unfold ItemAt
  split <;> infer_instance

def OwnItems (D : Diagram) (L : Layered) : Prop :=
  (∀ j, j < L.items.length → ItemAt D L j) ∧
  (∀ k, k < L.chains.length → ∀ u ∈ ((L.chains.getD k []).drop 1).dropLast,
    L.items[u]? = some .pass ∨ L.items[u]? = some (.label k)) ∧
  ∀ i, i < D.states → (stateItem L i).isSome = true

instance (D : Diagram) (L : Layered) : Decidable (OwnItems D L) := by
  unfold OwnItems
  infer_instance

def slotOfItem (L : Layered) (u : Nat) : Option Nat :=
  (List.range L.slots.length).find? fun s => decide (u ∈ L.slot s)

def GoesBack (L : Layered) (f t : Nat) : Prop :=
  match (stateItem L f).bind (slotOfItem L), (stateItem L t).bind (slotOfItem L) with
  | some a, some b => b < a
  | _, _ => False

instance (L : Layered) (f t : Nat) : Decidable (GoesBack L f t) := by
  unfold GoesBack
  split <;> infer_instance

def ArrowFits (D : Diagram) (L : Layered) (k : Nat) : Prop :=
  match D.arrows[k]? with
  | none => True
  | some (f, t) =>
    L.returns.getD k false = (L.reversed.getD k false && decide (f ≠ t)) ∧
    (L.returns.getD k false = true → L.chains.getD k [] = [] ∧ 1 ≤ L.lanes.getD k 0 ∧ GoesBack L f t)

instance (D : Diagram) (L : Layered) (k : Nat) : Decidable (ArrowFits D L k) := by
  unfold ArrowFits
  split <;> infer_instance

def ReturnsFit (D : Diagram) (L : Layered) : Prop := ∀ k, k < D.arrows.length → ArrowFits D L k

instance (D : Diagram) (L : Layered) : Decidable (ReturnsFit D L) := by
  unfold ReturnsFit
  infer_instance

def Represents (D : Diagram) (L : Layered) : Prop := ChainsEnd D L ∧ OwnItems D L ∧ ReturnsFit D L

def representsCheck (D : Diagram) (L : Layered) : Bool :=
  chainsEndCheck D L && decide (OwnItems D L) && decide (ReturnsFit D L)

theorem representsCheck_iff (D : Diagram) (L : Layered) : representsCheck D L = true ↔ Represents D L := by
  simp only [representsCheck, Represents, Bool.and_eq_true, chainsEndCheck_iff, decide_eq_true_eq, and_assoc]

def WellFormed (D : Diagram) (L : Layered) : Prop := D.Closed ∧ WellLayered L ∧ Represents D L

def wellFormedCheck (D : Diagram) (L : Layered) : Bool := D.closedCheck && wellLayeredCheck L && representsCheck D L

theorem wellFormedCheck_iff (D : Diagram) (L : Layered) : wellFormedCheck D L = true ↔ WellFormed D L := by
  simp only [wellFormedCheck, WellFormed, Bool.and_eq_true, Diagram.closedCheck_iff, wellLayeredCheck_iff,
    representsCheck_iff, and_assoc]

def oneArrow : Diagram := { states := 2, initial := [0], arrows := [(0, 1)] }

def withLabel : Layered :=
  { items := [.state 0, .label 0, .state 1], slots := [[0], [1], [2]], chains := [[0, 1, 2]], reversed := [false] }

theorem withLabel_wellFormed : wellFormedCheck oneArrow withLabel = true := by decide

def noItem : Layered :=
  { items := [.state 0, .state 1], slots := [[0], [99], [1]], chains := [[0, 99, 1]], reversed := [false] }

theorem noItem_refused : wellFormedCheck oneArrow noItem = false := by decide

def throughState : Layered :=
  { items := [.state 0, .state 1, .state 2], slots := [[0], [1], [2]], chains := [[0, 1, 2]], reversed := [false] }

theorem throughState_refused :
    wellFormedCheck { states := 3, initial := [0], arrows := [(0, 2)] } throughState = false := by decide

def strangerState : Layered :=
  { items := [.state 0, .pass, .state 1, .state 7], slots := [[0, 3], [1], [2]], chains := [[0, 1, 2]],
    reversed := [false] }

theorem strangerState_refused : wellFormedCheck oneArrow strangerState = false := by decide

def strangerLabel : Layered :=
  { items := [.state 0, .label 42, .state 1], slots := [[0], [1], [2]], chains := [[0, 1, 2]], reversed := [false] }

theorem strangerLabel_refused : wellFormedCheck oneArrow strangerLabel = false := by decide

def emptyLayout : Layered := { items := [], slots := [], chains := [[]], reversed := [false] }

theorem emptyLayout_refused : wellFormedCheck oneArrow emptyLayout = false := by decide

def twoWays : Diagram := { states := 2, initial := [0], arrows := [(0, 1), (1, 0)] }

def withReturn : Layered :=
  { items := [.state 0, .state 1], slots := [[0], [1]], chains := [[0, 1], []], reversed := [false, true],
    returns := [false, true], lanes := [0, 1] }

theorem withReturn_wellFormed : wellFormedCheck twoWays withReturn = true := by decide

theorem strangerReturn_refused :
    wellFormedCheck { states := 2, initial := [0], arrows := [(0, 1), (1, 7)] } withReturn = false := by decide

def forwardAsReturn : Layered :=
  { items := [.state 0, .state 1], slots := [[0], [1]], chains := [[]], reversed := [true], returns := [true],
    lanes := [1] }

theorem forwardAsReturn_refused : wellFormedCheck oneArrow forwardAsReturn = false := by decide

def returnUnmarked : Layered :=
  { items := [.state 0, .state 1], slots := [[0], [1]], chains := [[0, 1], []], reversed := [false, true],
    returns := [false, false], lanes := [0, 1] }

theorem returnUnmarked_refused : wellFormedCheck twoWays returnUnmarked = false := by decide

def pos : List Nat → Nat → Nat
  | [], _ => 0
  | b :: l, a => if b = a then 0 else pos l a + 1

def crosses (up down : List Nat) (p q : Nat × Nat) : Bool :=
  (decide (pos up p.1 < pos up q.1) && decide (pos down q.2 < pos down p.2)) ||
    (decide (pos up q.1 < pos up p.1) && decide (pos down p.2 < pos down q.2))

def count (up down : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: rest => rest.countP (crosses up down p) + count up down rest

def Layered.gap (L : Layered) (s : Nat) : List (Nat × Nat) :=
  (L.chains.flatMap pairs).filter fun p => decide (p.1 ∈ L.slot s) && decide (p.2 ∈ L.slot (s + 1))

def Layered.beside (L : Layered) (s : Nat) (order : List Nat) : Nat :=
  (match s with
    | 0 => 0
    | s' + 1 => count (L.slot s') order (L.gap s')) + count order (L.slot (s + 1)) (L.gap s)

def Layered.gapBefore (L : Layered) : Nat → List (Nat × Nat)
  | 0 => []
  | s' + 1 => L.gap s'

def Layered.besideIn (L : Layered) (s : Nat) (before after : List (Nat × Nat)) (order : List Nat) : Nat :=
  (match s with
    | 0 => 0
    | s' + 1 => count (L.slot s') order before) + count order (L.slot (s + 1)) after

theorem Layered.beside_eq (L : Layered) (s : Nat) (order : List Nat) :
    L.beside s order = L.besideIn s (L.gapBefore s) (L.gap s) order := by
  cases s <;> rfl

def Layered.total (L : Layered) : Nat :=
  ((List.range L.slots.length).map fun s => count (L.slot s) (L.slot (s + 1)) (L.gap s)).sum

def swapAt : List Nat → Nat → List Nat
  | a :: b :: rest, 0 => b :: a :: rest
  | a :: rest, j + 1 => a :: swapAt rest j
  | l, _ => l

def NoRemovable (L : Layered) : Prop :=
  ∀ s, s < L.slots.length → ∀ j, j + 1 < (L.slot s).length →
    L.beside s (L.slot s) ≤ L.beside s (swapAt (L.slot s) j)

def swapFindings (L : Layered) : List (Nat × Nat) :=
  (List.range L.slots.length).flatMap fun s =>
    let before := L.gapBefore s
    let after := L.gap s
    let now := L.besideIn s before after (L.slot s)
    ((List.range ((L.slot s).length - 1)).filter fun j =>
      decide (L.besideIn s before after (swapAt (L.slot s) j) < now)).map fun j => (s, j)

theorem swapFindings_eq_nil_iff (L : Layered) : swapFindings L = [] ↔ NoRemovable L := by
  simp only [swapFindings, ← Layered.beside_eq, List.flatMap_eq_nil_iff, List.mem_range, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, decide_eq_true_eq, Nat.not_lt, NoRemovable]
  constructor
  · intro h s hs j hj
    exact h s hs j (by omega)
  · intro h s hs j hj
    exact h s hs j (by omega)

def insertions (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insertions a l).map (b :: ·)

def orders : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => (orders l).flatMap (insertions a)

theorem mem_insertions (a : Nat) : ∀ (l o : List Nat), o ∈ insertions a l ↔ ∃ p q, l = p ++ q ∧ o = p ++ a :: q
  | [], o => by
    simp only [insertions, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨p, q, h, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
      rfl
  | b :: l, o => by
    simp only [insertions, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨o', ho', rfl⟩)
      · exact ⟨[], b :: l, rfl, rfl⟩
      · obtain ⟨p, q, rfl, rfl⟩ := (mem_insertions a l o').mp ho'
        exact ⟨b :: p, q, rfl, rfl⟩
    · rintro ⟨p, q, h, rfl⟩
      cases p with
      | nil =>
        left
        simp only [List.nil_append] at h ⊢
        rw [h]
      | cons c p =>
        right
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨p ++ a :: q, (mem_insertions a (p ++ q) _).mpr ⟨p, q, rfl, rfl⟩, rfl⟩

theorem mem_orders : ∀ (l o : List Nat), o ∈ orders l ↔ o.Perm l
  | [], o => by
    simp only [orders, List.mem_singleton]
    exact ⟨fun h => h ▸ List.Perm.refl _, fun h => List.Perm.eq_nil h⟩
  | a :: l, o => by
    simp only [orders, List.mem_flatMap]
    constructor
    · rintro ⟨m, hm, ho⟩
      obtain ⟨p, q, rfl, rfl⟩ := (mem_insertions a m o).mp ho
      exact List.perm_middle.trans (List.Perm.cons a ((mem_orders l (p ++ q)).mp hm))
    · intro h
      have ha : a ∈ o := h.symm.mem_iff.mp List.mem_cons_self
      obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
      have hpq : (p ++ q).Perm l := (List.perm_cons a).mp (List.perm_middle.symm.trans h)
      exact ⟨p ++ q, (mem_orders l (p ++ q)).mpr hpq, (mem_insertions a (p ++ q) _).mpr ⟨p, q, rfl, rfl⟩⟩

def exactMax : Nat := 7

def LeastSmall (L : Layered) : Prop :=
  ∀ s, s < L.slots.length → (L.slot s).length ≤ exactMax →
    ∀ o, o.Perm (L.slot s) → L.beside s (L.slot s) ≤ L.beside s o

def lowerOrder (L : Layered) (s : Nat) : Bool :=
  let before := L.gapBefore s
  let after := L.gap s
  let now := L.besideIn s before after (L.slot s)
  (orders (L.slot s)).any fun o => decide (L.besideIn s before after o < now)

def minimumFindings (L : Layered) : List Nat :=
  (List.range L.slots.length).filter fun s => decide ((L.slot s).length ≤ exactMax) && lowerOrder L s

theorem minimumFindings_eq_nil_iff (L : Layered) : minimumFindings L = [] ↔ LeastSmall L := by
  simp only [minimumFindings, lowerOrder, ← Layered.beside_eq, List.filter_eq_nil_iff, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, LeastSmall, not_and, not_exists]
  constructor
  · intro h s hs hk o ho
    exact Nat.not_lt.mp (h s hs hk o ((mem_orders _ o).mpr ho))
  · intro h s hs hk o ho
    exact Nat.not_lt.mpr (h s hs hk o ((mem_orders _ o).mp ho))

def least (L : Layered) (s : Nat) : Nat :=
  let before := L.gapBefore s
  let after := L.gap s
  ((orders (L.slot s)).map (L.besideIn s before after)).foldl min (L.besideIn s before after (L.slot s))

theorem pos_map {f : Nat → Nat} (inj : ∀ a b, f a = f b → a = b) :
    ∀ (l : List Nat) (a : Nat), pos (l.map f) (f a) = pos l a
  | [], _ => rfl
  | b :: l, a => by
    simp only [List.map_cons, pos]
    by_cases h : b = a
    · simp [h]
    · have : f b ≠ f a := fun e => h (inj b a e)
      simp [h, this, pos_map inj l a]

theorem count_rename {f : Nat → Nat} (inj : ∀ a b, f a = f b → a = b) (up down : List Nat) :
    ∀ segs : List (Nat × Nat), count (up.map f) (down.map f) (segs.map fun p => (f p.1, f p.2)) = count up down segs
  | [] => rfl
  | p :: rest => by
    simp only [List.map_cons, count, count_rename inj up down rest, List.countP_map]
    congr 1
    apply List.countP_congr
    intro q _
    simp [Function.comp, crosses, pos_map inj]

end Talia.Layout
