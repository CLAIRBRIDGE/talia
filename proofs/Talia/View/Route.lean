import Talia.View.Layout

namespace Talia.Layout

abbrev Pt := Int × Int

structure Box where
  x0 : Int
  y0 : Int
  x1 : Int
  y1 : Int
  deriving DecidableEq, Repr

inductive Side where
  | l
  | r
  | t
  | b
  | f
  deriving DecidableEq, Repr

inductive Kind where
  | state
  | frame
  | dot
  deriving DecidableEq, Repr

structure End where
  side : Side
  state : Nat
  deriving DecidableEq, Repr

structure Route where
  points : List Pt
  out : End
  into : End
  tracks : List (Int × Nat)
  label : Option Box
  loop : Bool
  least : Nat
  changes : Nat := 0
  outSlot : Nat := 0
  inSlot : Nat := 0

structure Drawing where
  down : Bool
  nodes : List Box
  kinds : List Kind
  routes : List Route
  start : Option (List Pt)
  unrepaired : Nat
  size : Pt := (0, 0)
  dot : Option Pt := none
  lanesCount : Nat := 0
  knobs : List Int := []

def segs (ps : List Pt) : List (Pt × Pt) := ps.zip ps.tail

def level (s : Pt × Pt) : Prop := s.1.2 = s.2.2

def upright (s : Pt × Pt) : Prop := s.1.1 = s.2.1

instance (s : Pt × Pt) : Decidable (level s) := by unfold level; infer_instance

instance (s : Pt × Pt) : Decidable (upright s) := by unfold upright; infer_instance

def Drawing.lines (W : Drawing) : List (List Pt) := W.routes.map (·.points) ++ W.start.toList

def Drawing.line (W : Drawing) (i : Nat) : List Pt := W.lines.getD i []

def Drawing.route (W : Drawing) (k : Nat) : Route :=
  W.routes.getD k { points := [], out := ⟨.f, 0⟩, into := ⟨.f, 0⟩, tracks := [], label := none, loop := false, least := 0 }

def Drawing.node (W : Drawing) (n : Nat) : Box := W.nodes.getD n ⟨0, 0, 0, 0⟩

def Drawing.isState (W : Drawing) (n : Nat) : Prop := W.kinds.getD n .frame = .state

instance (W : Drawing) (n : Nat) : Decidable (W.isState n) := by unfold Drawing.isState; infer_instance

def meets (s : Pt × Pt) (b : Box) : Prop :=
  b.x0 + 1 < b.x1 - 1 ∧ b.y0 + 1 < b.y1 - 1 ∧
    if s.1.1 = s.2.1 then
      b.x0 + 1 < s.1.1 ∧ s.1.1 < b.x1 - 1 ∧ min s.1.2 s.2.2 < b.y1 - 1 ∧ max s.1.2 s.2.2 > b.y0 + 1
    else
      b.y0 + 1 < s.1.2 ∧ s.1.2 < b.y1 - 1 ∧ min s.1.1 s.2.1 < b.x1 - 1 ∧ max s.1.1 s.2.1 > b.x0 + 1

instance (s : Pt × Pt) (b : Box) : Decidable (meets s b) := by unfold meets; infer_instance

def Straight (W : Drawing) : Prop :=
  ∀ i, i < W.lines.length → ∀ s ∈ segs (W.line i), level s ∨ upright s

def slantedFindings (W : Drawing) : List Nat :=
  (List.range W.lines.length).filter fun i => !decide (∀ s ∈ segs (W.line i), level s ∨ upright s)

theorem slantedFindings_eq_nil_iff (W : Drawing) : slantedFindings W = [] ↔ Straight W := by
  simp only [slantedFindings, Straight, List.filter_eq_nil_iff, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, Decidable.not_not]

def Drawing.Blocks (W : Drawing) (i n : Nat) : Prop :=
  W.isState n ∨ (W.kinds.getD n .frame = .dot ∧ ¬ (i < W.routes.length ∧ (W.route i).out.state = n))

instance (W : Drawing) (i n : Nat) : Decidable (W.Blocks i n) := by unfold Drawing.Blocks; infer_instance

def ClearOfStates (W : Drawing) : Prop :=
  ∀ i, i < W.lines.length → ∀ n, n < W.nodes.length → W.Blocks i n → ∀ s ∈ segs (W.line i), ¬ meets s (W.node n)

def stateFindings (W : Drawing) : List (Nat × Nat) :=
  (List.range W.lines.length).flatMap fun i =>
    ((List.range W.nodes.length).filter fun n =>
      decide (W.Blocks i n) && !decide (∀ s ∈ segs (W.line i), ¬ meets s (W.node n))).map fun n => (i, n)

theorem stateFindings_eq_nil_iff (W : Drawing) : stateFindings W = [] ↔ ClearOfStates W := by
  simp only [stateFindings, ClearOfStates, List.flatMap_eq_nil_iff, List.mem_range, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_and, Decidable.not_not]

def ClearOfLabels (W : Drawing) : Prop :=
  ∀ k, k < W.routes.length → ∀ j, j < W.routes.length → j ≠ k → ∀ b, (W.route j).label = some b →
    ∀ s ∈ segs (W.route k).points, ¬ meets s b

def labelHit (W : Drawing) (k j : Nat) : Bool :=
  match (W.route j).label with
  | some b => decide (j ≠ k) && !decide (∀ s ∈ segs (W.route k).points, ¬ meets s b)
  | none => false

def labelFindings (W : Drawing) : List (Nat × Nat) :=
  (List.range W.routes.length).flatMap fun k =>
    ((List.range W.routes.length).filter fun j => labelHit W k j).map fun j => (k, j)

theorem labelFindings_eq_nil_iff (W : Drawing) : labelFindings W = [] ↔ ClearOfLabels W := by
  simp only [labelFindings, ClearOfLabels, List.flatMap_eq_nil_iff, List.mem_range, List.map_eq_nil_iff,
    List.filter_eq_nil_iff]
  constructor
  · intro h k hk j hj ne b hb
    have := h k hk j hj
    simp only [labelHit, hb, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      not_and, Decidable.not_not] at this
    exact this ne
  · intro h k hk j hj
    unfold labelHit
    cases hb : (W.route j).label with
    | none => simp
    | some b =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
        Decidable.not_not]
      exact fun ne => h k hk j hj ne b hb

structure Spacing where
  lane : Int
  between : Int

def distanceFloor : Int := 45

def Spacing.least (sp : Spacing) : Int := max distanceFloor (min sp.lane sp.between)

def repairGap : Int := 45

def overlap (a b c d : Int) : Int := min (max a b) (max c d) - max (min a b) (min c d)

def gap (a b : Int) : Int := if a ≤ b then b - a else a - b

def Close (d : Int) (s s' : Pt × Pt) : Prop :=
  if s.1.1 = s.2.1 ∧ s'.1.1 = s'.2.1 then
    0 < overlap s.1.2 s.2.2 s'.1.2 s'.2.2 ∧ gap s.1.1 s'.1.1 < d
  else if s.1.2 = s.2.2 ∧ s'.1.2 = s'.2.2 then
    0 < overlap s.1.1 s.2.1 s'.1.1 s'.2.1 ∧ gap s.1.2 s'.1.2 < d
  else False

instance (d : Int) (s s' : Pt × Pt) : Decidable (Close d s s') := by unfold Close; infer_instance

def Apart (sp : Spacing) (W : Drawing) : Prop :=
  ∀ i j, i < j → j < W.lines.length →
    ∀ s ∈ segs (W.line i), ∀ s' ∈ segs (W.line j), ¬ Close sp.least s s'

def tooClose (sp : Spacing) (W : Drawing) (i j : Nat) : Bool :=
  decide (i < j) && !decide (∀ s ∈ segs (W.line i), ∀ s' ∈ segs (W.line j), ¬ Close sp.least s s')

def nearFindings (sp : Spacing) (W : Drawing) : List (Nat × Nat) :=
  (List.range W.lines.length).flatMap fun i =>
    ((List.range W.lines.length).filter fun j => tooClose sp W i j).map fun j => (i, j)

theorem nearFindings_eq_nil_iff (sp : Spacing) (W : Drawing) : nearFindings sp W = [] ↔ Apart sp W := by
  unfold nearFindings Apart
  simp only [List.flatMap_eq_nil_iff, List.mem_range, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    tooClose, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
    Decidable.not_not]
  constructor
  · intro h i j hij hj
    exact h i (by omega) j hj hij
  · intro h i _ j hj hij
    exact h i j hij hj

def NoSharedStretch (W : Drawing) : Prop :=
  ∀ i j, i < j → j < W.lines.length → ∀ s ∈ segs (W.line i), ∀ s' ∈ segs (W.line j), ¬ Close 1 s s'

def shareStretch (W : Drawing) (i j : Nat) : Bool :=
  decide (i < j) && !decide (∀ s ∈ segs (W.line i), ∀ s' ∈ segs (W.line j), ¬ Close 1 s s')

def sharedFindings (W : Drawing) : List (Nat × Nat) :=
  (List.range W.lines.length).flatMap fun i =>
    ((List.range W.lines.length).filter fun j => shareStretch W i j).map fun j => (i, j)

theorem sharedFindings_eq_nil_iff (W : Drawing) : sharedFindings W = [] ↔ NoSharedStretch W := by
  simp only [sharedFindings, NoSharedStretch, List.flatMap_eq_nil_iff, List.mem_range, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, shareStretch, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_and, Decidable.not_not]
  constructor
  · intro h i j hij hj
    exact h i (by omega) j hj hij
  · intro h i _ j hj hij
    exact h i j hij hj

def runAt (W : Drawing) (i a : Nat) : Pt × Pt := (segs (W.line i)).getD a ((0, 0), (0, 0))

def SelfPair (sp : Spacing) (W : Drawing) (i a b : Nat) : Prop :=
  ¬ Close 1 (runAt W i a) (runAt W i b) ∧ (a + 1 < b → ¬ Close sp.least (runAt W i a) (runAt W i b))

instance (sp : Spacing) (W : Drawing) (i a b : Nat) : Decidable (SelfPair sp W i a b) := by
  unfold SelfPair; infer_instance

def SelfApart (sp : Spacing) (W : Drawing) : Prop :=
  ∀ i, i < W.lines.length → ∀ a, a < (segs (W.line i)).length → ∀ b, b < (segs (W.line i)).length → a < b →
    SelfPair sp W i a b

def selfFindings (sp : Spacing) (W : Drawing) : List (Nat × Nat × Nat) :=
  (List.range W.lines.length).flatMap fun i =>
    (List.range (segs (W.line i)).length).flatMap fun a =>
      ((List.range (segs (W.line i)).length).filter fun b =>
        decide (a < b) && !decide (SelfPair sp W i a b)).map fun b => (i, a, b)

theorem selfFindings_eq_nil_iff (sp : Spacing) (W : Drawing) : selfFindings sp W = [] ↔ SelfApart sp W := by
  simp only [selfFindings, SelfApart, List.flatMap_eq_nil_iff, List.mem_range, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_and, Decidable.not_not]

def Drawing.far (W : Drawing) : Side := if W.down then .b else .r

def Drawing.near (W : Drawing) : Side := if W.down then .t else .l

def Drawing.maj (W : Drawing) (p : Pt) : Int := if W.down then p.2 else p.1

def Drawing.mnr (W : Drawing) (p : Pt) : Int := if W.down then p.1 else p.2

def slotOfState (L : Layered) (i : Nat) : Option Nat := (stateItem L i).bind (slotOfItem L)

inductive Next where
  | fin (x : Int)
  | inf
  deriving DecidableEq, Repr

def NextLe : Next → Next → Prop
  | .fin x, .fin y => x ≤ y
  | .fin _, .inf => True
  | .inf, .fin _ => False
  | .inf, .inf => True

instance (a b : Next) : Decidable (NextLe a b) := by
  cases a <;> cases b <;> unfold NextLe <;> infer_instance

structure EndAt where
  state : Nat
  side : Side
  port : Int
  next : Next
  deriving DecidableEq, Repr

def nextOf (W : Drawing) (ch : Int) (tr : Option (Int × Nat)) (port : Int) : List Pt → Next
  | _ :: p1 :: p2 :: _ => if tr.map (·.1) = some ch ∧ W.maj p1 = W.maj p2 then .fin (W.mnr p2) else .fin port
  | _ => .fin port

def endAt (W : Drawing) (L : Layered) (k : Nat) (isOut : Bool) : Option EndAt :=
  let r := W.route k
  let e := if isOut then r.out else r.into
  if e.side = W.far ∨ e.side = W.near then
    match slotOfState L e.state with
    | none => none
    | some s =>
      let ch : Int := if e.side = W.far then (s : Int) else (s : Int) - 1
      let pts := if isOut then r.points else r.points.reverse
      let tr := if isOut then r.tracks.head? else r.tracks.getLast?
      match pts with
      | [] => none
      | p0 :: _ =>
        let port := W.mnr p0
        some ⟨e.state, e.side, port,
          if L.returns.getD k false = true ∧ isOut = false then .inf else nextOf W ch tr port pts⟩
  else none

def sideEnds (W : Drawing) (L : Layered) : List EndAt :=
  (List.range W.routes.length).flatMap fun k =>
    if (W.route k).loop = true ∨ (W.route k).points.length < 2 then [] else [true, false].filterMap (endAt W L k)

def OrderedEnds (W : Drawing) (L : Layered) : Prop :=
  ∀ a ∈ sideEnds W L, ∀ b ∈ sideEnds W L, a.state = b.state → a.side = b.side → a.port < b.port → NextLe a.next b.next

def orderFindings (W : Drawing) (L : Layered) : List (EndAt × EndAt) :=
  (sideEnds W L).flatMap fun a =>
    ((sideEnds W L).filter fun b =>
      decide (a.state = b.state) && decide (a.side = b.side) && decide (a.port < b.port) &&
        !decide (NextLe a.next b.next)).map fun b => (a, b)

theorem orderFindings_eq_nil_iff (W : Drawing) (L : Layered) : orderFindings W L = [] ↔ OrderedEnds W L := by
  simp only [orderFindings, OrderedEnds, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_and, Decidable.not_not, and_imp]

def SidesFit (W : Drawing) (L : Layered) (k : Nat) : Prop :=
  let r := W.route k
  if r.loop = true then r.out.side = .r ∧ r.into.side = .t
  else if L.returns.getD k false = true then
    r.out.side = (if W.down then .r else .b) ∧ r.into.side = W.near
  else (r.out.side = W.far ∨ r.out.side = .f) ∧ r.into.side = W.near

instance (W : Drawing) (L : Layered) (k : Nat) : Decidable (SidesFit W L k) := by
  unfold SidesFit; infer_instance

def SidesByDirection (W : Drawing) (L : Layered) : Prop := ∀ k, k < W.routes.length → SidesFit W L k

def sideFindings (W : Drawing) (L : Layered) : List Nat :=
  (List.range W.routes.length).filter fun k => !decide (SidesFit W L k)

theorem sideFindings_eq_nil_iff (W : Drawing) (L : Layered) : sideFindings W L = [] ↔ SidesByDirection W L := by
  simp only [sideFindings, SidesByDirection, List.filter_eq_nil_iff, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, Decidable.not_not]

def drawnChanges (W : Drawing) (r : Route) : Nat :=
  (segs r.points).countP fun s => decide (W.maj s.1 = W.maj s.2 ∧ W.mnr s.1 ≠ W.mnr s.2)

def splitJogs (r : Route) : Nat := (r.tracks.zip r.tracks.tail).countP fun p => decide (p.1.1 = p.2.1)

def BendsAsLeast (W : Drawing) (L : Layered) : Prop :=
  ∀ k, k < W.routes.length → L.returns.getD k false = false → (W.route k).loop = false →
    drawnChanges W (W.route k) = (W.route k).least + splitJogs (W.route k)

def bendFindings (W : Drawing) (L : Layered) : List Nat :=
  (List.range W.routes.length).filter fun k =>
    decide (L.returns.getD k false = false) && decide ((W.route k).loop = false) &&
      !decide (drawnChanges W (W.route k) = (W.route k).least + splitJogs (W.route k))

theorem bendFindings_eq_nil_iff (W : Drawing) (L : Layered) : bendFindings W L = [] ↔ BendsAsLeast W L := by
  simp only [bendFindings, BendsAsLeast, List.filter_eq_nil_iff, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_and, Decidable.not_not, and_imp]

def span (D : Diagram) (L : Layered) (W : Drawing) (k : Nat) : Option (Int × Int) :=
  match D.arrows[k]? with
  | none => none
  | some (f, t) =>
    match slotOfState L f, slotOfState L t with
    | some ss, some st =>
      let straight : Int := if (W.route k).tracks.head?.map (·.1) = some ((ss : Int) - 1) then 0 else 1
      some (2 * ((st : Int) - 1), 2 * ((ss : Int) - 1) + straight)
    | _, _ => none

def Inside (a b : Int × Int) : Prop := b.1 ≤ a.1 ∧ a.2 ≤ b.2 ∧ a ≠ b

def LanePair (D : Diagram) (L : Layered) (W : Drawing) (a b : Nat) : Prop :=
  match span D L W a, span D L W b with
  | some sa, some sb => Inside sa sb → L.lanes.getD a 0 < L.lanes.getD b 0
  | _, _ => True

instance (D : Diagram) (L : Layered) (W : Drawing) (a b : Nat) : Decidable (LanePair D L W a b) := by
  unfold LanePair Inside; split <;> infer_instance

def isReturn (L : Layered) (k : Nat) : Bool := L.returns.getD k false

def ReturnLanes (D : Diagram) (L : Layered) (W : Drawing) : Prop :=
  ∀ a, a < W.routes.length → ∀ b, b < W.routes.length → isReturn L a = true → isReturn L b = true →
    LanePair D L W a b

def laneFindings (D : Diagram) (L : Layered) (W : Drawing) : List (Nat × Nat) :=
  (List.range W.routes.length).flatMap fun a =>
    ((List.range W.routes.length).filter fun b =>
      isReturn L a && isReturn L b && !decide (LanePair D L W a b)).map fun b => (a, b)

theorem laneFindings_eq_nil_iff (D : Diagram) (L : Layered) (W : Drawing) :
    laneFindings D L W = [] ↔ ReturnLanes D L W := by
  simp only [laneFindings, ReturnLanes, List.flatMap_eq_nil_iff, List.mem_range, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and, Decidable.not_not, and_imp]

def crossesAt (h v : Pt × Pt) : Prop :=
  h.1.2 = h.2.2 ∧ v.1.1 = v.2.1 ∧ min h.1.1 h.2.1 < v.1.1 ∧ v.1.1 < max h.1.1 h.2.1 ∧
    min v.1.2 v.2.2 < h.1.2 ∧ h.1.2 < max v.1.2 v.2.2

instance (h v : Pt × Pt) : Decidable (crossesAt h v) := by unfold crossesAt; infer_instance

def crossings (p q : List Pt) : Nat :=
  ((segs p).flatMap fun s => (segs q).map fun s' => (s, s')).countP fun c =>
    decide (crossesAt c.1 c.2 ∨ crossesAt c.2 c.1)

def Interleave (a b : Int × Int) : Prop := a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2

def Separate (a b : Int × Int) : Prop :=
  a.2 < b.1 ∨ b.2 < a.1 ∨ (b.1 < a.1 ∧ a.2 < b.2) ∨ (a.1 < b.1 ∧ b.2 < a.2)

def CrossPair (D : Diagram) (L : Layered) (W : Drawing) (a b : Nat) : Prop :=
  match span D L W a, span D L W b with
  | some sa, some sb =>
    ((Interleave sa sb ∨ Interleave sb sa) → crossings (W.route a).points (W.route b).points = 1) ∧
      (Separate sa sb → crossings (W.route a).points (W.route b).points = 0)
  | _, _ => True

instance (D : Diagram) (L : Layered) (W : Drawing) (a b : Nat) : Decidable (CrossPair D L W a b) := by
  unfold CrossPair Interleave Separate; split <;> infer_instance

def ReturnsCross (D : Diagram) (L : Layered) (W : Drawing) : Prop :=
  ∀ a, a < W.routes.length → ∀ b, b < W.routes.length → a < b → isReturn L a = true → isReturn L b = true →
    CrossPair D L W a b

def crossFindings (D : Diagram) (L : Layered) (W : Drawing) : List (Nat × Nat) :=
  (List.range W.routes.length).flatMap fun a =>
    ((List.range W.routes.length).filter fun b =>
      decide (a < b) && isReturn L a && isReturn L b && !decide (CrossPair D L W a b)).map fun b => (a, b)

theorem crossFindings_eq_nil_iff (D : Diagram) (L : Layered) (W : Drawing) :
    crossFindings D L W = [] ↔ ReturnsCross D L W := by
  simp only [crossFindings, ReturnsCross, List.flatMap_eq_nil_iff, List.mem_range, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_and, Decidable.not_not, and_imp]

def sizeMax : Int := 2147483647

def Drawing.Within (W : Drawing) (p : Pt) : Prop := 0 ≤ p.1 ∧ p.1 ≤ W.size.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ W.size.2

instance (W : Drawing) (p : Pt) : Decidable (W.Within p) := by unfold Drawing.Within; infer_instance

def Drawing.BoxWithin (W : Drawing) (b : Box) : Prop := W.Within (b.x0, b.y0) ∧ W.Within (b.x1, b.y1)

instance (W : Drawing) (b : Box) : Decidable (W.BoxWithin b) := by unfold Drawing.BoxWithin; infer_instance

def Drawing.LabelWithin (W : Drawing) (k : Nat) : Prop :=
  match (W.route k).label with
  | some b => W.BoxWithin b
  | none => True

instance (W : Drawing) (k : Nat) : Decidable (W.LabelWithin k) := by
  unfold Drawing.LabelWithin; split <;> infer_instance

def Drawing.DotWithin (W : Drawing) : Prop :=
  match W.dot with
  | some d => W.Within d
  | none => True

instance (W : Drawing) : Decidable W.DotWithin := by unfold Drawing.DotWithin; split <;> infer_instance

def InsideDrawing (W : Drawing) : Prop :=
  W.size.1 ≤ sizeMax ∧ W.size.2 ≤ sizeMax ∧ (∀ n, n < W.nodes.length → W.BoxWithin (W.node n)) ∧
    (∀ i, i < W.lines.length → ∀ p ∈ W.line i, W.Within p) ∧
    (∀ k, k < W.routes.length → W.LabelWithin k) ∧ W.DotWithin

inductive Outside where
  | size
  | node (n : Nat)
  | line (i : Nat)
  | label (k : Nat)
  | dot
  deriving DecidableEq, Repr

def insideFindings (W : Drawing) : List Outside :=
  (if W.size.1 ≤ sizeMax ∧ W.size.2 ≤ sizeMax then [] else [.size]) ++
    ((List.range W.nodes.length).filter fun n => !decide (W.BoxWithin (W.node n))).map .node ++
    ((List.range W.lines.length).filter fun i => !decide (∀ p ∈ W.line i, W.Within p)).map .line ++
    ((List.range W.routes.length).filter fun k => !decide (W.LabelWithin k)).map .label ++
    (if W.DotWithin then [] else [.dot])

theorem insideFindings_eq_nil_iff (W : Drawing) : insideFindings W = [] ↔ InsideDrawing W := by
  unfold insideFindings InsideDrawing
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_range,
    Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨?_, ?_, h2, h3, h4, ?_⟩
    · by_cases h : W.size.1 ≤ sizeMax ∧ W.size.2 ≤ sizeMax
      · exact h.1
      · simp [h] at h1
    · by_cases h : W.size.1 ≤ sizeMax ∧ W.size.2 ≤ sizeMax
      · exact h.2
      · simp [h] at h1
    · by_cases h : W.DotWithin
      · exact h
      · simp [h] at h5
  · rintro ⟨s1, s2, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨by simp [s1, s2], h2⟩, h3⟩, h4⟩, by simp [h5]⟩

def onSide (b : Box) : Side → Pt → Prop
  | .l, p => p.1 = b.x0 ∧ b.y0 ≤ p.2 ∧ p.2 ≤ b.y1
  | .r, p => p.1 = b.x1 ∧ b.y0 ≤ p.2 ∧ p.2 ≤ b.y1
  | .t, p => p.2 = b.y0 ∧ b.x0 ≤ p.1 ∧ p.1 ≤ b.x1
  | .b, p => p.2 = b.y1 ∧ b.x0 ≤ p.1 ∧ p.1 ≤ b.x1
  | .f, p => p = (b.x0, b.y0) ∧ b.x0 = b.x1 ∧ b.y0 = b.y1

instance (b : Box) (sd : Side) (p : Pt) : Decidable (onSide b sd p) := by
  cases sd <;> unfold onSide <;> infer_instance

def EndsOn (b0 : Box) (s0 : Side) (b1 : Box) (s1 : Side) (ps : List Pt) : Prop :=
  match ps.head?, ps.getLast? with
  | some p, some q => onSide b0 s0 p ∧ onSide b1 s1 q
  | _, _ => False

instance (b0 : Box) (s0 : Side) (b1 : Box) (s1 : Side) (ps : List Pt) : Decidable (EndsOn b0 s0 b1 s1 ps) := by
  unfold EndsOn; split <;> infer_instance

def LabelSized (r : Route) : Prop :=
  match r.label with
  | some b => b.x0 < b.x1 ∧ b.y0 < b.y1
  | none => True

instance (r : Route) : Decidable (LabelSized r) := by unfold LabelSized; split <;> infer_instance

def RouteFits (D : Diagram) (W : Drawing) (k : Nat) : Prop :=
  match D.arrows[k]? with
  | none => True
  | some (f, t) =>
    let r := W.route k
    r.out.state = f ∧ r.into.state = t ∧ W.isState t ∧ r.loop = decide (f = t) ∧ 2 ≤ r.points.length ∧
      (r.out.side = .f ↔ W.kinds.getD f .state = .frame) ∧ r.into.side ≠ .f ∧
      (∀ s ∈ segs r.points, s.1 ≠ s.2) ∧ EndsOn (W.node f) r.out.side (W.node t) r.into.side r.points ∧
      r.changes = r.least ∧ LabelSized r

instance (D : Diagram) (W : Drawing) (k : Nat) : Decidable (RouteFits D W k) := by
  unfold RouteFits; split <;> infer_instance

def startGap : Int := 70

def StartFits (D : Diagram) (W : Drawing) : Prop :=
  match W.start with
  | none => True
  | some s =>
    W.kinds.all (fun k => decide (k ≠ .dot)) = true ∧ (∀ g ∈ segs s, g.1 ≠ g.2) ∧
      match W.dot, s.head?, s.getLast? with
      | some d, some p, some q =>
        p = (if W.down then (d.1, d.2 + startGap) else (d.1 + startGap, d.2)) ∧
          ∃ i ∈ D.initial, onSide (W.node i) W.near q
      | _, _, _ => False

instance (D : Diagram) (W : Drawing) : Decidable (StartFits D W) := by
  unfold StartFits; split
  · infer_instance
  · split <;> infer_instance

def slotEnds (W : Drawing) : List (Nat × Side × Nat × Int) :=
  (List.range W.routes.length).flatMap fun k =>
    let r := W.route k
    match r.points.head?, r.points.getLast? with
    | some p, some q => [(r.out.state, r.out.side, r.outSlot, W.mnr p), (r.into.state, r.into.side, r.inSlot, W.mnr q)]
    | _, _ => []

def slotEnd (W : Drawing) (i : Nat) : Nat × Side × Nat × Int := (slotEnds W).getD i (0, .f, 0, 0)

def SlotPair (a b : Nat × Side × Nat × Int) : Prop :=
  a.1 = b.1 → a.2.1 = b.2.1 → a.2.2.1 ≠ b.2.2.1 ∧ (a.2.2.1 < b.2.2.1 → a.2.2.2 ≤ b.2.2.2)

instance (a b : Nat × Side × Nat × Int) : Decidable (SlotPair a b) := by unfold SlotPair; infer_instance

def SlotsOrdered (W : Drawing) : Prop :=
  ∀ i, i < (slotEnds W).length → ∀ j, j < (slotEnds W).length → i ≠ j → SlotPair (slotEnd W i) (slotEnd W j)

instance (W : Drawing) : Decidable (SlotsOrdered W) := by unfold SlotsOrdered; infer_instance

def maxReturnLane (L : Layered) (n : Nat) : Nat :=
  ((List.range n).map fun k => if L.returns.getD k false then L.lanes.getD k 0 else 0).foldl max 0

def WellRouted (D : Diagram) (L : Layered) (W : Drawing) : Prop :=
  W.routes.length = D.arrows.length ∧ W.nodes.length = D.states ∧ W.kinds.length = D.states ∧
    (W.kinds.filter fun k => decide (k = .dot)).length ≤ 1 ∧ W.lanesCount = maxReturnLane L W.routes.length ∧
    StartFits D W ∧ SlotsOrdered W ∧ ∀ k, k < D.arrows.length → RouteFits D W k

instance (D : Diagram) (L : Layered) (W : Drawing) : Decidable (WellRouted D L W) := by
  unfold WellRouted; infer_instance

def wellRoutedCheck (D : Diagram) (L : Layered) (W : Drawing) : Bool := decide (WellRouted D L W)

theorem wellRoutedCheck_iff (D : Diagram) (L : Layered) (W : Drawing) :
    wellRoutedCheck D L W = true ↔ WellRouted D L W :=
  decide_eq_true_iff

def knobRanges : List (Int × Int) :=
  [(80, 3200), (80, 360), (100, 220), (120, 260), (60, 260), (40, 240), (40, 300), (0, 160), (8, 35)]

def KnobsFit (W : Drawing) : Prop :=
  W.knobs.length = knobRanges.length ∧
    ∀ i, i < knobRanges.length → (knobRanges.getD i (0, 0)).1 ≤ W.knobs.getD i 0 ∧
      W.knobs.getD i 0 ≤ (knobRanges.getD i (0, 0)).2

instance (W : Drawing) : Decidable (KnobsFit W) := by unfold KnobsFit; infer_instance

def knobsCheck (W : Drawing) : Bool := decide (KnobsFit W)

theorem knobsCheck_iff (W : Drawing) : knobsCheck W = true ↔ KnobsFit W := decide_eq_true_iff

def boxesMeet (a b : Box) : Prop := a.x0 < b.x1 ∧ b.x0 < a.x1 ∧ a.y0 < b.y1 ∧ b.y0 < a.y1

instance (a b : Box) : Decidable (boxesMeet a b) := by unfold boxesMeet; infer_instance

def LabelOff (W : Drawing) (k m : Nat) : Prop :=
  match (W.route k).label with
  | some b => W.isState m → ¬ boxesMeet b (W.node m)
  | none => True

instance (W : Drawing) (k m : Nat) : Decidable (LabelOff W k m) := by unfold LabelOff; split <;> infer_instance

def LabelsApart (W : Drawing) (k j : Nat) : Prop :=
  match (W.route k).label, (W.route j).label with
  | some a, some b => ¬ boxesMeet a b
  | _, _ => True

instance (W : Drawing) (k j : Nat) : Decidable (LabelsApart W k j) := by
  unfold LabelsApart; split <;> infer_instance

def LabelsClear (W : Drawing) : Prop :=
  (∀ k, k < W.routes.length → ∀ m, m < W.nodes.length → LabelOff W k m) ∧
    ∀ k, k < W.routes.length → ∀ j, j < W.routes.length → k < j → LabelsApart W k j

inductive LabelHit where
  | state (k m : Nat)
  | label (k j : Nat)
  deriving DecidableEq, Repr

def labelBoxFindings (W : Drawing) : List LabelHit :=
  ((List.range W.routes.length).flatMap fun k =>
      ((List.range W.nodes.length).filter fun m => !decide (LabelOff W k m)).map (LabelHit.state k)) ++
    (List.range W.routes.length).flatMap fun k =>
      ((List.range W.routes.length).filter fun j => decide (k < j) && !decide (LabelsApart W k j)).map
        (LabelHit.label k)

theorem labelBoxFindings_eq_nil_iff (W : Drawing) : labelBoxFindings W = [] ↔ LabelsClear W := by
  simp only [labelBoxFindings, LabelsClear, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_range,
    List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_and, Decidable.not_not]

def oneRoute : Route :=
  { points := [(100, 50), (300, 50)], out := ⟨.r, 0⟩, into := ⟨.l, 1⟩, tracks := [], label := some ⟨150, 0, 250, 40⟩,
    loop := false, least := 0 }

def twoStates : Drawing :=
  { down := false, nodes := [⟨0, 0, 100, 100⟩, ⟨300, 0, 400, 100⟩], kinds := [.state, .state], routes := [oneRoute],
    start := none, unrepaired := 0 }

def twoSlots : Layered :=
  { items := [.state 0, .state 1], slots := [[0], [1]], chains := [[0, 1]], reversed := [false] }

theorem twoStates_clear :
    wellRoutedCheck oneArrow twoSlots twoStates = true ∧ slantedFindings twoStates = [] ∧ stateFindings twoStates = [] ∧
      labelFindings twoStates = [] ∧ nearFindings ⟨90, repairGap⟩ twoStates = [] ∧
      orderFindings twoStates twoSlots = [] ∧ sideFindings twoStates twoSlots = [] ∧
      bendFindings twoStates twoSlots = [] := by decide

theorem slanted_found :
    slantedFindings { twoStates with routes := [{ oneRoute with points := [(100, 50), (300, 60)] }] } = [0] := by
  decide

theorem throughState_found :
    stateFindings { twoStates with nodes := twoStates.nodes ++ [⟨150, 30, 250, 70⟩], kinds := [.state, .state, .state] }
      = [(0, 2)] := by decide

theorem throughFrame_ignored :
    stateFindings { twoStates with nodes := twoStates.nodes ++ [⟨150, 30, 250, 70⟩], kinds := [.state, .state, .frame] }
      = [] := by decide

theorem throughDot_found :
    stateFindings { twoStates with nodes := twoStates.nodes ++ [⟨150, 30, 250, 70⟩], kinds := [.state, .state, .dot] }
      = [(0, 2)] := by decide

theorem ownDot_ignored :
    stateFindings { twoStates with nodes := [⟨0, 0, 200, 100⟩, ⟨300, 0, 400, 100⟩], kinds := [.dot, .state] } = [] := by
  decide

theorem throughLabel_found :
    labelFindings { twoStates with
      routes := [oneRoute, { oneRoute with points := [(100, 90), (300, 90)], label := some ⟨150, 40, 250, 60⟩ }] }
      = [(0, 1)] := by decide

def sideBySide : Drawing :=
  { twoStates with routes := [oneRoute, { oneRoute with points := [(100, 60), (300, 60)], label := none }] }

theorem near_found : nearFindings ⟨90, repairGap⟩ sideBySide = [(0, 1)] := by decide

def onEachOther : Drawing :=
  { twoStates with routes := [oneRoute, { oneRoute with points := [(200, 50), (350, 50)], label := none }] }

theorem shared_found : sharedFindings onEachOther = [(0, 1)] := by decide

theorem shared_unrepaired : sharedFindings { onEachOther with unrepaired := 3 } = [(0, 1)] := by decide

theorem shared_not_near : sharedFindings sideBySide = [] := by decide

def routeAlone (ps : List Pt) : Drawing := { twoStates with routes := [{ oneRoute with points := ps, label := none }] }

theorem foldBack_found :
    selfFindings ⟨90, repairGap⟩ (routeAlone [(100, 50), (250, 50), (150, 50), (300, 50)]) =
      [(0, 0, 1), (0, 0, 2), (0, 1, 2)] := by decide

theorem loopOutAndBack_found :
    selfFindings ⟨90, repairGap⟩ (routeAlone [(400, 50), (450, 50), (400, 50)]) = [(0, 0, 1)] := by decide

theorem tightTurn_found :
    selfFindings ⟨90, repairGap⟩ (routeAlone [(100, 50), (200, 50), (200, 60), (120, 60), (120, 90), (300, 90)]) =
      [(0, 0, 2), (0, 0, 4), (0, 2, 4)] := by decide

theorem cornersAndCuts_clear :
    selfFindings ⟨90, repairGap⟩ (routeAlone [(100, 50), (200, 50), (250, 50), (250, 80), (300, 80)]) = [] := by
  decide

theorem near_unrepaired : nearFindings ⟨90, repairGap⟩ { sideBySide with unrepaired := 1 } = [(0, 1)] := by decide

def crossedEnds : Drawing :=
  { twoStates with
    routes :=
      [{ oneRoute with points := [(100, 40), (200, 40), (200, 80), (300, 80)], tracks := [(0, 0)], label := none },
        { oneRoute with points := [(100, 60), (220, 60), (220, 20), (300, 20)], tracks := [(0, 1)], label := none }] }

theorem crossedEnds_found : (orderFindings crossedEnds twoSlots).map (·.1.state) = [0, 1] := by decide

theorem wrongSide_found :
    sideFindings { twoStates with routes := [{ oneRoute with out := ⟨.l, 0⟩ }] } twoSlots = [0] := by decide

theorem extraBend_found :
    bendFindings { twoStates with routes := [{ oneRoute with least := 1 }] } twoSlots = [0] := by decide

def fourInRow : Diagram :=
  { states := 4, initial := [0], arrows := [(0, 1), (1, 2), (2, 3), (2, 0), (3, 1), (1, 0)] }

def fourSlots : Layered :=
  { items := [.state 0, .state 1, .state 2, .state 3], slots := [[0], [1], [2], [3]],
    chains := [[0, 1], [1, 2], [2, 3], [], [], []], reversed := [false, false, false, true, true, true],
    returns := [false, false, false, true, true, true], lanes := [0, 0, 0, 1, 2, 2] }

def backRoute (p : List Pt) (tr : List (Int × Nat)) : Route :=
  { oneRoute with points := p, tracks := tr, label := none }

def fourRoutes : Drawing :=
  { down := false, nodes := [], kinds := [], start := none, unrepaired := 0,
    routes := [oneRoute, oneRoute, oneRoute, backRoute [(0, 500), (10, 500)] [(1, 0), (-1, 0)],
      backRoute [(0, 600), (10, 600)] [(2, 0), (0, 0)], backRoute [(0, 700), (10, 700)] [(0, 0), (-1, 1)]] }

theorem splitJog_counted :
    bendFindings { twoStates with routes := [{ oneRoute with
      points := [(100, 50), (150, 50), (150, 60), (200, 60), (200, 70), (300, 70)], tracks := [(0, 0), (0, 1)],
      least := 1 }] } twoSlots = [] := by decide

theorem wellFormed_fourSlots : wellFormedCheck fourInRow fourSlots = true := by decide

theorem lanes_found : laneFindings fourInRow fourSlots fourRoutes = [(5, 3)] := by decide

theorem crossings_found : crossFindings fourInRow fourSlots fourRoutes = [(3, 4)] := by decide

theorem tooTall_found :
    insideFindings { twoStates with size := (400, 500000007460) } = [.size] := by decide

theorem pointOutside_found :
    insideFindings { twoStates with size := (350, 100) } = [.node 1] := by decide

theorem inside_clear : insideFindings { twoStates with size := (400, 100) } = [] := by decide

theorem endInDot_refused :
    wellRoutedCheck oneArrow twoSlots { twoStates with kinds := [.state, .dot] } = false := by decide

theorem shortKinds_refused : wellRoutedCheck oneArrow twoSlots { twoStates with kinds := [.state] } = false := by decide

theorem badEnd_refused :
    wellRoutedCheck oneArrow twoSlots { twoStates with routes := [{ oneRoute with into := ⟨.l, 0⟩ }] } = false := by decide

theorem airEnd_refused :
    wellRoutedCheck oneArrow twoSlots { twoStates with routes := [{ oneRoute with points := [(100, 50), (200, 50)] }] }
      = false := by decide

theorem repeatedPoint_refused :
    wellRoutedCheck oneArrow twoSlots
      { twoStates with routes := [{ oneRoute with points := [(100, 50), (100, 50), (300, 50)] }] } = false := by decide

theorem frameSide_refused :
    wellRoutedCheck oneArrow twoSlots { twoStates with routes := [{ oneRoute with out := ⟨.f, 0⟩ }] } = false := by
  decide

theorem frameStart_fits :
    wellRoutedCheck oneArrow twoSlots
      { twoStates with
        nodes := [⟨100, 50, 100, 50⟩, ⟨300, 0, 400, 100⟩], kinds := [.frame, .state],
        routes := [{ oneRoute with out := ⟨.f, 0⟩ }] } = true := by decide

theorem wideFrame_refused :
    wellRoutedCheck oneArrow twoSlots
      { twoStates with
        nodes := [⟨100, 50, 120, 50⟩, ⟨300, 0, 400, 100⟩], kinds := [.frame, .state],
        routes := [{ oneRoute with out := ⟨.f, 0⟩ }] } = false := by decide

theorem twoDots_refused :
    wellRoutedCheck { states := 3, initial := [0], arrows := [(0, 1)] }
      { items := [.state 0, .state 1, .state 2], slots := [[0, 2], [1]], chains := [[0, 1]], reversed := [false] }
      { twoStates with nodes := twoStates.nodes ++ [⟨0, 120, 20, 140⟩], kinds := [.dot, .state, .dot] } = false := by
  decide

theorem flatLabel_refused :
    wellRoutedCheck oneArrow twoSlots { twoStates with routes := [{ oneRoute with label := some ⟨200, 50, 200, 50⟩ }] }
      = false := by decide

theorem otherChanges_refused :
    wellRoutedCheck oneArrow twoSlots { twoStates with routes := [{ oneRoute with changes := 1 }] } = false := by decide

theorem wrongLanes_refused : wellRoutedCheck oneArrow twoSlots { twoStates with lanesCount := 2 } = false := by decide

def twoOut : Drawing :=
  { twoStates with routes := [{ oneRoute with points := [(100, 40), (300, 40)], label := none, outSlot := 0, inSlot := 0 },
    { oneRoute with points := [(100, 60), (300, 60)], label := none, outSlot := 1, inSlot := 1 }] }

def twoOutDiagram : Diagram := { states := 2, initial := [0], arrows := [(0, 1), (0, 1)] }

def twoOutSlots : Layered :=
  { items := [.state 0, .state 1], slots := [[0], [1]], chains := [[0, 1], [0, 1]], reversed := [false, false] }

theorem slotsInOrder_fit : wellRoutedCheck twoOutDiagram twoOutSlots twoOut = true := by decide

theorem slotsAgainstPorts_refused :
    wellRoutedCheck twoOutDiagram twoOutSlots
      { twoOut with routes := twoOut.routes.map fun r => { r with outSlot := 1 - r.outSlot } } = false := by decide

theorem startFromDot_fits :
    wellRoutedCheck oneArrow twoSlots
      { twoStates with
        dot := some (-40, 50), start := some [(30, 50), (100, 50)], nodes := [⟨100, 0, 200, 100⟩, ⟨300, 0, 400, 100⟩],
        routes := [{ oneRoute with points := [(200, 50), (300, 50)] }] } = true := by decide

theorem startAway_refused :
    wellRoutedCheck oneArrow twoSlots
      { twoStates with
        dot := some (-40, 50), start := some [(20, 50), (100, 50)], nodes := [⟨100, 0, 200, 100⟩, ⟨300, 0, 400, 100⟩],
        routes := [{ oneRoute with points := [(200, 50), (300, 50)] }] } = false := by decide

def nineKnobs : List Int := [460, 160, 140, 170, 120, 90, 140, 70, 15]

theorem knobs_fit : knobsCheck { twoStates with knobs := nineKnobs } = true := by decide

theorem laneKnobZero_refused : knobsCheck { twoStates with knobs := nineKnobs.set 5 0 } = false := by decide

theorem near_lowKnob : nearFindings ⟨0, repairGap⟩ sideBySide = [(0, 1)] := by decide

theorem labelOnState_found :
    labelBoxFindings { twoStates with routes := [{ oneRoute with label := some ⟨300, 0, 400, 100⟩ }] }
      = [.state 0 1] := by decide

theorem labelOnLabel_found :
    labelBoxFindings { twoStates with
      routes := [oneRoute, { oneRoute with points := [(100, 90), (300, 90)], label := some ⟨200, 20, 260, 60⟩ }] }
      = [.label 0 1] := by decide

theorem labels_clear : labelBoxFindings twoStates = [] := by decide

end Talia.Layout
