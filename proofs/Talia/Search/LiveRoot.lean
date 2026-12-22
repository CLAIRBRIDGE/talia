import Talia.Search.LiveToday

/-!
# The liveness cycle search: the Couvreur search with the root stack (step 5), C1, C2, M

The Couvreur search with the root stack on `L`, and the refinement, with the statements C1, C2 and M
(listed below).

The model of the search:
- The word array `W` is a function to `Word` (`zero` = 0 not visited, `fresh` = 1 FRESH,
  `live p` = 2 + p, `dead` = DEAD, `acc` = ACCEPTED); the u32 encoding is not modelled.
- `VS` is an array: its length `vn` and its entries `vs p` (`VS[p]`); a push writes position
  `vn`, `VS.truncate(p)` sets `vn := p`, `VS[p ..]` is `members st p`. `RS` and `CS` are lists
  with the top at the head; a frame is `(v, remaining successor list, pending bits)`.
- `succL g L v` is the list `(dst(x), efacts(x))` of the edges `x` of `E'` with `src(x) = v` and
  `dst(x)` in `L`, in the order of the edge list.
- `run g L k fr base st` is the search `run(fresh, base)` with fuel `k`: each turn of its loop
  uses one unit; with no fuel left, or when the flag `stop` is set, it returns with `stop` set
  (the deadline: a stopped search never reports Holds). `decide` is `dec` of
  `LiveToday.lean` with its marks; `refine` calls `search` with the fuel left, above the current
  stacks; the call stack of the nested search is Lean's recursion. `search` computes
  `base := |CS|` once, then visits each start whose word is `fresh` and runs.
- `top` is `TOP := for v in L, W(v) := 0; search(L in ascending order, fresh = 0)`; `method`
  adds the one-vertex pass and trimming: `ACC := ACC1 union { v : W(v) = ACCEPTED }`,
  `DEF := DEF1 union DEF2`.

The statements:
- C1: the invariant `Inv` of one search level holds at every turn of the loop of `run`
  (`c1_run`): (a) `upSorted`, `upRange`, `upBase`, `rsFrame`; (b) `closeNP` and `bits`, with
  "counted" = examined from the CURRENT frame of `src(x)` (`ExNP`; the original reading, over
  all time, is false); (c) `c1c_decide`: at each call of `decide`, `M` is the component of the
  root in the region of the search and the bits are exact.
- C2: `c2_refine` (CORRECTED: the edges of `E'` with `dst` in `L`, the edges of `succL`; the
  original, over all edges of `E'`, is false).
- The form of C1. C1 (b) as first stated (corrected) is one invariant over the RS entries of ALL
  running searches at every step. This file proves instead the invariant of the CURRENT level
  (`Inv`: its RS entries `up`, its frames `cs`, blocks ending at the next entry of the level or at
  `|VS|`) together with the frame of a nested search (`c1_run`, `inv_finish`): a nested search
  returns `RS`, `CS` and the entries of `VS` below its start unchanged and changes `W` only on its
  region, after which the outer level holds `Inv` again. For the algorithm the two say the same:
  while a refinement runs, no outer entry, frame or live outer vertex is read or written (the
  nested merge stops at the nested entries, by C2), and the stale entries `VS[p ..]` are in no
  block of either form. This file does not state the outer invariant at the steps INSIDE a nested
  search; the global form states it there, and it holds there because nothing that it reads
  changes.
- Counterexamples to the original statements: `f1b_original_false` (`LiveSearch.lean`),
  `c1b_original_false` with `c1b_outer`, `c2_original_false`, `m_original_false`.
- M: `m_acc`, `m_some`, `m_noleads` (M (1), (2), (3)), for every run that ends within its fuel.
-/

set_option linter.unusedSimpArgs false

namespace Talia.LiveSearch

open Classical

/-! ## 1. The state and the search -/

/-- A word of the word array. -/
inductive Word
  | zero
  | fresh
  | live (p : Nat)
  | dead
  | acc
  deriving DecidableEq

/-- A frame of `CS`: the vertex, its remaining successor list, the pending bits. -/
structure Frame where
  v : Nat
  list : List (Nat × Bits)
  pending : Bits

/-- The state of the search. -/
structure St where
  W : Nat → Word
  vn : Nat
  vs : Nat → Nat
  RS : List (Nat × Bits)
  CS : List Frame
  DEF : List (List Nat)
  stop : Bool

/-- `succL(v) := [ (dst(x), efacts(x)) for x in E' with src(x) = v and dst(x) in L ]`. -/
def succL (g : Gr) (L : Nat → Bool) (v : Nat) : List (Nat × Bits) :=
  (g.E'.filter (fun x => x.src == v && L x.dst)).map (fun x => (x.dst, efacts x))

/-- A function with one value changed. -/
def upd {α : Type} (f : Nat → α) (a : Nat) (b : α) : Nat → α := fun x => if x = a then b else f x

/-- `visit(v): p := |VS|; VS.push(v); W(v) := 2 + p; RS.push((p, vfacts(v)));
CS.push((v, succL(v), 0))`. -/
def visit (g : Gr) (L : Nat → Bool) (st : St) (v : Nat) : St :=
  { st with W := upd st.W v (.live st.vn), vs := upd st.vs st.vn v, vn := st.vn + 1,
            RS := (st.vn, vfacts g v) :: st.RS, CS := ⟨v, succL g L v, Bits.zero⟩ :: st.CS }

/-- `a := b; while RS.top.pos > pw: a := a | RS.pop().bits; RS.top.bits := RS.top.bits | a`. -/
def mergeRS (pw : Nat) : Bits → List (Nat × Bits) → List (Nat × Bits)
  | _, [] => []
  | a, (p, b) :: rs => if pw < p then mergeRS pw (a.or b) rs else (p, b.or a) :: rs

/-- `VS[p ..]`, in VS order. -/
def members (st : St) (p : Nat) : List Nat := (List.range' p (st.vn - p)).map st.vs

/-- `W(w) in {DEAD, ACCEPTED}`. -/
def isComplete : Word → Bool
  | .dead => true
  | .acc => true
  | _ => false

/-- `for v in M: W(v) := mark`. -/
def markM (W : Nat → Word) (M : List Nat) (w : Word) : Nat → Word :=
  fun v => if v ∈ M then w else W v

/-- `search(starts, fresh)`: `base := |CS|`; `for v0 in starts: if W(v0) = fresh: visit(v0);
run(fresh, base)`. `r` is `run` with the fuel of the caller. -/
def search (g : Gr) (L : Nat → Bool) (r : Word → Nat → St → St) (starts : List Nat) (fr : Word)
    (st : St) : St :=
  starts.foldl (fun st' v0 => if st'.W v0 = fr then r fr st.CS.length (visit g L st' v0) else st') st

/-- The marks of `decide(a, M, fresh)` for a choice other than a refinement. -/
def markDec (st : St) (M : List Nat) : Dec → St
  | .acc => { st with W := markM st.W M .acc }
  | .dfr => { st with W := markM st.W M .dead, DEF := M :: st.DEF }
  | _ => { st with W := markM st.W M .dead }

/-- `refine(M, Rm)`: `W := DEAD` on `Rm`, `W := 1` on `M \ Rm`. -/
def refineW (W : Nat → Word) (M : List Nat) (rm : Nat → Bool) : Nat → Word :=
  fun v => if v ∈ M then (if rm v then .dead else .fresh) else W v

/-- `run(fresh, base)` with fuel. -/
def run (g : Gr) (L : Nat → Bool) : Nat → Word → Nat → St → St
  | 0, _, _, st => { st with stop := true }
  | k + 1, fr, base, st =>
    if st.stop then st
    else if st.CS.length ≤ base then st
    else match st.CS with
    | [] => st
    | f :: cs =>
      match f.list with
      | (w, b) :: rest =>
        if isComplete (st.W w) then
          run g L k fr base { st with CS := ⟨f.v, rest, f.pending⟩ :: cs }
        else if st.W w = fr then
          run g L k fr base (visit g L { st with CS := ⟨f.v, rest, b⟩ :: cs } w)
        else match st.W w with
          | .live pw =>
            run g L k fr base
              { st with CS := ⟨f.v, rest, f.pending⟩ :: cs, RS := mergeRS pw b st.RS }
          | _ => { st with stop := true }
      | [] =>
        match st.RS with
        | [] => { st with stop := true }
        | (p, a) :: rs =>
          if st.W f.v = .live p then
            run g L k fr base
              { (match dec g a with
                  | .refine rm =>
                    search g L (run g L k) ((members st p).filter (fun v => !rm v)) .fresh
                      { st with CS := cs, RS := rs, W := refineW st.W (members st p) rm }
                  | d => markDec { st with CS := cs, RS := rs } (members st p) d) with vn := p }
          else
            match cs with
            | [] => { st with stop := true }
            | f' :: _ => run g L k fr base { st with CS := cs, RS := (p, a.or f'.pending) :: rs }

/-- The empty state: every word 0, the stacks empty. -/
def St.init : St := ⟨fun _ => .zero, 0, fun _ => 0, [], [], [], false⟩

/-- `TOP := for v in L, W(v) := 0; search(L in ascending order, fresh = 0)`, with fuel. -/
def top (g : Gr) (n : Nat) (L : Nat → Bool) (fuel : Nat) : St :=
  search g L (run g L fuel) ((List.range n).filter L) .zero St.init

/-! ## 2. Small facts -/

/-- `v` is complete: `W(v)` is DEAD or ACCEPTED. -/
def Cmp (W : Nat → Word) (v : Nat) : Prop := W v = .dead ∨ W v = .acc

theorem isComplete_iff {w : Word} : isComplete w = true ↔ w = .dead ∨ w = .acc := by
  cases w <;> simp [isComplete]

theorem mem_succL {g : Gr} {L : Nat → Bool} {v : Nat} {e : Nat × Bits} :
    e ∈ succL g L v ↔ ∃ x ∈ g.E', x.src = v ∧ L x.dst = true ∧ e = (x.dst, efacts x) := by
  unfold succL
  rw [List.mem_map]
  constructor
  · intro ⟨x, hx, he⟩
    rw [List.mem_filter] at hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    exact ⟨x, hx.1, hx.2.1, hx.2.2, he.symm⟩
  · intro ⟨x, hx, h1, h2, he⟩
    refine ⟨x, ?_, he.symm⟩
    rw [List.mem_filter]
    simp [hx, h1, h2]

theorem mem_members {st : St} {p v : Nat} :
    v ∈ members st p ↔ ∃ q, p ≤ q ∧ q < st.vn ∧ st.vs q = v := by
  unfold members
  rw [List.mem_map]
  constructor
  · intro ⟨q, hq, he⟩
    rw [List.mem_range'_1] at hq
    exact ⟨q, hq.1, by omega, he⟩
  · intro ⟨q, h1, h2, he⟩
    exact ⟨q, List.mem_range'_1.mpr ⟨h1, by omega⟩, he⟩

/-- The examined part of a frame's successor list. -/
def pre (g : Gr) (L : Nat → Bool) (f : Frame) : List (Nat × Bits) :=
  (succL g L f.v).take ((succL g L f.v).length - f.list.length)

theorem take_of_append {α : Type} {a b l : List α} (h : a ++ b = l) :
    l.take (l.length - b.length) = a := by
  subst h
  rw [List.length_append, Nat.add_sub_cancel]
  exact List.take_left' rfl

/-- After the head of a frame's list is taken, the examined part grows by it. -/
theorem pre_pop {g : Gr} {L : Nat → Bool} {f : Frame} {e : Nat × Bits} {rest : List (Nat × Bits)}
    (hl : f.list = e :: rest) (hs : pre g L f ++ f.list = succL g L f.v) (pd : Bits) :
    pre g L ⟨f.v, rest, pd⟩ = pre g L f ++ [e] ∧
      pre g L ⟨f.v, rest, pd⟩ ++ rest = succL g L f.v := by
  have h2 : (pre g L f ++ [e]) ++ rest = succL g L f.v := by
    rw [List.append_assoc]; rw [hl] at hs; exact hs
  exact ⟨take_of_append h2, by unfold pre; simp only; rw [take_of_append h2]; exact h2⟩

/-- `blk(q)`: the position of the RS entry whose block holds position `q` (the first entry from
the top with a position at most `q`). -/
def blk : List (Nat × Bits) → Nat → Nat
  | [], _ => 0
  | (p, _) :: rs, q => if p ≤ q then p else blk rs q

/-- The position of a live vertex. -/
def posW (W : Nat → Word) (v : Nat) : Nat :=
  match W v with
  | .live p => p
  | _ => 0

theorem posW_live {W : Nat → Word} {v p : Nat} (h : W v = .live p) : posW W v = p := by
  unfold posW; rw [h]

/-- The examined edges of the frames below the top, without the pending tree edge. -/
def NPrest (g : Gr) (L : Nat → Bool) : List Frame → Nat → Nat × Bits → Prop
  | [], _, _ => False
  | f :: rest, u, x => (f.v = u ∧ x ∈ (pre g L f).dropLast) ∨ NPrest g L rest u x

/-- The examined edges of the frames, without pending tree edges. -/
def NPtop (g : Gr) (L : Nat → Bool) : List Frame → Nat → Nat × Bits → Prop
  | [], _, _ => False
  | f :: rest, u, x => (f.v = u ∧ x ∈ pre g L f) ∨ NPrest g L rest u x

/-- `x` was taken from the frame of the latest visit of `u` and is not a pending tree edge: from
the frame of `u` when `u` has one on CS, else from its whole successor list. -/
def ExNP (g : Gr) (L : Nat → Bool) (cs : List Frame) (u : Nat) (x : Nat × Bits) : Prop :=
  NPtop g L cs u x ∨ ((∀ f ∈ cs, f.v ≠ u) ∧ x ∈ succL g L u)

/-- Each frame below another has the tree edge into it as its last examined edge, with its bits
pending. -/
def TreeOK (g : Gr) (L : Nat → Bool) : List Frame → Prop
  | c :: f :: rest => (∃ p', pre g L f = p' ++ [(c.v, f.pending)]) ∧ TreeOK g L (f :: rest)
  | _ => True

/-- One level of the search (one call of `search`): the region it may visit, its fresh word, the
VS length at its start, and the parts of the state below it, frozen while it runs. -/
structure Lv where
  Rg : Nat → Prop
  fr : Word
  vb : Nat
  lowRS : List (Nat × Bits)
  lowCS : List Frame
  W0 : Nat → Word
  vs0 : Nat → Nat
  DEF0 : List (List Nat)

/-- The hypotheses of a level at its start (C2 for the nested levels). -/
structure LvOK (g : Gr) (L : Nat → Bool) (lv : Lv) : Prop where
  frOK : lv.fr = .zero ∨ lv.fr = .fresh
  rgL : ∀ v, lv.Rg v → L v = true
  p2 : ∀ v, lv.Rg v → ∀ x ∈ succL g L v, lv.Rg x.1 ∨ Cmp lv.W0 x.1
  w0 : ∀ v, lv.Rg v → lv.W0 v = lv.fr
  w0live : ∀ v q, ¬ lv.Rg v → lv.W0 v = .live q → q < lv.vb

/-- A live vertex of this level. -/
def LiveUp (lv : Lv) (W : Nat → Word) (w : Nat) : Prop := ∃ q, lv.vb ≤ q ∧ W w = .live q

/-- C1: the invariant of one level, with `up` the RS entries and `cs` the frames of this level. -/
structure Inv (g : Gr) (L : Nat → Bool) (lv : Lv) (st : St) (up : List (Nat × Bits))
    (cs : List Frame) : Prop where
  stop : st.stop = false
  rs : st.RS = up ++ lv.lowRS
  csq : st.CS = cs ++ lv.lowCS
  vnb : lv.vb ≤ st.vn
  vsLow : ∀ q, q < lv.vb → st.vs q = lv.vs0 q
  liveVS : ∀ q, lv.vb ≤ q → q < st.vn → st.W (st.vs q) = .live q
  liveInv : ∀ v q, lv.vb ≤ q → st.W v = .live q → q < st.vn ∧ st.vs q = v
  vsRg : ∀ q, lv.vb ≤ q → q < st.vn → lv.Rg (st.vs q)
  outside : ∀ v, ¬ lv.Rg v → st.W v = lv.W0 v
  status : ∀ v, lv.Rg v → st.W v = lv.fr ∨ LiveUp lv st.W v ∨ Cmp st.W v
  upEmpty : up = [] ↔ st.vn = lv.vb
  csEmpty : cs = [] ↔ st.vn = lv.vb
  upRange : ∀ e ∈ up, lv.vb ≤ e.1 ∧ e.1 < st.vn
  upSorted : up.Pairwise (fun a b => b.1 < a.1)
  upBase : st.vn ≠ lv.vb → ∃ e ∈ up, e.1 = lv.vb
  csLive : ∀ f ∈ cs, ∃ q, lv.vb ≤ q ∧ st.W f.v = .live q
  csSorted : cs.Pairwise (fun a b => posW st.W b.v < posW st.W a.v)
  rsFrame : ∀ e ∈ up, ∃ f ∈ cs, st.W f.v = .live e.1
  csSuffix : ∀ f ∈ cs, pre g L f ++ f.list = succL g L f.v
  tree : TreeOK g L cs
  reachF : ∀ f ∈ cs, ∀ q, posW st.W f.v ≤ q → q < st.vn → Path g.E lv.Rg f.v (st.vs q)
  reachR : ∀ q, lv.vb ≤ q → q < st.vn → Path g.E lv.Rg (st.vs q) (st.vs (blk up q))
  closeNP : ∀ q, lv.vb ≤ q → q < st.vn → ∀ x, ExNP g L cs (st.vs q) x →
    Cmp st.W x.1 ∨ ∃ q', lv.vb ≤ q' ∧ st.W x.1 = .live q' ∧ blk up q' = blk up q
  bits : ∀ e ∈ up, ∀ s : Sel, s.get e.2 = true ↔ ∃ q, lv.vb ≤ q ∧ q < st.vn ∧ blk up q = e.1 ∧
    (s.get (vfacts g (st.vs q)) = true ∨
      ∃ x, ExNP g L cs (st.vs q) x ∧ LiveUp lv st.W x.1 ∧ s.get x.2 = true)
  cmpClose : ∀ v, lv.Rg v → Cmp st.W v → ∀ x ∈ succL g L v, Cmp st.W x.1
  decided : ∀ v, lv.Rg v → Cmp st.W v → (st.W v = .acc ↔ Today g lv.Rg v .acc)
  defs : ∃ nd, st.DEF = nd ++ lv.DEF0 ∧ (∀ M ∈ nd, M ≠ []) ∧
    ∀ v, (∃ M ∈ nd, v ∈ M) ↔ (lv.Rg v ∧ Cmp st.W v ∧ Today g lv.Rg v .dfr)

/-- The words that a step may change: a word of the region that is not `fresh` stays so, and a
complete word stays complete. -/
def Mono (lv : Lv) (W W' : Nat → Word) : Prop :=
  (∀ v, lv.Rg v → W v ≠ lv.fr → W' v ≠ lv.fr) ∧ (∀ v, Cmp W v → Cmp W' v)

theorem mono_refl (lv : Lv) (W : Nat → Word) : Mono lv W W :=
  ⟨fun _ _ h => h, fun _ h => h⟩

theorem mono_trans {lv : Lv} {W1 W2 W3 : Nat → Word} (h1 : Mono lv W1 W2) (h2 : Mono lv W2 W3) :
    Mono lv W1 W3 :=
  ⟨fun v hv h => h2.1 v hv (h1.1 v hv h), fun v h => h2.2 v (h1.2 v h)⟩

/-! ## 3. Lemmas for the steps -/

theorem upd_same {α : Type} (f : Nat → α) (a : Nat) (b : α) : upd f a b a = b := by
  unfold upd; simp

theorem upd_ne {α : Type} (f : Nat → α) {a x : Nat} (b : α) (h : x ≠ a) : upd f a b x = f x := by
  unfold upd; simp [h]

theorem nprest_mem {g : Gr} {L : Nat → Bool} :
    ∀ {cs : List Frame} {u : Nat} {x : Nat × Bits}, NPrest g L cs u x → ∃ f ∈ cs, f.v = u
  | [], _, _, h => h.elim
  | f :: rest, _, _, h => by
    rcases h with ⟨h1, _⟩ | h
    · exact ⟨f, List.mem_cons_self .., h1⟩
    · obtain ⟨f', hf', h'⟩ := nprest_mem h
      exact ⟨f', List.mem_cons_of_mem _ hf', h'⟩

/-- The frames below the top have other vertices and smaller positions. -/
theorem frames_below {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {up : List (Nat × Bits)}
    {f : Frame} {csr : List Frame} (hI : Inv g L lv st up (f :: csr)) :
    ∀ f1 ∈ csr, posW st.W f1.v < posW st.W f.v ∧ f1.v ≠ f.v := by
  intro f1 h1
  have hlt := (List.pairwise_cons.mp hI.csSorted).1 f1 h1
  exact ⟨hlt, fun he => by rw [he] at hlt; exact Nat.lt_irrefl _ hlt⟩

/-- Each RS entry of the level is at most the position of the top frame. -/
theorem up_le_top {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {up : List (Nat × Bits)}
    {f : Frame} {csr : List Frame} (hI : Inv g L lv st up (f :: csr)) :
    ∀ e ∈ up, e.1 ≤ posW st.W f.v := by
  intro e he
  obtain ⟨f1, h1, hw⟩ := hI.rsFrame e he
  rcases List.mem_cons.mp h1 with h | h
  · subst h; rw [posW_live hw]; exact Nat.le_refl _
  · have := (frames_below hI f1 h).1
    rw [posW_live hw] at this
    exact Nat.le_of_lt this

theorem live_ne_fr {lv : Lv} {g : Gr} {L : Nat → Bool} (ok : LvOK g L lv) (q : Nat) :
    Word.live q ≠ lv.fr := by
  intro h
  rcases ok.frOK with h' | h' <;> rw [h'] at h <;> cases h

theorem cmp_ne_fr {lv : Lv} {g : Gr} {L : Nat → Bool} (ok : LvOK g L lv) {W : Nat → Word} {v : Nat}
    (h : Cmp W v) : W v ≠ lv.fr := by
  intro he
  rcases h with h | h <;> rw [h] at he <;> rcases ok.frOK with h' | h' <;> rw [h'] at he <;>
    cases he

theorem cmp_not_live {W : Nat → Word} {v q : Nat} (h : Cmp W v) : W v ≠ .live q := by
  intro he
  rcases h with h | h <;> rw [h] at he <;> cases he

/-- `blk` on a list sorted downward: the largest position at most `q`. -/
theorem blk_spec : ∀ {up : List (Nat × Bits)} {q : Nat}, up.Pairwise (fun a b => b.1 < a.1) →
    (∃ e ∈ up, e.1 ≤ q) →
    (∃ e ∈ up, blk up q = e.1) ∧ blk up q ≤ q ∧ ∀ e ∈ up, e.1 ≤ q → e.1 ≤ blk up q
  | [], _, _, ⟨_, h, _⟩ => absurd h (List.not_mem_nil)
  | (p, b) :: r, q, hs, hex => by
    have hr := List.pairwise_cons.mp hs
    unfold blk
    by_cases hp : p ≤ q
    · rw [if_pos hp]
      refine ⟨⟨(p, b), List.mem_cons_self .., rfl⟩, hp, fun e he _ => ?_⟩
      rcases List.mem_cons.mp he with h | h
      · subst h; exact Nat.le_refl p
      · exact Nat.le_of_lt (hr.1 e h)
    · rw [if_neg hp]
      have hex' : ∃ e ∈ r, e.1 ≤ q := by
        obtain ⟨e, he, hle⟩ := hex
        rcases List.mem_cons.mp he with h | h
        · subst h; exact absurd hle hp
        · exact ⟨e, h, hle⟩
      obtain ⟨⟨e, he, h1⟩, h2, h3⟩ := blk_spec hr.2 hex'
      refine ⟨⟨e, List.mem_cons_of_mem _ he, h1⟩, h2, fun e' he' hle => ?_⟩
      rcases List.mem_cons.mp he' with h | h
      · subst h; exact absurd hle hp
      · exact h3 e' h hle

/-- `blk` at a position of the level: an entry, at most the position, at least `vb`. -/
theorem blk_lv {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {up : List (Nat × Bits)}
    {cs : List Frame} (hI : Inv g L lv st up cs) {q : Nat} (h1 : lv.vb ≤ q) (h2 : q < st.vn) :
    (∃ e ∈ up, blk up q = e.1) ∧ lv.vb ≤ blk up q ∧ blk up q ≤ q := by
  have hne : st.vn ≠ lv.vb := by omega
  obtain ⟨e0, he0, hb⟩ := hI.upBase hne
  have hq : e0.1 ≤ q := by rw [hb]; exact h1
  obtain ⟨hm, hle, hmax⟩ := blk_spec hI.upSorted ⟨e0, he0, hq⟩
  have := hmax e0 he0 hq
  exact ⟨hm, by omega, hle⟩

/-- The vertex of an RS entry is the vertex at its position. -/
theorem entry_vertex {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {up : List (Nat × Bits)}
    {cs : List Frame} (hI : Inv g L lv st up cs) {e : Nat × Bits} (he : e ∈ up) :
    ∃ f ∈ cs, st.W f.v = .live e.1 ∧ st.vs e.1 = f.v := by
  obtain ⟨f, hf, hw⟩ := hI.rsFrame e he
  exact ⟨f, hf, hw, (hI.liveInv f.v e.1 (hI.upRange e he).1 hw).2⟩

/-- The pre of a fresh frame is empty. -/
theorem pre_new (g : Gr) (L : Nat → Bool) (w : Nat) (pd : Bits) :
    pre g L ⟨w, succL g L w, pd⟩ = [] := by
  unfold pre; simp

/-- ExNP after a frame takes its next edge (skip or merge): one more edge for the top vertex. -/
theorem exnp_top {g : Gr} {L : Nat → Bool} {cs0 : List Frame} {f f' : Frame} {e : Nat × Bits}
    (hv : f'.v = f.v) (hpre : pre g L f' = pre g L f ++ [e]) (u : Nat) (x : Nat × Bits) :
    ExNP g L (f' :: cs0) u x ↔ ExNP g L (f :: cs0) u x ∨ (f.v = u ∧ x = e) := by
  simp only [ExNP, NPtop]
  rw [hpre, hv]
  have hall : (∀ g' ∈ f' :: cs0, g'.v ≠ u) ↔ (∀ g' ∈ f :: cs0, g'.v ≠ u) := by
    simp only [List.forall_mem_cons, hv]
  rw [hall]
  constructor
  · intro h
    rcases h with (⟨h1, h2⟩ | h) | h
    · rw [List.mem_append, List.mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact Or.inl (Or.inl (Or.inl ⟨h1, h2⟩))
      · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
  · intro h
    rcases h with ((⟨h1, h2⟩ | h) | h) | ⟨h1, h2⟩
    · exact Or.inl (Or.inl ⟨h1, List.mem_append_left _ h2⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨h1, by rw [h2]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩)

/-- ExNP after a visit: unchanged for the old vertices; nothing for the new one. -/
theorem exnp_visit {g : Gr} {L : Nat → Bool} {csr : List Frame} {f : Frame} {w : Nat}
    {rest : List (Nat × Bits)} {b pd : Bits} (hpre : pre g L ⟨f.v, rest, b⟩ = pre g L f ++ [(w, b)])
    (hfw : f.v ≠ w) (hcw : ∀ f1 ∈ csr, f1.v ≠ w) (u : Nat) (x : Nat × Bits) :
    ExNP g L (⟨w, succL g L w, pd⟩ :: ⟨f.v, rest, b⟩ :: csr) u x ↔
      (u ≠ w ∧ ExNP g L (f :: csr) u x) := by
  simp only [ExNP, NPtop, NPrest]
  rw [hpre, pre_new, List.dropLast_concat]
  constructor
  · intro h
    rcases h with (⟨_, h2⟩ | ⟨h1, h2⟩ | h) | ⟨h1, h2⟩
    · exact absurd h2 (List.not_mem_nil)
    · exact ⟨fun he => hfw (h1.trans he), Or.inl (Or.inl ⟨h1, h2⟩)⟩
    · refine ⟨fun he => ?_, Or.inl (Or.inr h)⟩
      obtain ⟨f1, hf1, hv⟩ := nprest_mem h
      exact hcw f1 hf1 (hv.trans he)
    · refine ⟨fun he => h1 _ (List.mem_cons_self ..) he.symm, Or.inr ⟨fun g' hg' => ?_, h2⟩⟩
      rcases List.mem_cons.mp hg' with h | h
      · subst h
        exact h1 ⟨g'.v, rest, b⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · exact h1 g' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  · intro ⟨hu, h⟩
    rcases h with (⟨h1, h2⟩ | h) | ⟨h1, h2⟩
    · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inl (Or.inr (Or.inr h))
    · refine Or.inr ⟨fun g' hg' => ?_, h2⟩
      rcases List.mem_cons.mp hg' with h | h
      · subst h; exact fun he => hu he.symm
      · rcases List.mem_cons.mp h with h | h
        · subst h; exact h1 f (List.mem_cons_self ..)
        · exact h1 g' (List.mem_cons_of_mem _ h)

theorem tree_head {g : Gr} {L : Nat → Bool} {f f' : Frame} {csr : List Frame} (hv : f'.v = f.v)
    (h : TreeOK g L (f :: csr)) : TreeOK g L (f' :: csr) := by
  cases csr with
  | nil => trivial
  | cons f1 r =>
    obtain ⟨⟨p', hp⟩, ht⟩ := h
    exact ⟨⟨p', by rw [hp, hv]⟩, ht⟩

theorem mem_succL_edge {g : Gr} {L : Nat → Bool} {u : Nat} {e : Nat × Bits} (h : e ∈ succL g L u) :
    ∃ x ∈ g.E, x.src = u ∧ x.dst = e.1 := by
  obtain ⟨x, hx, h1, _, he⟩ := mem_succL.mp h
  exact ⟨x, E'_sub x hx, h1, by rw [he]⟩

/-- The visit of a fresh successor `w` of the top frame (the tree edge). -/
theorem inv_visit {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {up : List (Nat × Bits)}
    {f : Frame} {csr : List Frame} {w : Nat} {b : Bits} {rest : List (Nat × Bits)}
    (ok : LvOK g L lv) (hI : Inv g L lv st up (f :: csr)) (hl : f.list = (w, b) :: rest)
    (hfr : st.W w = lv.fr) :
    Inv g L lv (visit g L { st with CS := ⟨f.v, rest, b⟩ :: (csr ++ lv.lowCS) } w)
      ((st.vn, vfacts g w) :: up) (⟨w, succL g L w, Bits.zero⟩ :: ⟨f.v, rest, b⟩ :: csr) ∧
    Mono lv st.W (upd st.W w (.live st.vn)) := by
  have hfs := hI.csSuffix f (List.mem_cons_self ..)
  obtain ⟨hpre, hsuf⟩ := pre_pop (pd := b) hl hfs
  have hfmem : (w, b) ∈ succL g L f.v := by
    rw [← hfs, hl]; exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨qf, hqf1, hqf⟩ := hI.csLive f (List.mem_cons_self ..)
  obtain ⟨hqf2, hvsf⟩ := hI.liveInv f.v qf hqf1 hqf
  have hRgf : lv.Rg f.v := hvsf ▸ hI.vsRg qf hqf1 hqf2
  have hwcmp : ¬ Cmp st.W w := fun h => cmp_ne_fr ok h hfr
  have hwlive : ∀ q, st.W w ≠ .live q := fun q h => live_ne_fr ok q (h ▸ hfr)
  have hRgw : lv.Rg w := by
    rcases ok.p2 f.v hRgf (w, b) hfmem with h | h
    · exact h
    · apply Classical.byContradiction
      intro hn
      exact hwcmp (by unfold Cmp; rw [hI.outside w hn]; exact h)
  have hvsw : ∀ q, lv.vb ≤ q → q < st.vn → st.vs q ≠ w := by
    intro q h1 h2 he
    have := hI.liveVS q h1 h2
    rw [he] at this
    exact hwlive q this
  have hfw : ∀ f1 ∈ f :: csr, f1.v ≠ w := by
    intro f1 h1 he
    obtain ⟨q, _, hq⟩ := hI.csLive f1 h1
    rw [he] at hq
    exact hwlive q hq
  have hW : ∀ v, v ≠ w → upd st.W w (.live st.vn) v = st.W v := fun v h => upd_ne _ _ h
  have hcmp : ∀ v, Cmp (upd st.W w (.live st.vn)) v ↔ Cmp st.W v := by
    intro v
    by_cases hv : v = w
    · subst hv
      unfold Cmp
      rw [upd_same]
      exact ⟨fun h => (by rcases h with h | h <;> cases h), fun h => absurd h hwcmp⟩
    · unfold Cmp; rw [hW v hv]
  have hpos : ∀ f1 ∈ f :: csr, posW (upd st.W w (.live st.vn)) f1.v = posW st.W f1.v ∧
      posW st.W f1.v < st.vn := by
    intro f1 h1
    obtain ⟨q, hq1, hq⟩ := hI.csLive f1 h1
    refine ⟨by unfold posW; rw [hW _ (hfw f1 h1)], ?_⟩
    rw [posW_live hq]
    exact (hI.liveInv f1.v q hq1 hq).1
  have hftop : ∀ f1 ∈ f :: csr, posW st.W f1.v ≤ posW st.W f.v := by
    intro f1 h1
    rcases List.mem_cons.mp h1 with h | h
    · rw [h]; exact Nat.le_refl _
    · exact Nat.le_of_lt (frames_below hI f1 h).1
  have hstep : Step g.E lv.Rg f.v w := by
    obtain ⟨x, hx, h1, h2⟩ := mem_succL_edge hfmem
    exact ⟨hRgf, hRgw, x, hx, h1, h2⟩
  have hblk : ∀ q, q < st.vn → blk ((st.vn, vfacts g w) :: up) q = blk up q := by
    intro q hq
    show (if st.vn ≤ q then st.vn else blk up q) = blk up q
    rw [if_neg (by omega)]
  have hblkn : blk ((st.vn, vfacts g w) :: up) st.vn = st.vn := by
    show (if st.vn ≤ st.vn then st.vn else blk up st.vn) = st.vn
    rw [if_pos (Nat.le_refl _)]
  have hex : ∀ u x, ExNP g L (⟨w, succL g L w, Bits.zero⟩ :: ⟨f.v, rest, b⟩ :: csr) u x ↔
      (u ≠ w ∧ ExNP g L (f :: csr) u x) :=
    exnp_visit hpre (hfw f (List.mem_cons_self ..))
      (fun f1 h1 => hfw f1 (List.mem_cons_of_mem _ h1))
  -- an old counted edge never ends at `w`
  have hnot : ∀ q, lv.vb ≤ q → q < st.vn → ∀ x, ExNP g L (f :: csr) (st.vs q) x → x.1 ≠ w := by
    intro q h1 h2 x hx he
    rcases hI.closeNP q h1 h2 x hx with h | ⟨q', _, h, _⟩
    · rw [he] at h; exact hwcmp h
    · rw [he] at h; exact hwlive q' h
  refine ⟨Inv.mk hI.stop ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_, ?_⟩
  all_goals try dsimp only [visit]
  · show (st.vn, vfacts g w) :: st.RS = _
    rw [hI.rs]; rfl
  · show lv.vb ≤ st.vn + 1
    have := hI.vnb; omega
  · intro q hq
    show upd st.vs st.vn w q = _
    rw [upd_ne _ _ (by have := hI.vnb; omega)]
    exact hI.vsLow q hq
  · intro q h1 h2
    show upd st.W w (.live st.vn) (upd st.vs st.vn w q) = .live q
    by_cases hq : q = st.vn
    · subst hq; rw [upd_same, upd_same]
    · have h2' : q < st.vn := by
        have : q < st.vn + 1 := h2
        omega
      rw [upd_ne _ _ hq, hW _ (hvsw q h1 h2')]
      exact hI.liveVS q h1 h2'
  · intro v q h1 h
    show q < st.vn + 1 ∧ upd st.vs st.vn w q = v
    by_cases hv : v = w
    · subst hv
      have h' : upd st.W v (.live st.vn) v = .live q := h
      rw [upd_same] at h'
      cases h'
      exact ⟨Nat.lt_succ_self _, upd_same _ _ _⟩
    · have h' : upd st.W w (.live st.vn) v = .live q := h
      rw [hW v hv] at h'
      obtain ⟨hq, hvs⟩ := hI.liveInv v q h1 h'
      exact ⟨by omega, by rw [upd_ne _ _ (by omega)]; exact hvs⟩
  · intro q h1 h2
    show lv.Rg (upd st.vs st.vn w q)
    by_cases hq : q = st.vn
    · subst hq; rw [upd_same]; exact hRgw
    · rw [upd_ne _ _ hq]
      exact hI.vsRg q h1 (by have : q < st.vn + 1 := h2; omega)
  · intro v hv
    show upd st.W w (.live st.vn) v = _
    rw [hW v (fun he => hv (he ▸ hRgw))]
    exact hI.outside v hv
  · intro v hv
    show upd st.W w (.live st.vn) v = lv.fr ∨ LiveUp lv (upd st.W w (.live st.vn)) v ∨
      Cmp (upd st.W w (.live st.vn)) v
    by_cases hvw : v = w
    · subst hvw
      exact Or.inr (Or.inl ⟨st.vn, hI.vnb, upd_same _ _ _⟩)
    · rw [hW v hvw, hcmp v]
      rcases hI.status v hv with h | ⟨q, hq1, hq⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨q, hq1, by rw [hW v hvw]; exact hq⟩)
      · exact Or.inr (Or.inr h)
  · exact ⟨fun h => (by cases h), fun h => (by have : lv.vb ≤ st.vn := hI.vnb; omega)⟩
  · exact ⟨fun h => (by cases h), fun h => (by have : lv.vb ≤ st.vn := hI.vnb; omega)⟩
  · intro e he
    show lv.vb ≤ e.1 ∧ e.1 < st.vn + 1
    rcases List.mem_cons.mp he with h | h
    · subst h; exact ⟨hI.vnb, Nat.lt_succ_self _⟩
    · have := hI.upRange e h; exact ⟨this.1, by omega⟩
  · exact List.pairwise_cons.mpr ⟨fun e he => (hI.upRange e he).2, hI.upSorted⟩
  · intro _
    by_cases h : st.vn = lv.vb
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨e, he, h'⟩ := hI.upBase h
      exact ⟨e, List.mem_cons_of_mem _ he, h'⟩
  · intro f1 h1
    show ∃ q, lv.vb ≤ q ∧ upd st.W w (.live st.vn) f1.v = .live q
    rcases List.mem_cons.mp h1 with h | h
    · subst h; exact ⟨st.vn, hI.vnb, upd_same _ _ _⟩
    · rcases List.mem_cons.mp h with h | h
      · subst h
        obtain ⟨q, hq1, hq⟩ := hI.csLive f (List.mem_cons_self ..)
        exact ⟨q, hq1, by rw [hW _ (hfw f (List.mem_cons_self ..))]; exact hq⟩
      · obtain ⟨q, hq1, hq⟩ := hI.csLive f1 (List.mem_cons_of_mem _ h)
        exact ⟨q, hq1, by rw [hW _ (hfw f1 (List.mem_cons_of_mem _ h))]; exact hq⟩
  · show List.Pairwise (fun a c => posW (upd st.W w (.live st.vn)) c.v <
      posW (upd st.W w (.live st.vn)) a.v) (⟨w, succL g L w, Bits.zero⟩ :: ⟨f.v, rest, b⟩ :: csr)
    have hwpos : posW (upd st.W w (.live st.vn)) w = st.vn := posW_live (upd_same _ _ _)
    apply List.pairwise_cons.mpr
    refine ⟨fun f1 h1 => ?_, ?_⟩
    · rw [hwpos]
      rcases List.mem_cons.mp h1 with h | h
      · subst h
        have := hpos f (List.mem_cons_self ..)
        show posW (upd st.W w (.live st.vn)) f.v < st.vn
        rw [this.1]; exact this.2
      · have := hpos f1 (List.mem_cons_of_mem _ h)
        rw [this.1]; exact this.2
    · apply List.pairwise_cons.mpr
      have hs := List.pairwise_cons.mp hI.csSorted
      refine ⟨fun f1 h1 => ?_, ?_⟩
      · show posW (upd st.W w (.live st.vn)) f1.v < posW (upd st.W w (.live st.vn)) f.v
        rw [(hpos f1 (List.mem_cons_of_mem _ h1)).1, (hpos f (List.mem_cons_self ..)).1]
        exact hs.1 f1 h1
      · refine List.Pairwise.imp_of_mem ?_ hs.2
        intro a c ha hc h
        rw [(hpos a (List.mem_cons_of_mem _ ha)).1, (hpos c (List.mem_cons_of_mem _ hc)).1]
        exact h
  · intro e he
    show ∃ f1 ∈ (⟨w, succL g L w, Bits.zero⟩ :: ⟨f.v, rest, b⟩ :: csr),
      upd st.W w (.live st.vn) f1.v = .live e.1
    rcases List.mem_cons.mp he with h | h
    · subst h; exact ⟨_, List.mem_cons_self .., upd_same _ _ _⟩
    · obtain ⟨f1, h1, hw1⟩ := hI.rsFrame e h
      rcases List.mem_cons.mp h1 with h' | h'
      · subst h'
        exact ⟨⟨f1.v, rest, b⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..),
          by show upd st.W w (.live st.vn) f1.v = _; rw [hW _ (hfw f1 (List.mem_cons_self ..))]; exact hw1⟩
      · exact ⟨f1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'),
          by rw [hW _ (hfw f1 (List.mem_cons_of_mem _ h'))]; exact hw1⟩
  · intro f1 h1
    rcases List.mem_cons.mp h1 with h | h
    · subst h; rw [pre_new]; rfl
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact hsuf
      · exact hI.csSuffix f1 (List.mem_cons_of_mem _ h)
  · exact ⟨⟨pre g L f, hpre⟩, tree_head (f := f) rfl hI.tree⟩
  · intro f1 h1 q hq1 hq2
    show Path g.E lv.Rg f1.v (upd st.vs st.vn w q)
    have hq2' : q < st.vn + 1 := hq2
    rcases List.mem_cons.mp h1 with h | h
    · subst h
      have : posW (upd st.W w (.live st.vn)) w = st.vn := posW_live (upd_same _ _ _)
      have hq : q = st.vn := by
        have : st.vn ≤ q := by rw [← this]; exact hq1
        omega
      subst hq; rw [upd_same]; exact Path.refl hRgw
    · -- an old frame (the top one with its list shortened, or one below)
      obtain ⟨f2, hf2, hv2⟩ : ∃ f2 ∈ f :: csr, f2.v = f1.v := by
        rcases List.mem_cons.mp h with h' | h'
        · exact ⟨f, List.mem_cons_self .., by rw [h']⟩
        · exact ⟨f1, List.mem_cons_of_mem _ h', rfl⟩
      have hp2 := hpos f2 hf2
      rw [← hv2] at hq1 ⊢
      rw [hp2.1] at hq1
      by_cases hq : q = st.vn
      · subst hq
        rw [upd_same]
        have hle := hftop f2 hf2
        have hfpos : posW st.W f.v = qf := posW_live hqf
        have p1 := hI.reachF f2 hf2 qf (by rw [← hfpos]; exact hle) hqf2
        rw [hvsf] at p1
        exact p1.snoc hstep
      · rw [upd_ne _ _ hq]
        exact hI.reachF f2 hf2 q hq1 (by omega)
  · intro q hq1 hq2
    show Path g.E lv.Rg (upd st.vs st.vn w q) (upd st.vs st.vn w (blk ((st.vn, vfacts g w) :: up) q))
    have hq2' : q < st.vn + 1 := hq2
    by_cases hq : q = st.vn
    · subst hq; rw [hblkn, upd_same]; exact Path.refl hRgw
    · have hlt : q < st.vn := by omega
      rw [hblk q hlt, upd_ne _ _ hq]
      have hb := (blk_lv hI hq1 hlt).2.2
      rw [upd_ne _ _ (by omega)]
      exact hI.reachR q hq1 hlt
  · intro q hq1 hq2 x hx
    have hq2' : q < st.vn + 1 := hq2
    show Cmp (upd st.W w (.live st.vn)) x.1 ∨ ∃ q', lv.vb ≤ q' ∧
      upd st.W w (.live st.vn) x.1 = .live q' ∧
      blk ((st.vn, vfacts g w) :: up) q' = blk ((st.vn, vfacts g w) :: up) q
    have hx' := (hex _ x).mp hx
    by_cases hq : q = st.vn
    · subst hq
      have : upd st.vs st.vn w st.vn = w := upd_same _ _ _
      exact absurd this hx'.1
    · have hlt : q < st.vn := by omega
      have hvq : upd st.vs st.vn w q = st.vs q := upd_ne _ _ hq
      rw [hvq] at hx'
      have hx1 := hnot q hq1 hlt x hx'.2
      rw [hcmp, hW _ hx1]
      rcases hI.closeNP q hq1 hlt x hx'.2 with h | ⟨q', h1, h2, h3⟩
      · exact Or.inl h
      · have hq' := (hI.liveInv x.1 q' h1 h2).1
        exact Or.inr ⟨q', h1, h2, by rw [hblk q' hq', hblk q hlt]; exact h3⟩
  · intro e he s
    show s.get e.2 = true ↔ ∃ q, lv.vb ≤ q ∧ q < st.vn + 1 ∧
      blk ((st.vn, vfacts g w) :: up) q = e.1 ∧
      (s.get (vfacts g (upd st.vs st.vn w q)) = true ∨
        ∃ x, ExNP g L (⟨w, succL g L w, Bits.zero⟩ :: ⟨f.v, rest, b⟩ :: csr)
          (upd st.vs st.vn w q) x ∧ LiveUp lv (upd st.W w (.live st.vn)) x.1 ∧ s.get x.2 = true)
    rcases List.mem_cons.mp he with h | h
    · subst h
      constructor
      · intro hs
        exact ⟨st.vn, hI.vnb, Nat.lt_succ_self _, hblkn, Or.inl (by rw [upd_same]; exact hs)⟩
      · intro ⟨q, hq1, hq2, hb, hf⟩
        have hq : q = st.vn := by
          by_cases hq : q = st.vn
          · exact hq
          · have hlt : q < st.vn := by omega
            rw [hblk q hlt] at hb
            have := (blk_lv hI hq1 hlt).2.2
            omega
        subst hq
        rcases hf with hf | ⟨x, hx, _, _⟩
        · rw [upd_same] at hf; exact hf
        · rw [upd_same] at hx
          exact absurd rfl ((hex _ x).mp hx).1
    · have he1 := hI.upRange e h
      rw [hI.bits e h s]
      constructor
      · intro ⟨q, hq1, hq2, hb, hf⟩
        refine ⟨q, hq1, by omega, by rw [hblk q hq2]; exact hb, ?_⟩
        have hvq : upd st.vs st.vn w q = st.vs q := upd_ne _ _ (by omega)
        rw [hvq]
        rcases hf with hf | ⟨x, hx, ⟨q', hq1', hq'⟩, hs⟩
        · exact Or.inl hf
        · have hx1 := hnot q hq1 hq2 x hx
          refine Or.inr ⟨x, (hex _ x).mpr ⟨hvsw q hq1 hq2, hx⟩, ⟨q', hq1', ?_⟩, hs⟩
          rw [hW _ hx1]; exact hq'
      · intro ⟨q, hq1, hq2, hb, hf⟩
        have hq : q ≠ st.vn := by
          intro hq; subst hq; rw [hblkn] at hb; omega
        have hlt : q < st.vn := by omega
        refine ⟨q, hq1, hlt, by rw [← hblk q hlt]; exact hb, ?_⟩
        have hvq : upd st.vs st.vn w q = st.vs q := upd_ne _ _ hq
        rw [hvq] at hf
        rcases hf with hf | ⟨x, hx, ⟨q', hq1', hq'⟩, hs⟩
        · exact Or.inl hf
        · have hx2 := ((hex _ x).mp hx).2
          have hx1 := hnot q hq1 hlt x hx2
          refine Or.inr ⟨x, hx2, ⟨q', hq1', ?_⟩, hs⟩
          rw [hW _ hx1] at hq'; exact hq'
  · intro v hv hc x hx
    rw [hcmp] at hc ⊢
    exact hI.cmpClose v hv hc x hx
  · intro v hv hc
    have hc' := (hcmp v).mp hc
    have hvw : v ≠ w := fun he => hwcmp (he ▸ hc')
    show upd st.W w (.live st.vn) v = .acc ↔ _
    rw [hW v hvw]
    exact hI.decided v hv hc'
  · obtain ⟨nd, h1, h2, h3⟩ := hI.defs
    refine ⟨nd, h1, h2, fun v => ?_⟩
    rw [h3 v, hcmp]
  · refine ⟨fun v _ h => ?_, fun v h => (hcmp v).mpr h⟩
    by_cases hvw : v = w
    · subst hvw; exact absurd hfr h
    · rw [hW v hvw]; exact h

theorem forall_top {f f' : Frame} {csr : List Frame} (hv : f'.v = f.v) {P : Nat → Prop}
    (h : ∀ f1 ∈ f :: csr, P f1.v) : ∀ f1 ∈ f' :: csr, P f1.v := by
  intro f1 h1
  rcases List.mem_cons.mp h1 with h' | h'
  · subst h'; rw [hv]; exact h f (List.mem_cons_self ..)
  · exact h f1 (List.mem_cons_of_mem _ h')

theorem exists_top {f f' : Frame} {csr : List Frame} (hv : f'.v = f.v) {P : Nat → Prop}
    (h : ∃ f1 ∈ f :: csr, P f1.v) : ∃ f1 ∈ f' :: csr, P f1.v := by
  obtain ⟨f1, h1, hp⟩ := h
  rcases List.mem_cons.mp h1 with h' | h'
  · subst h'; exact ⟨f', List.mem_cons_self .., by rw [hv]; exact hp⟩
  · exact ⟨f1, List.mem_cons_of_mem _ h', hp⟩

theorem pairwise_top {f f' : Frame} {csr : List Frame} (hv : f'.v = f.v) {R : Nat → Nat → Prop}
    (h : (f :: csr).Pairwise (fun a c => R a.v c.v)) :
    (f' :: csr).Pairwise (fun a c => R a.v c.v) := by
  have h' := List.pairwise_cons.mp h
  exact List.pairwise_cons.mpr ⟨fun c hc => by rw [hv]; exact h'.1 c hc, h'.2⟩

/-- A successor of a vertex of the region: fresh or live here (and in the region), or complete. -/
theorem succ_status {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {up : List (Nat × Bits)}
    {cs : List Frame} (ok : LvOK g L lv) (hI : Inv g L lv st up cs) {u : Nat} (hu : lv.Rg u)
    {e : Nat × Bits} (he : e ∈ succL g L u) :
    (lv.Rg e.1 ∧ st.W e.1 = lv.fr) ∨ (lv.Rg e.1 ∧ LiveUp lv st.W e.1) ∨ Cmp st.W e.1 := by
  by_cases hr : lv.Rg e.1
  · rcases hI.status e.1 hr with h | h | h
    · exact Or.inl ⟨hr, h⟩
    · exact Or.inr (Or.inl ⟨hr, h⟩)
    · exact Or.inr (Or.inr h)
  · rcases ok.p2 u hu e he with h | h
    · exact absurd h hr
    · right; right; unfold Cmp; rw [hI.outside e.1 hr]; exact h

/-- The skip of a complete successor. -/
theorem inv_skip {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {up : List (Nat × Bits)}
    {f : Frame} {csr : List Frame} {w : Nat} {b : Bits} {rest : List (Nat × Bits)}
    (hI : Inv g L lv st up (f :: csr)) (hl : f.list = (w, b) :: rest) (hc : Cmp st.W w) :
    Inv g L lv { st with CS := ⟨f.v, rest, f.pending⟩ :: (csr ++ lv.lowCS) } up
      (⟨f.v, rest, f.pending⟩ :: csr) := by
  have hfs := hI.csSuffix f (List.mem_cons_self ..)
  obtain ⟨hpre, hsuf⟩ := pre_pop (pd := f.pending) hl hfs
  have hex := exnp_top (cs0 := csr) (f := f) (f' := ⟨f.v, rest, f.pending⟩) rfl hpre
  refine Inv.mk hI.stop hI.rs rfl hI.vnb hI.vsLow hI.liveVS hI.liveInv hI.vsRg hI.outside
    hI.status hI.upEmpty ?_ hI.upRange hI.upSorted hI.upBase ?_ ?_ ?_ ?_ ?_ ?_ hI.reachR ?_ ?_
    hI.cmpClose hI.decided hI.defs
  · exact ⟨fun h => (by cases h), fun h => absurd (hI.csEmpty.mpr h) (by simp)⟩
  · exact forall_top (f := f) (f' := ⟨f.v, rest, f.pending⟩) (P := fun v => ∃ q, lv.vb ≤ q ∧ st.W v = .live q) rfl hI.csLive
  · exact pairwise_top (f := f) (f' := ⟨f.v, rest, f.pending⟩) (R := fun a c => posW st.W c < posW st.W a) rfl hI.csSorted
  · intro e he
    exact exists_top (f := f) (f' := ⟨f.v, rest, f.pending⟩) (P := fun v => st.W v = .live e.1) rfl (hI.rsFrame e he)
  · intro f1 h1
    rcases List.mem_cons.mp h1 with h | h
    · subst h; exact hsuf
    · exact hI.csSuffix f1 (List.mem_cons_of_mem _ h)
  · exact tree_head (f := f) rfl hI.tree
  · exact forall_top (f := f) (f' := ⟨f.v, rest, f.pending⟩) (P := fun v => ∀ q, posW st.W v ≤ q → q < st.vn → Path g.E lv.Rg v (st.vs q))
      rfl hI.reachF
  · intro q h1 h2 x hx
    rcases (hex _ x).mp hx with h | ⟨_, h⟩
    · exact hI.closeNP q h1 h2 x h
    · subst h; exact Or.inl hc
  · intro e he sl
    rw [hI.bits e he sl]
    constructor
    · intro ⟨q, h1, h2, h3, h4⟩
      refine ⟨q, h1, h2, h3, ?_⟩
      rcases h4 with h | ⟨x, hx, hl', hs⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, (hex _ x).mpr (Or.inl hx), hl', hs⟩
    · intro ⟨q, h1, h2, h3, h4⟩
      refine ⟨q, h1, h2, h3, ?_⟩
      rcases h4 with h | ⟨x, hx, hl', hs⟩
      · exact Or.inl h
      · rcases (hex _ x).mp hx with h | ⟨_, h⟩
        · exact Or.inr ⟨x, h, hl', hs⟩
        · subst h
          obtain ⟨q', _, hq'⟩ := hl'
          exact absurd hq' (cmp_not_live hc)

/-- ExNP after the pop of the top frame (not a root): the frame below gets its tree edge. -/
theorem exnp_poptop {g : Gr} {L : Nat → Bool} {f f1 : Frame} {csr : List Frame}
    (hpf : pre g L f = succL g L f.v) (hp1 : ∃ p', pre g L f1 = p' ++ [(f.v, f1.pending)])
    (hne : ∀ f2 ∈ f1 :: csr, f2.v ≠ f.v) (u : Nat) (x : Nat × Bits) :
    ExNP g L (f1 :: csr) u x ↔ ExNP g L (f :: f1 :: csr) u x ∨ (f1.v = u ∧ x = (f.v, f1.pending)) := by
  obtain ⟨p', hp'⟩ := hp1
  simp only [ExNP, NPtop, NPrest]
  rw [hp', List.dropLast_concat, hpf]
  constructor
  · intro h
    rcases h with (⟨h1, h2⟩ | h) | ⟨h1, h2⟩
    · rw [List.mem_append, List.mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · by_cases hu : f.v = u
      · subst hu; exact Or.inl (Or.inl (Or.inl ⟨rfl, h2⟩))
      · refine Or.inl (Or.inr ⟨fun f2 hf2 => ?_, h2⟩)
        rcases List.mem_cons.mp hf2 with h | h
        · subst h; exact hu
        · exact h1 f2 h
  · intro h
    rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩ | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · subst h1
      refine Or.inr ⟨fun f2 hf2 he => hne f2 hf2 he, h2⟩
    · exact Or.inl (Or.inl ⟨h1, List.mem_append_left _ h2⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨fun f2 hf2 => h1 f2 (List.mem_cons_of_mem _ hf2), h2⟩
    · exact Or.inl (Or.inl ⟨h1, by rw [h2]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩)

/-- The pop of a frame that is not a root: its tree edge is counted in the top block. -/
theorem inv_nonroot {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {p : Nat} {a : Bits}
    {upr : List (Nat × Bits)} {f f1 : Frame} {csr : List Frame}
    (hI : Inv g L lv st ((p, a) :: upr) (f :: f1 :: csr)) (hl : f.list = [])
    (hnr : st.W f.v ≠ .live p) :
    Inv g L lv { st with CS := f1 :: (csr ++ lv.lowCS), RS := (p, a.or f1.pending) :: (upr ++ lv.lowRS) }
      ((p, a.or f1.pending) :: upr) (f1 :: csr) := by
  have hfs := hI.csSuffix f (List.mem_cons_self ..)
  rw [hl, List.append_nil] at hfs
  have htree : ∃ p', pre g L f1 = p' ++ [(f.v, f1.pending)] := hI.tree.1
  have hbelow := frames_below hI
  have hne : ∀ f2 ∈ f1 :: csr, f2.v ≠ f.v := fun f2 h => (hbelow f2 h).2
  have hex := exnp_poptop hfs htree hne
  obtain ⟨qf, hqf1, hqf⟩ := hI.csLive f (List.mem_cons_self ..)
  obtain ⟨hqf2, hvsf⟩ := hI.liveInv f.v qf hqf1 hqf
  obtain ⟨q1, hq11, hq1⟩ := hI.csLive f1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨hq12, hvs1⟩ := hI.liveInv f1.v q1 hq11 hq1
  have hpf : p ≤ qf := by
    have := up_le_top hI (p, a) (List.mem_cons_self ..); rw [posW_live hqf] at this; exact this
  have hpne : p ≠ qf := fun h => hnr (by rw [h]; exact hqf)
  -- the head entry is the position of a frame below the top, so at most that of `f1`
  have hp1 : p ≤ q1 := by
    obtain ⟨f2, h2, hw2⟩ := hI.rsFrame (p, a) (List.mem_cons_self ..)
    rcases List.mem_cons.mp h2 with h | h
    · subst h; exact absurd hw2 hnr
    · rcases List.mem_cons.mp h with h' | h'
      · subst h'; rw [hq1] at hw2; cases hw2; exact Nat.le_refl _
      · have hs := List.pairwise_cons.mp (List.pairwise_cons.mp hI.csSorted).2
        have := hs.1 f2 h'
        rw [posW_live hw2, posW_live hq1] at this
        exact Nat.le_of_lt this
  have hblk : ∀ q, blk ((p, a.or f1.pending) :: upr) q = blk ((p, a) :: upr) q := fun _ => rfl
  have hsorted := List.pairwise_cons.mp hI.upSorted
  have hpos1 : ∀ q, lv.vb ≤ q → q < st.vn → st.vs q = f1.v → q = q1 := by
    intro q h1 h2 he
    have := hI.liveVS q h1 h2
    rw [he, hq1] at this
    cases this; rfl
  have hbq1 : blk ((p, a) :: upr) q1 = p := by
    show (if p ≤ q1 then p else blk upr q1) = p; rw [if_pos hp1]
  have hbqf : blk ((p, a) :: upr) qf = p := by
    show (if p ≤ qf then p else blk upr qf) = p; rw [if_pos hpf]
  refine Inv.mk hI.stop rfl rfl hI.vnb hI.vsLow hI.liveVS hI.liveInv hI.vsRg hI.outside
    hI.status ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hI.tree.2 ?_ ?_ ?_ ?_ hI.cmpClose hI.decided hI.defs
  · exact ⟨fun h => (by cases h), fun h => absurd (hI.upEmpty.mpr h) (by simp)⟩
  · exact ⟨fun h => (by cases h), fun h => absurd (hI.csEmpty.mpr h) (by simp)⟩
  · intro e he
    rcases List.mem_cons.mp he with h | h
    · subst h; exact hI.upRange (p, a) (List.mem_cons_self ..)
    · exact hI.upRange e (List.mem_cons_of_mem _ h)
  · exact List.pairwise_cons.mpr ⟨fun e he => hsorted.1 e he, hsorted.2⟩
  · intro hn
    obtain ⟨e, he, h⟩ := hI.upBase hn
    rcases List.mem_cons.mp he with h' | h'
    · subst h'; exact ⟨_, List.mem_cons_self .., h⟩
    · exact ⟨e, List.mem_cons_of_mem _ h', h⟩
  · exact fun f2 h => hI.csLive f2 (List.mem_cons_of_mem _ h)
  · exact (List.pairwise_cons.mp hI.csSorted).2
  · intro e he
    rcases List.mem_cons.mp he with h | h
    · subst h
      obtain ⟨f2, h2, hw2⟩ := hI.rsFrame (p, a) (List.mem_cons_self ..)
      rcases List.mem_cons.mp h2 with h' | h'
      · subst h'; exact absurd hw2 hnr
      · exact ⟨f2, h', hw2⟩
    · obtain ⟨f2, h2, hw2⟩ := hI.rsFrame e (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp h2 with h' | h'
      · subst h'
        rw [hqf] at hw2; cases hw2
        have := hsorted.1 e h
        omega
      · exact ⟨f2, h', hw2⟩
  · exact fun f2 h => hI.csSuffix f2 (List.mem_cons_of_mem _ h)
  · exact fun f2 h => hI.reachF f2 (List.mem_cons_of_mem _ h)
  · exact fun q h1 h2 => hI.reachR q h1 h2
  · intro q h1 h2 x hx
    rcases (hex _ x).mp hx with h | ⟨he, hx'⟩
    · exact hI.closeNP q h1 h2 x h
    · subst hx'
      have hq := hpos1 q h1 h2 he.symm
      rw [hq]
      exact Or.inr ⟨qf, hqf1, hqf, by
        show blk ((p, a) :: upr) qf = blk ((p, a) :: upr) q1; rw [hbqf, hbq1]⟩
  · intro e he sl
    rcases List.mem_cons.mp he with h | h
    · subst h
      show sl.get (a.or f1.pending) = true ↔ _
      rw [get_or, Bool.or_eq_true, hI.bits (p, a) (List.mem_cons_self ..) sl]
      constructor
      · intro hh
        rcases hh with ⟨q, h1, h2, h3, h4⟩ | hpd
        · refine ⟨q, h1, h2, h3, ?_⟩
          rcases h4 with h | ⟨x, hx, hl', hs⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, (hex _ x).mpr (Or.inl hx), hl', hs⟩
        · exact ⟨q1, hq11, hq12, hbq1, Or.inr ⟨(f.v, f1.pending),
            (hex _ _).mpr (Or.inr ⟨hvs1.symm, rfl⟩), ⟨qf, hqf1, hqf⟩, hpd⟩⟩
      · intro ⟨q, h1, h2, h3, h4⟩
        rcases h4 with h | ⟨x, hx, hl', hs⟩
        · exact Or.inl ⟨q, h1, h2, h3, Or.inl h⟩
        · rcases (hex _ x).mp hx with h | ⟨_, hx'⟩
          · exact Or.inl ⟨q, h1, h2, h3, Or.inr ⟨x, h, hl', hs⟩⟩
          · subst hx'; exact Or.inr hs
    · have hlt := hsorted.1 e h
      show sl.get e.2 = true ↔ ∃ q, lv.vb ≤ q ∧ q < st.vn ∧ blk ((p, a) :: upr) q = e.1 ∧ _
      rw [hI.bits e (List.mem_cons_of_mem _ h) sl]
      constructor
      · intro ⟨q, h1, h2, h3, h4⟩
        refine ⟨q, h1, h2, h3, ?_⟩
        rcases h4 with h | ⟨x, hx, hl', hs⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, (hex _ x).mpr (Or.inl hx), hl', hs⟩
      · intro ⟨q, h1, h2, h3, h4⟩
        refine ⟨q, h1, h2, h3, ?_⟩
        rcases h4 with h | ⟨x, hx, hl', hs⟩
        · exact Or.inl h
        · rcases (hex _ x).mp hx with h | ⟨he', _⟩
          · exact Or.inr ⟨x, h, hl', hs⟩
          · have hq := hpos1 q h1 h2 he'.symm
            rw [hq, hbq1] at h3
            omega

/-- The OR of the bits of a list of entries onto `a`, in the order of `mergeRS`. -/
def orAll (a : Bits) (l : List (Nat × Bits)) : Bits := l.foldl (fun c e => c.or e.2) a

theorem get_orAll (s : Sel) : ∀ (l : List (Nat × Bits)) (a : Bits),
    s.get (orAll a l) = true ↔ s.get a = true ∨ ∃ e ∈ l, s.get e.2 = true
  | [], a => by simp [orAll]
  | e :: l, a => by
    show s.get (orAll (a.or e.2) l) = true ↔ _
    rw [get_orAll s l (a.or e.2), get_or, Bool.or_eq_true]
    constructor
    · intro h
      rcases h with (h | h) | ⟨e', he', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, List.mem_cons_self .., h⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h⟩
    · intro h
      rcases h with h | ⟨e', he', h⟩
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp he' with h' | h'
        · subst h'; exact Or.inl (Or.inr h)
        · exact Or.inr ⟨e', h', h⟩

/-- The merge pops the entries above `pw` and ORs their bits into the entry that holds `pw`. -/
theorem merge_split (pw : Nat) (low : List (Nat × Bits)) : ∀ (up : List (Nat × Bits)) (a : Bits),
    up.Pairwise (fun x y => y.1 < x.1) → (∃ e ∈ up, e.1 ≤ pw) →
    ∃ above pj bj r, up = above ++ (pj, bj) :: r ∧ (∀ e ∈ above, pw < e.1) ∧ pj ≤ pw ∧
      mergeRS pw a (up ++ low) = (pj, bj.or (orAll a above)) :: (r ++ low)
  | [], _, _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | (p, b) :: r, a, hs, hex => by
    by_cases hp : pw < p
    · have hex' : ∃ e ∈ r, e.1 ≤ pw := by
        obtain ⟨e, he, hle⟩ := hex
        rcases List.mem_cons.mp he with h | h
        · subst h; exact absurd hle (by simp; omega)
        · exact ⟨e, h, hle⟩
      obtain ⟨above, pj, bj, r', h1, h2, h3, h4⟩ :=
        merge_split pw low r (a.or b) (List.pairwise_cons.mp hs).2 hex'
      refine ⟨(p, b) :: above, pj, bj, r', by rw [h1]; rfl, ?_, h3, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with h | h
        · subst h; exact hp
        · exact h2 e h
      · show (if pw < p then mergeRS pw (a.or b) (r ++ low) else (p, b.or a) :: (r ++ low)) = _
        rw [if_pos hp]; exact h4
    · refine ⟨[], p, b, r, rfl, fun e he => absurd he List.not_mem_nil, by omega, ?_⟩
      show (if pw < p then mergeRS pw (a.or b) (r ++ low) else (p, b.or a) :: (r ++ low)) = _
      rw [if_neg hp]; rfl

theorem blk_skip : ∀ (above l : List (Nat × Bits)) (q : Nat), (∀ e ∈ above, q < e.1) →
    blk (above ++ l) q = blk l q
  | [], _, _, _ => rfl
  | (p, b) :: rest, l, q, h => by
    show (if p ≤ q then p else blk (rest ++ l) q) = _
    rw [if_neg (by have := h (p, b) (List.mem_cons_self ..); simp at this; omega)]
    exact blk_skip rest l q (fun e he => h e (List.mem_cons_of_mem _ he))

/-- The merge branch: an edge to a live vertex merges the blocks above it. -/
theorem inv_merge {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {up : List (Nat × Bits)}
    {f : Frame} {csr : List Frame} {w pw : Nat} {b : Bits} {rest : List (Nat × Bits)}
    (ok : LvOK g L lv) (hI : Inv g L lv st up (f :: csr)) (hl : f.list = (w, b) :: rest)
    (hw : st.W w = .live pw) :
    ∃ up', Inv g L lv
      { st with CS := ⟨f.v, rest, f.pending⟩ :: (csr ++ lv.lowCS), RS := mergeRS pw b st.RS }
      up' (⟨f.v, rest, f.pending⟩ :: csr) := by
  have hfs := hI.csSuffix f (List.mem_cons_self ..)
  obtain ⟨hpre, hsuf⟩ := pre_pop (pd := f.pending) hl hfs
  have hex := exnp_top (cs0 := csr) (f := f) (f' := ⟨f.v, rest, f.pending⟩) rfl hpre
  have hfmem : (w, b) ∈ succL g L f.v := by
    rw [← hfs, hl]; exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨qf, hqf1, hqf⟩ := hI.csLive f (List.mem_cons_self ..)
  obtain ⟨hqf2, hvsf⟩ := hI.liveInv f.v qf hqf1 hqf
  have hRgf : lv.Rg f.v := hvsf ▸ hI.vsRg qf hqf1 hqf2
  have hpw : lv.vb ≤ pw ∧ lv.Rg w := by
    rcases succ_status ok hI hRgf hfmem with ⟨_, h⟩ | ⟨hr, q, hq1, hq⟩ | h
    · exact absurd (hw ▸ h) (live_ne_fr ok pw)
    · rw [hw] at hq; cases hq; exact ⟨hq1, hr⟩
    · exact absurd hw (cmp_not_live h)
  obtain ⟨hpw2, hvsw⟩ := hI.liveInv w pw hpw.1 hw
  have hne : st.vn ≠ lv.vb := by omega
  obtain ⟨e0, he0, hb0⟩ := hI.upBase hne
  obtain ⟨above, pj, bj, r, hup, habove, hpj, hm⟩ :=
    merge_split pw lv.lowRS up b hI.upSorted ⟨e0, he0, by rw [hb0]; exact hpw.1⟩
  have hpjmem : (pj, bj) ∈ up := by rw [hup]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hpjqf : pj ≤ qf := by
    have := up_le_top hI (pj, bj) hpjmem; rw [posW_live hqf] at this; exact this
  have hsorted : ((pj, bj) :: r).Pairwise (fun x y => y.1 < x.1) := by
    have := hI.upSorted; rw [hup] at this; exact (List.pairwise_append.mp this).2.1
  have hrlt : ∀ e ∈ r, e.1 < pj := fun e he => (List.pairwise_cons.mp hsorted).1 e he
  -- the old and the new block of a position
  let up' : List (Nat × Bits) := (pj, bj.or (orAll b above)) :: r
  have hB'ge : ∀ q, pj ≤ q → blk up' q = pj := by
    intro q hq; show (if pj ≤ q then pj else blk r q) = pj; rw [if_pos hq]
  have hB'lt : ∀ q, q < pj → blk up' q = blk r q := by
    intro q hq; show (if pj ≤ q then pj else blk r q) = _; rw [if_neg (by omega)]
  have hBlt : ∀ q, q < pj → blk up q = blk r q := by
    intro q hq
    rw [hup, blk_skip above _ q (fun e he => by have := habove e he; omega)]
    show (if pj ≤ q then pj else blk r q) = _; rw [if_neg (by omega)]
  have hBge : ∀ q, lv.vb ≤ q → q < st.vn → pj ≤ q →
      pj ≤ blk up q ∧ ∃ e ∈ up, blk up q = e.1 ∧ (e = (pj, bj) ∨ e ∈ above) := by
    intro q h1 h2 h3
    obtain ⟨⟨e, he, hbe⟩, _, _⟩ := blk_lv hI h1 h2
    have hmax := (blk_spec hI.upSorted ⟨(pj, bj), hpjmem, h3⟩).2.2 (pj, bj) hpjmem h3
    refine ⟨hmax, e, he, hbe, ?_⟩
    rw [hup] at he
    rcases List.mem_append.mp he with h | h
    · exact Or.inr h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      · have := hrlt e h; omega
  have hBB : ∀ q, lv.vb ≤ q → q < st.vn → blk up' q = if pj ≤ blk up q then pj else blk up q := by
    intro q h1 h2
    by_cases hq : pj ≤ q
    · rw [hB'ge q hq, if_pos (hBge q h1 h2 hq).1]
    · have hlt : q < pj := by omega
      have := (blk_lv hI h1 h2).2.2
      rw [hB'lt q hlt, if_neg (by omega), hBlt q hlt]
  have hBpw : blk up' pw = pj := hB'ge pw hpj
  have hBqf : blk up' qf = pj := hB'ge qf hpjqf
  have hposf : ∀ q, lv.vb ≤ q → q < st.vn → st.vs q = f.v → q = qf := by
    intro q h1 h2 he
    have := hI.liveVS q h1 h2
    rw [he, hqf] at this
    cases this; rfl
  have hstep : Step g.E lv.Rg f.v w := by
    obtain ⟨x, hx, h1, h2⟩ := mem_succL_edge hfmem
    exact ⟨hRgf, hpw.2, x, hx, h1, h2⟩
  refine ⟨up', Inv.mk hI.stop ?_ rfl hI.vnb hI.vsLow hI.liveVS hI.liveInv hI.vsRg hI.outside
    hI.status ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hI.cmpClose hI.decided hI.defs⟩
  · show mergeRS pw b st.RS = ((pj, bj.or (orAll b above)) :: r) ++ lv.lowRS
    rw [hI.rs, hm]; rfl
  · exact ⟨fun h => absurd h (List.cons_ne_nil _ _), fun h => absurd h hne⟩
  · exact ⟨fun h => (by cases h), fun h => absurd (hI.csEmpty.mpr h) (by simp)⟩
  · intro e he
    rcases List.mem_cons.mp he with h | h
    · subst h; exact hI.upRange (pj, bj) hpjmem
    · exact hI.upRange e (by rw [hup]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  · exact List.pairwise_cons.mpr ⟨fun e he => hrlt e he, (List.pairwise_cons.mp hsorted).2⟩
  · intro _
    rw [hup] at he0
    rcases List.mem_append.mp he0 with h | h
    · have := habove e0 h; omega
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact ⟨_, List.mem_cons_self .., hb0⟩
      · exact ⟨e0, List.mem_cons_of_mem _ h, hb0⟩
  · exact forall_top (f := f) (f' := ⟨f.v, rest, f.pending⟩)
      (P := fun v => ∃ q, lv.vb ≤ q ∧ st.W v = .live q) rfl hI.csLive
  · exact pairwise_top (f := f) (f' := ⟨f.v, rest, f.pending⟩)
      (R := fun a c => posW st.W c < posW st.W a) rfl hI.csSorted
  · intro e he
    have hmem : ∃ e' ∈ up, e'.1 = e.1 := by
      rcases List.mem_cons.mp he with h | h
      · subst h; exact ⟨(pj, bj), hpjmem, rfl⟩
      · exact ⟨e, by rw [hup]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h), rfl⟩
    obtain ⟨e', he', hee⟩ := hmem
    rw [← hee]
    exact exists_top (f := f) (f' := ⟨f.v, rest, f.pending⟩) (P := fun v => st.W v = .live e'.1) rfl
      (hI.rsFrame e' he')
  · intro f1 h1
    rcases List.mem_cons.mp h1 with h | h
    · subst h; exact hsuf
    · exact hI.csSuffix f1 (List.mem_cons_of_mem _ h)
  · exact tree_head (f := f) rfl hI.tree
  · exact forall_top (f := f) (f' := ⟨f.v, rest, f.pending⟩)
      (P := fun v => ∀ q, posW st.W v ≤ q → q < st.vn → Path g.E lv.Rg v (st.vs q)) rfl hI.reachF
  · intro q h1 h2
    show Path g.E lv.Rg (st.vs q) (st.vs (blk up' q))
    by_cases hq : pj ≤ q
    · rw [hB'ge q hq]
      obtain ⟨_, e, he, hbe, hor⟩ := hBge q h1 h2 hq
      have p1 := hI.reachR q h1 h2
      rw [hbe] at p1
      rcases hor with h | h
      · subst h; exact p1
      · obtain ⟨fe, hfe, hwe, hvse⟩ := entry_vertex hI he
        have hle := up_le_top hI e he
        rw [posW_live hqf] at hle
        have p2 := hI.reachF fe hfe qf (by rw [posW_live hwe]; exact hle) hqf2
        rw [hvsf] at p2
        have p3 := hI.reachR pw hpw.1 hpw2
        rw [hvsw] at p3
        have hbpw : blk up pw = pj := by
          rw [hup, blk_skip above _ pw habove]
          show (if pj ≤ pw then pj else blk r pw) = pj; rw [if_pos hpj]
        rw [hbpw] at p3
        rw [hvse] at p1
        exact p1.trans ((p2.snoc hstep).trans p3)
    · have hlt : q < pj := by omega
      rw [hB'lt q hlt, ← hBlt q hlt]
      exact hI.reachR q h1 h2
  · intro q h1 h2 x hx
    rcases (hex _ x).mp hx with h | ⟨he, hx'⟩
    · rcases hI.closeNP q h1 h2 x h with h' | ⟨q', hq1, hq2, hq3⟩
      · exact Or.inl h'
      · have hq' := (hI.liveInv x.1 q' hq1 hq2).1
        exact Or.inr ⟨q', hq1, hq2, by rw [hBB q' hq1 hq', hBB q h1 h2, hq3]⟩
    · subst hx'
      have hq := hposf q h1 h2 he.symm
      rw [hq]
      exact Or.inr ⟨pw, hpw.1, hw, by rw [hBpw, hBqf]⟩
  · intro e he sl
    rcases List.mem_cons.mp he with h | h
    · subst h
      show sl.get (bj.or (orAll b above)) = true ↔ _
      rw [get_or, Bool.or_eq_true, get_orAll]
      constructor
      · intro hh
        have lift : ∀ e ∈ up, pj ≤ e.1 → sl.get e.2 = true → ∃ q, lv.vb ≤ q ∧ q < st.vn ∧
            blk up' q = pj ∧ (sl.get (vfacts g (st.vs q)) = true ∨ ∃ x,
              ExNP g L (⟨f.v, rest, f.pending⟩ :: csr) (st.vs q) x ∧ LiveUp lv st.W x.1 ∧
                sl.get x.2 = true) := by
          intro e he hge hs
          obtain ⟨q, h1, h2, h3, h4⟩ := (hI.bits e he sl).mp hs
          refine ⟨q, h1, h2, by rw [hBB q h1 h2, h3, if_pos hge], ?_⟩
          rcases h4 with h | ⟨x, hx, hl', hs'⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, (hex _ x).mpr (Or.inl hx), hl', hs'⟩
        rcases hh with h | h | ⟨e, he, h⟩
        · exact lift (pj, bj) hpjmem (Nat.le_refl _) h
        · exact ⟨qf, hqf1, hqf2, hBqf, Or.inr ⟨(w, b), (hex _ _).mpr (Or.inr ⟨hvsf.symm, rfl⟩),
            ⟨pw, hpw.1, hw⟩, h⟩⟩
        · exact lift e (by rw [hup]; exact List.mem_append_left _ he)
            (by have := habove e he; omega) h
      · intro ⟨q, h1, h2, h3, h4⟩
        have hq : pj ≤ q := by
          apply Classical.byContradiction
          intro hn
          have hlt : q < pj := by omega
          rw [hB'lt q hlt, ← hBlt q hlt] at h3
          have := (blk_lv hI h1 h2).2.2
          omega
        obtain ⟨_, e, he, hbe, hor⟩ := hBge q h1 h2 hq
        have old : sl.get e.2 = true ∨ sl.get b = true := by
          rcases h4 with h | ⟨x, hx, hl', hs'⟩
          · exact Or.inl ((hI.bits e he sl).mpr ⟨q, h1, h2, hbe, Or.inl h⟩)
          · rcases (hex _ x).mp hx with h | ⟨_, hx'⟩
            · exact Or.inl ((hI.bits e he sl).mpr ⟨q, h1, h2, hbe, Or.inr ⟨x, h, hl', hs'⟩⟩)
            · subst hx'; exact Or.inr hs'
        rcases old with h | h
        · rcases hor with h' | h'
          · subst h'; exact Or.inl h
          · exact Or.inr (Or.inr ⟨e, h', h⟩)
        · exact Or.inr (Or.inl h)
    · have hlt := hrlt e h
      have hmem : e ∈ up := by rw [hup]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      rw [hI.bits e hmem sl]
      have hiff : ∀ q, lv.vb ≤ q → q < st.vn → (blk up' q = e.1 ↔ blk up q = e.1) := by
        intro q h1 h2
        rw [hBB q h1 h2]
        by_cases hc : pj ≤ blk up q
        · rw [if_pos hc]; exact ⟨fun h => by omega, fun h => by omega⟩
        · rw [if_neg hc]
      constructor
      · intro ⟨q, h1, h2, h3, h4⟩
        refine ⟨q, h1, h2, (hiff q h1 h2).mpr h3, ?_⟩
        rcases h4 with h | ⟨x, hx, hl', hs'⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, (hex _ x).mpr (Or.inl hx), hl', hs'⟩
      · intro ⟨q, h1, h2, h3, h4⟩
        refine ⟨q, h1, h2, (hiff q h1 h2).mp h3, ?_⟩
        rcases h4 with h | ⟨x, hx, hl', hs'⟩
        · exact Or.inl h
        · rcases (hex _ x).mp hx with h | ⟨he', _⟩
          · exact Or.inr ⟨x, h, hl', hs'⟩
          · have hq := hposf q h1 h2 he'.symm
            rw [hq, hBqf] at h3
            omega

/-! ## 4. The root: the component, its bits, C1 (c) and C2 -/

theorem exnp_succ {g : Gr} {L : Nat → Bool} {cs : List Frame}
    (hsuf : ∀ f ∈ cs, pre g L f ++ f.list = succL g L f.v) {u : Nat} {x : Nat × Bits}
    (h : ExNP g L cs u x) : x ∈ succL g L u := by
  have hrest : ∀ (cs : List Frame), (∀ f ∈ cs, pre g L f ++ f.list = succL g L f.v) →
      NPrest g L cs u x → x ∈ succL g L u := by
    intro cs
    induction cs with
    | nil => intro _ h; exact h.elim
    | cons f r ih =>
      intro hs h
      rcases h with ⟨h1, h2⟩ | h
      · subst h1
        rw [← hs f (List.mem_cons_self ..)]
        exact List.mem_append_left _ (List.dropLast_subset _ h2)
      · exact ih (fun f' h' => hs f' (List.mem_cons_of_mem _ h')) h
  rcases h with h | ⟨_, h⟩
  · cases cs with
    | nil => exact h.elim
    | cons f r =>
      rcases h with ⟨h1, h2⟩ | h
      · subst h1
        rw [← hsuf f (List.mem_cons_self ..)]
        exact List.mem_append_left _ h2
      · exact hrest r (fun f' h' => hsuf f' (List.mem_cons_of_mem _ h')) h
  · exact h

/-- What holds at a root: the component `M = VS[p ..]` and its successors. -/
structure RootFacts (g : Gr) (L : Nat → Bool) (lv : Lv) (st : St) (p : Nat) (a : Bits) (r : Nat) :
    Prop where
  mem : ∀ v, v ∈ members st p ↔ SCC g.E lv.Rg r v
  live : ∀ v, v ∈ members st p → lv.Rg v ∧ ∃ q, lv.vb ≤ q ∧ p ≤ q ∧ st.W v = .live q
  close : ∀ v, v ∈ members st p → ∀ x ∈ succL g L v, x.1 ∈ members st p ∨ Cmp st.W x.1
  exact : Exact g a (fun v => v ∈ members st p)
  root : r ∈ members st p

theorem root_facts {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {p : Nat} {a : Bits}
    {upr : List (Nat × Bits)} {f : Frame} {csr : List Frame} (ok : LvOK g L lv)
    (hI : Inv g L lv st ((p, a) :: upr) (f :: csr)) (hl : f.list = []) (hr : st.W f.v = .live p) :
    RootFacts g L lv st p a f.v := by
  have hp1 := (hI.upRange (p, a) (List.mem_cons_self ..)).1
  obtain ⟨hp2, hvsp⟩ := hI.liveInv f.v p hp1 hr
  have hfs := hI.csSuffix f (List.mem_cons_self ..)
  rw [hl, List.append_nil] at hfs
  have hbge : ∀ q, p ≤ q → blk ((p, a) :: upr) q = p := by
    intro q hq; show (if p ≤ q then p else blk upr q) = p; rw [if_pos hq]
  have hbq : ∀ q, lv.vb ≤ q → q < st.vn → (blk ((p, a) :: upr) q = p ↔ p ≤ q) := by
    intro q h1 h2
    constructor
    · intro h; have := (blk_lv hI h1 h2).2.2; omega
    · exact hbge q
  have hfpos : posW st.W f.v = p := posW_live hr
  have hmem : ∀ v, v ∈ members st p ↔ ∃ q, p ≤ q ∧ q < st.vn ∧ st.vs q = v := fun v => mem_members
  -- every successor edge of a member was examined and is not pending
  have hexall : ∀ q, p ≤ q → q < st.vn → ∀ x ∈ succL g L (st.vs q), ExNP g L (f :: csr) (st.vs q) x := by
    intro q h1 h2 x hx
    by_cases hv : st.vs q = f.v
    · rw [hv] at hx ⊢
      exact Or.inl (Or.inl ⟨rfl, by rw [hfs]; exact hx⟩)
    · refine Or.inr ⟨fun f1 h1' he => ?_, hx⟩
      rcases List.mem_cons.mp h1' with h' | h'
      · subst h'; exact hv he.symm
      · have hb := (frames_below hI f1 h').1
        obtain ⟨q1, hq11, hq1⟩ := hI.csLive f1 h1'
        have hl1 := hI.liveVS q (by omega) h2
        rw [← he, hq1] at hl1
        cases hl1
        rw [posW_live hq1, hfpos] at hb
        omega
  have hclose : ∀ v, v ∈ members st p → ∀ x ∈ succL g L v, x.1 ∈ members st p ∨ Cmp st.W x.1 := by
    intro v hv x hx
    obtain ⟨q, h1, h2, hvq⟩ := (hmem v).mp hv
    subst hvq
    rcases hI.closeNP q (by omega) h2 x (hexall q h1 h2 x hx) with h | ⟨q', hq1, hq2, hq3⟩
    · exact Or.inr h
    · left
      obtain ⟨hq', hvs'⟩ := hI.liveInv x.1 q' hq1 hq2
      rw [hbge q h1] at hq3
      exact (hmem x.1).mpr ⟨q', (hbq q' hq1 hq').mp hq3, hq', hvs'⟩
  have hlive : ∀ v, v ∈ members st p → lv.Rg v ∧ ∃ q, lv.vb ≤ q ∧ p ≤ q ∧ st.W v = .live q := by
    intro v hv
    obtain ⟨q, h1, h2, hvq⟩ := (hmem v).mp hv
    subst hvq
    exact ⟨hI.vsRg q (by omega) h2, q, by omega, h1, hI.liveVS q (by omega) h2⟩
  have hroot : f.v ∈ members st p := (hmem f.v).mpr ⟨p, Nat.le_refl _, hp2, hvsp⟩
  -- the set of members and complete vertices is closed under the steps inside the region
  have hS : ∀ u w, Path g.E lv.Rg u w → (u ∈ members st p ∨ Cmp st.W u) →
      (w ∈ members st p ∨ Cmp st.W w) := by
    intro u w hp
    induction hp with
    | refl _ => exact id
    | @step y z w' s _ ih =>
      intro hy
      apply ih
      obtain ⟨hy1, hz1, x, hx, h1, h2⟩ := s
      by_cases he : x.src = x.dst
      · have hyz : y = z := h1.symm.trans (he.trans h2)
        rw [← hyz]; exact hy
      · have hsx : (z, efacts x) ∈ succL g L y := by
          rw [mem_succL]
          exact ⟨x, mem_E'.mpr ⟨hx, he⟩, h1, by rw [h2]; exact ok.rgL z hz1, by rw [h2]⟩
        rcases hy with hy | hy
        · exact hclose y hy _ hsx
        · exact Or.inr (hI.cmpClose y hy1 hy _ hsx)
  have hC : ∀ u w, Path g.E lv.Rg u w → Cmp st.W u → Cmp st.W w := by
    intro u w hp
    induction hp with
    | refl _ => exact id
    | @step y z w' s _ ih =>
      intro hy
      apply ih
      obtain ⟨hy1, hz1, x, hx, h1, h2⟩ := s
      by_cases he : x.src = x.dst
      · have hyz : y = z := h1.symm.trans (he.trans h2)
        rw [← hyz]; exact hy
      · have hsx : (z, efacts x) ∈ succL g L y := by
          rw [mem_succL]
          exact ⟨x, mem_E'.mpr ⟨hx, he⟩, h1, by rw [h2]; exact ok.rgL z hz1, by rw [h2]⟩
        exact hI.cmpClose y hy1 hy _ hsx
  refine ⟨fun v => ?_, hlive, hclose, ?_, hroot⟩
  · constructor
    · intro hv
      obtain ⟨q, h1, h2, hvq⟩ := (hmem v).mp hv
      subst hvq
      refine ⟨?_, ?_⟩
      · have := hI.reachF f (List.mem_cons_self ..) q (by rw [hfpos]; exact h1) h2
        exact this
      · have := hI.reachR q (by omega) h2
        rw [hbge q h1, hvsp] at this
        exact this
    · intro ⟨h1, h2⟩
      rcases hS f.v v h1 (Or.inl hroot) with h | h
      · exact h
      · exact absurd hr (cmp_not_live (hC v f.v h2 h))
  · intro sl
    rw [hI.bits (p, a) (List.mem_cons_self ..) sl]
    constructor
    · intro ⟨q, h1, h2, h3, h4⟩
      have hq : p ≤ q := (hbq q h1 h2).mp h3
      rcases h4 with h | ⟨x, hx, ⟨q', hq1, hq'⟩, hs⟩
      · exact Or.inl ⟨st.vs q, (hmem _).mpr ⟨q, hq, h2, rfl⟩, h⟩
      · have hxs := exnp_succ hI.csSuffix hx
        obtain ⟨y, hy, hy1, _, hye⟩ := mem_succL.mp hxs
        have hvq : st.vs q ∈ members st p := (hmem _).mpr ⟨q, hq, h2, rfl⟩
        rcases hclose _ hvq x hxs with hm | hc
        · refine Or.inr ⟨y, hy, by rw [hy1]; exact hvq, ?_, ?_⟩
          · rw [hye] at hm; exact hm
          · rw [hye] at hs; exact hs
        · exact absurd hq' (cmp_not_live hc)
    · intro h
      rcases h with ⟨v, hv, hs⟩ | ⟨x, hx, h1, h2, hs⟩
      · obtain ⟨q, hq1, hq2, hvq⟩ := (hmem v).mp hv
        subst hvq
        exact ⟨q, by omega, hq2, hbge q hq1, Or.inl hs⟩
      · obtain ⟨q, hq1, hq2, hvq⟩ := (hmem x.src).mp h1
        have hxs : (x.dst, efacts x) ∈ succL g L (st.vs q) := by
          rw [mem_succL]
          exact ⟨x, hx, hvq.symm, ok.rgL _ (hlive x.dst h2).1, rfl⟩
        obtain ⟨q', hq1', _, hq'⟩ := (hlive x.dst h2).2
        exact ⟨q, by omega, hq2, hbge q hq1, Or.inr ⟨(x.dst, efacts x), hexall q hq1 hq2 _ hxs,
          ⟨q', hq1', hq'⟩, hs⟩⟩

/-- C1 (c). "When decide(a, M, fresh) is called, M is an SCC of G' restricted to the vertices that
the current search may visit, and a = OR of vfacts over M and efacts over internal_G'(M) (every
such edge has been examined)." At a root of a level of the search (its region `Rg` = the vertices
that it may visit): `M = VS[p ..]` is the component of the root in G restricted to `Rg` (the same
set in G' by F1 (a)), and the bits are exact for it. -/
theorem c1c_decide {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {p : Nat} {a : Bits}
    {upr : List (Nat × Bits)} {f : Frame} {csr : List Frame} (ok : LvOK g L lv)
    (hI : Inv g L lv st ((p, a) :: upr) (f :: csr)) (hl : f.list = []) (hr : st.W f.v = .live p) :
    (∀ v, v ∈ members st p ↔ SCC g.E' lv.Rg f.v v) ∧ Exact g a (fun v => v ∈ members st p) := by
  have h := root_facts ok hI hl hr
  exact ⟨fun v => (h.mem v).trans (f1a_scc g lv.Rg f.v v), h.exact⟩

/-- C2, CORRECTED. "When refine(M, Rm) starts, every edge of E' from a vertex of M \ Rm whose target
is in L (an edge of succL) leads to a vertex of M or to a vertex with W in {DEAD, ACCEPTED}." (For
every vertex of M.) With `c2_nested`, the nested search starts on the region `M \ Rm` with the
hypotheses of a level (`LvOK`), so it visits only `M \ Rm`, and `search_spec` gives its
components as the SCCs of G restricted to `M \ Rm`. -/
theorem c2_refine {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {p : Nat} {a : Bits}
    {upr : List (Nat × Bits)} {f : Frame} {csr : List Frame} (ok : LvOK g L lv)
    (hI : Inv g L lv st ((p, a) :: upr) (f :: csr)) (hl : f.list = []) (hr : st.W f.v = .live p) :
    ∀ v, v ∈ members st p → ∀ x ∈ succL g L v, x.1 ∈ members st p ∨ Cmp st.W x.1 :=
  (root_facts ok hI hl hr).close

/-! ## 5. The root step: marks or a refinement, then `VS.truncate(p)` -/

/-- The examined edges after the pop of a root frame, for a vertex other than the root. -/
theorem exnp_pop1 {g : Gr} {L : Nat → Bool} {f : Frame} {csr : List Frame}
    (hpf : pre g L f = succL g L f.v) (ht : TreeOK g L (f :: csr))
    (hne : ∀ f2 ∈ csr, f2.v ≠ f.v) {u : Nat} (hu : u ≠ f.v) (x : Nat × Bits) :
    (ExNP g L (f :: csr) u x → ExNP g L csr u x) ∧ (ExNP g L csr u x → ExNP g L (f :: csr) u x ∨ x.1 = f.v) := by
  cases csr with
  | nil =>
    constructor
    · intro h
      rcases h with (⟨h1, _⟩ | h) | ⟨_, h2⟩
      · exact absurd h1.symm hu
      · exact h.elim
      · exact Or.inr ⟨fun _ h => absurd h List.not_mem_nil, h2⟩
    · intro h
      rcases h with h | ⟨_, h2⟩
      · exact h.elim
      · refine Or.inl (Or.inr ⟨fun f2 h2' => ?_, h2⟩)
        rcases List.mem_cons.mp h2' with h' | h'
        · subst h'; exact fun he => hu he.symm
        · exact absurd h' List.not_mem_nil
  | cons f1 r =>
    have hex := exnp_poptop (csr := r) hpf ht.1 hne u x
    constructor
    · intro h; exact hex.mpr (Or.inl h)
    · intro h
      rcases hex.mp h with h' | ⟨_, h'⟩
      · exact Or.inl h'
      · exact Or.inr (by rw [h'])

theorem scc_same {E : List Edge} {A : Nat → Prop} {r v : Nat} (h : SCC E A r v) :
    SCC E A v = SCC E A r := by
  funext w
  apply propext
  constructor
  · intro hw; exact ⟨h.1.trans hw.1, hw.2.trans h.2⟩
  · intro hw; exact ⟨h.2.trans hw.1, hw.2.trans h.1⟩

/-- Through a refinement that keeps `v`, the outcome is that of the kept set. -/
theorem today_refine {g : Gr} {A K' : Nat → Prop} {v : Nat} (hv : A v)
    (ht : turn g (SCC g.E A v) = .refine K') (o : Out) : Today g A v o ↔ Today g K' v o := by
  constructor
  · intro h
    cases h with
    | out h => exact absurd hv h
    | reject _ h => rw [ht] at h; cases h
    | acc _ h => rw [ht] at h; cases h
    | dfr _ h => rw [ht] at h; cases h
    | refine _ h h' => rw [ht] at h; cases h; exact h'
  · exact Today.refine hv ht

/-- The end of a root turn: the members are complete with the outcome of TODAY on the region, the
rest is unchanged; then `VS.truncate(p)` gives the invariant of the level without the top block. -/
theorem inv_finish {g : Gr} {L : Nat → Bool} {lv : Lv} {st st5 : St} {p : Nat} {a : Bits}
    {upr : List (Nat × Bits)} {f : Frame} {csr : List Frame} (ok : LvOK g L lv)
    (hI : Inv g L lv st ((p, a) :: upr) (f :: csr)) (hl : f.list = []) (hr : st.W f.v = .live p)
    (hRS : st5.RS = upr ++ lv.lowRS) (hCS : st5.CS = csr ++ lv.lowCS) (hstop : st5.stop = false)
    (hvs : ∀ q, q < st.vn → st5.vs q = st.vs q)
    (hWout : ∀ v, v ∉ members st p → st5.W v = st.W v)
    (hWin : ∀ v, v ∈ members st p → Cmp st5.W v ∧ (st5.W v = .acc ↔ Today g lv.Rg v .acc))
    (hdef : ∃ ndM, st5.DEF = ndM ++ st.DEF ∧ (∀ C ∈ ndM, C ≠ []) ∧
      ∀ v, (∃ C ∈ ndM, v ∈ C) ↔ (v ∈ members st p ∧ Today g lv.Rg v .dfr)) :
    Inv g L lv { st5 with vn := p } upr csr ∧ Mono lv st.W st5.W := by
  have RF := root_facts ok hI hl hr
  have hp1 := (hI.upRange (p, a) (List.mem_cons_self ..)).1
  obtain ⟨hp2, hvsp⟩ := hI.liveInv f.v p hp1 hr
  have hfs := hI.csSuffix f (List.mem_cons_self ..)
  rw [hl, List.append_nil] at hfs
  have hMpos : ∀ v, v ∈ members st p ↔ ∃ q, p ≤ q ∧ q < st.vn ∧ st.vs q = v := fun v => mem_members
  have hMnc : ∀ v, v ∈ members st p → ¬ Cmp st.W v := by
    intro v hv hc
    obtain ⟨_, q, _, _, hq⟩ := RF.live v hv
    exact cmp_not_live hc hq
  have hbelow : ∀ q, lv.vb ≤ q → q < p → st.vs q ∉ members st p := by
    intro q h1 h2 hm
    obtain ⟨q', hq1, hq2, hq'⟩ := (hMpos _).mp hm
    have e1 := hI.liveVS q h1 (by omega)
    have e2 := hI.liveVS q' (by omega) hq2
    rw [hq', e1] at e2
    cases e2
    omega
  have hliveb : ∀ v q, lv.vb ≤ q → st.W v = .live q → v ∉ members st p → q < p := by
    intro v q h1 h hn
    obtain ⟨hq, hvq⟩ := hI.liveInv v q h1 h
    apply Classical.byContradiction
    intro hc
    exact hn ((hMpos v).mpr ⟨q, by omega, hq, hvq⟩)
  have hsorted := List.pairwise_cons.mp hI.upSorted
  have hupr : ∀ e ∈ upr, e.1 < p := hsorted.1
  have hcsr : ∀ f1 ∈ csr, f1.v ∉ members st p ∧ posW st.W f1.v < p := by
    intro f1 h1
    have hb := (frames_below hI f1 h1).1
    obtain ⟨q, hq1, hq⟩ := hI.csLive f1 (List.mem_cons_of_mem _ h1)
    rw [posW_live hq, posW_live hr] at hb
    refine ⟨fun hm => ?_, by rw [posW_live hq]; exact hb⟩
    obtain ⟨_, q', hq1', hq2', hq'⟩ := RF.live f1.v hm
    rw [hq] at hq'; cases hq'; omega
  have hW5 : ∀ v, v ∉ members st p → st5.W v = st.W v := hWout
  have hbl : ∀ q, q < p → blk ((p, a) :: upr) q = blk upr q := by
    intro q hq; show (if p ≤ q then p else blk upr q) = _; rw [if_neg (by omega)]
  have hbge : ∀ q, p ≤ q → blk ((p, a) :: upr) q = p := by
    intro q hq; show (if p ≤ q then p else blk upr q) = p; rw [if_pos hq]
  have hfne : ∀ f2 ∈ csr, f2.v ≠ f.v := fun f2 h => (frames_below hI f2 h).2
  have hvsne : ∀ q, lv.vb ≤ q → q < p → st.vs q ≠ f.v := by
    intro q h1 h2 he
    exact hbelow q h1 h2 (he ▸ RF.root)
  have hcmp5 : ∀ v, Cmp st.W v → Cmp st5.W v := by
    intro v hv
    have : v ∉ members st p := fun hm => hMnc v hm hv
    unfold Cmp; rw [hW5 v this]; exact hv
  have hne0 : st.vn ≠ lv.vb := by omega
  refine ⟨Inv.mk hstop hRS hCS hp1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    ?_, hcmp5⟩
  all_goals try dsimp only
  · intro q hq; rw [hvs q (by omega)]; exact hI.vsLow q hq
  · intro q h1 h2
    rw [hvs q (by omega), hW5 _ (hbelow q h1 h2)]
    exact hI.liveVS q h1 (by omega)
  · intro v q h1 h
    by_cases hm : v ∈ members st p
    · exact absurd h (cmp_not_live (hWin v hm).1)
    · rw [hW5 v hm] at h
      have hq := hliveb v q h1 h hm
      exact ⟨hq, by rw [hvs q (by omega)]; exact (hI.liveInv v q h1 h).2⟩
  · intro q h1 h2; rw [hvs q (by omega)]; exact hI.vsRg q h1 (by omega)
  · intro v hv
    have : v ∉ members st p := fun hm => hv (RF.live v hm).1
    rw [hW5 v this]; exact hI.outside v hv
  · intro v hv
    by_cases hm : v ∈ members st p
    · exact Or.inr (Or.inr (hWin v hm).1)
    · rw [hW5 v hm]
      rcases hI.status v hv with h | ⟨q, hq1, hq⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨q, hq1, by rw [hW5 v hm]; exact hq⟩)
      · exact Or.inr (Or.inr (hcmp5 v h))
  · constructor
    · intro h
      obtain ⟨e, he, hb⟩ := hI.upBase hne0
      rcases List.mem_cons.mp he with h' | h'
      · subst h'; exact hb
      · rw [h] at h'; exact absurd h' List.not_mem_nil
    · intro h
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      have := hI.upRange e (List.mem_cons_of_mem _ he)
      have := hupr e he
      omega
  · have hup : upr = [] ↔ p = lv.vb := by
      constructor
      · intro h
        obtain ⟨e, he, hb⟩ := hI.upBase hne0
        rcases List.mem_cons.mp he with h' | h'
        · subst h'; exact hb
        · rw [h] at h'; exact absurd h' List.not_mem_nil
      · intro h
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e he
        have := hI.upRange e (List.mem_cons_of_mem _ he)
        have := hupr e he
        omega
    constructor
    · intro h
      apply hup.mp
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨f2, h2, hw2⟩ := hI.rsFrame e (List.mem_cons_of_mem _ he)
      rw [h] at h2
      rcases List.mem_cons.mp h2 with h' | h'
      · subst h'; rw [hr] at hw2; cases hw2; have := hupr e he; omega
      · exact absurd h' List.not_mem_nil
    · intro h
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro f1 h1
      obtain ⟨q, hq1, hq⟩ := hI.csLive f1 (List.mem_cons_of_mem _ h1)
      have := (hcsr f1 h1).2
      rw [posW_live hq] at this
      omega
  · intro e he
    exact ⟨(hI.upRange e (List.mem_cons_of_mem _ he)).1, hupr e he⟩
  · exact hsorted.2
  · intro hn
    obtain ⟨e, he, hb⟩ := hI.upBase hne0
    rcases List.mem_cons.mp he with h' | h'
    · subst h'; exact absurd hb hn
    · exact ⟨e, h', hb⟩
  · intro f1 h1
    obtain ⟨q, hq1, hq⟩ := hI.csLive f1 (List.mem_cons_of_mem _ h1)
    exact ⟨q, hq1, by rw [hW5 _ (hcsr f1 h1).1]; exact hq⟩
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_cons.mp hI.csSorted).2
    intro a1 c1 ha hc h
    have e1 : posW st5.W a1.v = posW st.W a1.v := by unfold posW; rw [hW5 _ (hcsr a1 ha).1]
    have e2 : posW st5.W c1.v = posW st.W c1.v := by unfold posW; rw [hW5 _ (hcsr c1 hc).1]
    rw [e1, e2]; exact h
  · intro e he
    obtain ⟨f2, h2, hw2⟩ := hI.rsFrame e (List.mem_cons_of_mem _ he)
    rcases List.mem_cons.mp h2 with h' | h'
    · subst h'; rw [hr] at hw2; cases hw2; have := hupr e he; omega
    · exact ⟨f2, h', by rw [hW5 _ (hcsr f2 h').1]; exact hw2⟩
  · exact fun f1 h1 => hI.csSuffix f1 (List.mem_cons_of_mem _ h1)
  · cases csr with
    | nil => trivial
    | cons f1 r => exact hI.tree.2
  · intro f1 h1 q hq1 hq2
    have e1 : posW st5.W f1.v = posW st.W f1.v := by unfold posW; rw [hW5 _ (hcsr f1 h1).1]
    rw [e1] at hq1
    rw [hvs q (by omega)]
    exact hI.reachF f1 (List.mem_cons_of_mem _ h1) q hq1 (by omega)
  · intro q h1 h2
    have hb := (blk_lv hI h1 (by omega)).2.2
    rw [← hbl q h2, hvs q (by omega), hvs _ (by omega)]
    exact hI.reachR q h1 (by omega)
  · intro q h1 h2 x hx
    rw [hvs q (by omega)] at hx
    rcases (exnp_pop1 hfs hI.tree hfne (hvsne q h1 h2) x).2 hx with h | h
    · rcases hI.closeNP q h1 (by omega) x h with h' | ⟨q', hq1, hq2, hq3⟩
      · exact Or.inl (hcmp5 _ h')
      · have hq' : q' < p := by
          apply Classical.byContradiction
          intro hc
          rw [hbge q' (by omega), hbl q h2] at hq3
          have := (blk_lv hI h1 (by omega)).2.2
          rw [hbl q h2] at this
          omega
        have hxm : x.1 ∉ members st p := by
          rw [← (hI.liveInv x.1 q' hq1 hq2).2]; exact hbelow q' hq1 hq'
        exact Or.inr ⟨q', hq1, by rw [hW5 _ hxm]; exact hq2,
          by rw [← hbl q' hq', ← hbl q h2]; exact hq3⟩
    · left; rw [h]; exact (hWin f.v RF.root).1
  · intro e he sl
    rw [hI.bits e (List.mem_cons_of_mem _ he) sl]
    have hep := hupr e he
    constructor
    · intro ⟨q, h1, h2, h3, h4⟩
      have hq : q < p := by
        apply Classical.byContradiction
        intro hc
        rw [hbge q (by omega)] at h3
        omega
      refine ⟨q, h1, hq, by rw [← hbl q hq]; exact h3, ?_⟩
      rw [hvs q (by omega)]
      rcases h4 with h | ⟨x, hx, ⟨q', hq1, hq'⟩, hs⟩
      · exact Or.inl h
      · have hx' := (exnp_pop1 hfs hI.tree hfne (hvsne q h1 hq) x).1 hx
        have hq'p : q' < p := by
          rcases hI.closeNP q h1 h2 x hx with hc | ⟨q'', hq1'', hq2'', hq3''⟩
          · exact absurd hq' (cmp_not_live hc)
          · rw [hq'] at hq2''; cases hq2''
            apply Classical.byContradiction
            intro hc
            rw [hbge q' (by omega), hbl q hq] at hq3''
            have := (blk_lv hI h1 h2).2.2
            rw [hbl q hq] at this
            omega
        have hxm : x.1 ∉ members st p := by
          rw [← (hI.liveInv x.1 q' hq1 hq').2]; exact hbelow q' hq1 hq'p
        exact Or.inr ⟨x, hx', ⟨q', hq1, by rw [hW5 _ hxm]; exact hq'⟩, hs⟩
    · intro ⟨q, h1, h2, h3, h4⟩
      refine ⟨q, h1, by omega, by rw [hbl q h2]; exact h3, ?_⟩
      rw [hvs q (by omega)] at h4
      rcases h4 with h | ⟨x, hx, ⟨q', hq1, hq'⟩, hs⟩
      · exact Or.inl h
      · rcases (exnp_pop1 hfs hI.tree hfne (hvsne q h1 h2) x).2 hx with h' | h'
        · by_cases hm : x.1 ∈ members st p
          · exact absurd hq' (cmp_not_live (hWin _ hm).1)
          · rw [hW5 _ hm] at hq'
            exact Or.inr ⟨x, h', ⟨q', hq1, hq'⟩, hs⟩
        · rw [h'] at hq'
          exact absurd hq' (cmp_not_live (hWin f.v RF.root).1)
  · intro v hv hc x hx
    by_cases hm : v ∈ members st p
    · rcases RF.close v hm x hx with h | h
      · exact (hWin _ h).1
      · exact hcmp5 _ h
    · rw [Cmp, hW5 v hm] at hc
      exact hcmp5 _ (hI.cmpClose v hv hc x hx)
  · intro v hv hc
    by_cases hm : v ∈ members st p
    · exact (hWin v hm).2
    · have hc' : Cmp st.W v := by unfold Cmp; rw [← hW5 v hm]; exact hc
      rw [hW5 v hm]; exact hI.decided v hv hc'
  · obtain ⟨nd, h1, h2, h3⟩ := hI.defs
    obtain ⟨ndM, m1, m2, m3⟩ := hdef
    refine ⟨ndM ++ nd, by rw [m1, h1, List.append_assoc], ?_, fun v => ?_⟩
    · intro C hC
      rcases List.mem_append.mp hC with h | h
      · exact m2 C h
      · exact h2 C h
    · constructor
      · intro ⟨C, hC, hv⟩
        rcases List.mem_append.mp hC with h | h
        · obtain ⟨hm, ht⟩ := (m3 v).mp ⟨C, h, hv⟩
          exact ⟨(RF.live v hm).1, (hWin v hm).1, ht⟩
        · obtain ⟨hr', hc, ht⟩ := (h3 v).mp ⟨C, h, hv⟩
          exact ⟨hr', hcmp5 v hc, ht⟩
      · intro ⟨hrg, hc, ht⟩
        by_cases hm : v ∈ members st p
        · obtain ⟨C, hC, hv⟩ := (m3 v).mpr ⟨hm, ht⟩
          exact ⟨C, List.mem_append_left _ hC, hv⟩
        · have hc' : Cmp st.W v := by unfold Cmp; rw [← hW5 v hm]; exact hc
          obtain ⟨C, hC, hv⟩ := (h3 v).mpr ⟨hrg, hc', ht⟩
          exact ⟨C, List.mem_append_right _ hC, hv⟩
  · intro v hv hn
    by_cases hm : v ∈ members st p
    · exact cmp_ne_fr ok (hWin v hm).1
    · rw [hW5 v hm]; exact hn

/-! ## 6. The start of a search, and the equations of `run` -/

/-- The visit of a start of the search (no frame of this level on CS). -/
theorem inv_start {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} {v0 : Nat} (ok : LvOK g L lv)
    (hI : Inv g L lv st [] []) (hR : lv.Rg v0) (hfr : st.W v0 = lv.fr) :
    Inv g L lv (visit g L st v0) [(st.vn, vfacts g v0)] [⟨v0, succL g L v0, Bits.zero⟩] ∧
    Mono lv st.W (upd st.W v0 (.live st.vn)) := by
  have hvn : st.vn = lv.vb := hI.upEmpty.mp rfl
  have hwcmp : ¬ Cmp st.W v0 := fun h => cmp_ne_fr ok h hfr
  have hW : ∀ v, v ≠ v0 → upd st.W v0 (.live st.vn) v = st.W v := fun v h => upd_ne _ _ h
  have hcmp : ∀ v, Cmp (upd st.W v0 (.live st.vn)) v ↔ Cmp st.W v := by
    intro v
    by_cases hv : v = v0
    · subst hv
      unfold Cmp
      rw [upd_same]
      exact ⟨fun h => (by rcases h with h | h <;> cases h), fun h => absurd h hwcmp⟩
    · unfold Cmp; rw [hW v hv]
  have hnolive : ∀ v q, lv.vb ≤ q → st.W v ≠ .live q := by
    intro v q h1 h
    have := (hI.liveInv v q h1 h).1
    omega
  have hq1 : ∀ q, lv.vb ≤ q → q < st.vn + 1 → q = st.vn := by intro q h1 h2; omega
  have hblk : ∀ q, blk [(st.vn, vfacts g v0)] q = (if st.vn ≤ q then st.vn else 0) := fun q => rfl
  have hexn : ∀ x, ¬ ExNP g L [⟨v0, succL g L v0, Bits.zero⟩] v0 x := by
    intro x h
    rcases h with (⟨_, h⟩ | h) | ⟨h, _⟩
    · rw [pre_new] at h; exact absurd h List.not_mem_nil
    · exact h.elim
    · exact h _ (List.mem_cons_self ..) rfl
  refine ⟨Inv.mk hI.stop ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial ?_ ?_ ?_ ?_ ?_
    ?_ ?_, ?_⟩
  all_goals try dsimp only [visit]
  · rw [hI.rs]; rfl
  · rw [hI.csq]; rfl
  · omega
  · intro q hq; rw [upd_ne _ _ (by omega)]; exact hI.vsLow q hq
  · intro q h1 h2
    rw [hq1 q h1 h2, upd_same, upd_same]
  · intro v q h1 h
    by_cases hv : v = v0
    · subst hv
      rw [upd_same] at h; cases h
      exact ⟨Nat.lt_succ_self _, upd_same _ _ _⟩
    · rw [hW v hv] at h; exact absurd h (hnolive v q h1)
  · intro q h1 h2; rw [hq1 q h1 h2, upd_same]; exact hR
  · intro v hv
    rw [hW v (fun he => hv (he ▸ hR))]; exact hI.outside v hv
  · intro v hv
    by_cases hvw : v = v0
    · subst hvw; exact Or.inr (Or.inl ⟨st.vn, by omega, upd_same _ _ _⟩)
    · rw [hW v hvw, hcmp v]
      rcases hI.status v hv with h | ⟨q, hq1', hq⟩ | h
      · exact Or.inl h
      · exact absurd hq (hnolive v q hq1')
      · exact Or.inr (Or.inr h)
  · exact ⟨fun h => (by cases h), fun h => (by omega)⟩
  · exact ⟨fun h => (by cases h), fun h => (by omega)⟩
  · intro e he
    rcases List.mem_cons.mp he with h | h
    · subst h; exact ⟨by omega, Nat.lt_succ_self _⟩
    · exact absurd h List.not_mem_nil
  · exact List.pairwise_singleton _ _
  · intro _; exact ⟨_, List.mem_cons_self .., hvn⟩
  · intro f1 h1
    rcases List.mem_cons.mp h1 with h | h
    · subst h; exact ⟨st.vn, by omega, upd_same _ _ _⟩
    · exact absurd h List.not_mem_nil
  · exact List.pairwise_singleton _ _
  · intro e he
    rcases List.mem_cons.mp he with h | h
    · subst h; exact ⟨_, List.mem_cons_self .., upd_same _ _ _⟩
    · exact absurd h List.not_mem_nil
  · intro f1 h1
    rcases List.mem_cons.mp h1 with h | h
    · subst h; rw [pre_new]; rfl
    · exact absurd h List.not_mem_nil
  · intro f1 h1 q hq0 h2
    rcases List.mem_cons.mp h1 with h | h
    · subst h
      have e0 : posW (upd st.W v0 (.live st.vn)) v0 = st.vn := posW_live (upd_same _ _ _)
      have hq0' : st.vn ≤ q := by rw [← e0]; exact hq0
      have : q = st.vn := by omega
      subst this; rw [upd_same]; exact Path.refl hR
    · exact absurd h List.not_mem_nil
  · intro q h1 h2
    rw [hq1 q h1 h2, hblk, if_pos (Nat.le_refl _), upd_same]; exact Path.refl hR
  · intro q h1 h2 x hx
    rw [hq1 q h1 h2, upd_same] at hx
    exact absurd hx (hexn x)
  · intro e he sl
    rcases List.mem_cons.mp he with h | h
    · subst h
      constructor
      · intro hs
        exact ⟨st.vn, by omega, Nat.lt_succ_self _, by rw [hblk, if_pos (Nat.le_refl _)],
          Or.inl (by rw [upd_same]; exact hs)⟩
      · intro ⟨q, h1, h2, _, h4⟩
        rw [hq1 q h1 h2, upd_same] at h4
        rcases h4 with h | ⟨x, hx, _⟩
        · exact h
        · exact absurd hx (hexn x)
    · exact absurd h List.not_mem_nil
  · intro v hv hc x hx
    rw [hcmp] at hc ⊢
    exact hI.cmpClose v hv hc x hx
  · intro v hv hc
    have hc' := (hcmp v).mp hc
    have hvw : v ≠ v0 := fun he => hwcmp (he ▸ hc')
    rw [hW v hvw]
    exact hI.decided v hv hc'
  · obtain ⟨nd, h1, h2, h3⟩ := hI.defs
    exact ⟨nd, h1, h2, fun v => by rw [h3 v, hcmp]⟩
  · refine ⟨fun v _ h => ?_, fun v h => (hcmp v).mpr h⟩
    by_cases hvw : v = v0
    · subst hvw; exact absurd hfr h
    · rw [hW v hvw]; exact h

theorem run_stop (g : Gr) (L : Nat → Bool) : ∀ (k : Nat) (fr : Word) (base : Nat) (st : St),
    st.stop = true → (run g L k fr base st).stop = true
  | 0, _, _, _, _ => rfl
  | k + 1, fr, base, st, h => by
    unfold run
    simp [h]

theorem search_stop (g : Gr) (L : Nat → Bool) (r : Word → Nat → St → St)
    (hr : ∀ fr base st, st.stop = true → (r fr base st).stop = true) (fr : Word) (st0 : St) :
    ∀ (l : List Nat) (st : St), st.stop = true →
      (l.foldl (fun st' v0 => if st'.W v0 = fr then r fr st0.CS.length (visit g L st' v0) else st')
        st).stop = true := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons v l ih =>
    intro st h
    simp only [List.foldl_cons]
    apply ih
    split
    · exact hr _ _ _ h
    · exact h

theorem run_eq_base {g : Gr} {L : Nat → Bool} {k : Nat} {fr : Word} {base : Nat} {st : St}
    (h1 : st.stop = false) (h2 : st.CS.length ≤ base) : run g L (k + 1) fr base st = st := by
  simp [run, h1, h2]

theorem run_eq_skip {g : Gr} {L : Nat → Bool} {k : Nat} {fr : Word} {base : Nat} {st : St}
    {f : Frame} {cs : List Frame} {w : Nat} {b : Bits} {rest : List (Nat × Bits)}
    (h1 : st.stop = false) (h2 : ¬ st.CS.length ≤ base) (hc : st.CS = f :: cs)
    (hl : f.list = (w, b) :: rest) (hw : isComplete (st.W w) = true) :
    run g L (k + 1) fr base st = run g L k fr base { st with CS := ⟨f.v, rest, f.pending⟩ :: cs } := by
  rw [hc] at h2
  simp only [List.length_cons] at h2
  simp only [run, h1, hc, hl, hw]
  simp [h2]

theorem run_eq_visit {g : Gr} {L : Nat → Bool} {k : Nat} {fr : Word} {base : Nat} {st : St}
    {f : Frame} {cs : List Frame} {w : Nat} {b : Bits} {rest : List (Nat × Bits)}
    (h1 : st.stop = false) (h2 : ¬ st.CS.length ≤ base) (hc : st.CS = f :: cs)
    (hl : f.list = (w, b) :: rest) (hw : isComplete (st.W w) = false) (hf : st.W w = fr) :
    run g L (k + 1) fr base st =
      run g L k fr base (visit g L { st with CS := ⟨f.v, rest, b⟩ :: cs } w) := by
  rw [hf] at hw
  rw [hc] at h2
  simp only [List.length_cons] at h2
  simp only [run, h1, hc, hl, hw, hf]
  simp [h2, hw]

theorem run_eq_merge {g : Gr} {L : Nat → Bool} {k : Nat} {fr : Word} {base : Nat} {st : St}
    {f : Frame} {cs : List Frame} {w pw : Nat} {b : Bits} {rest : List (Nat × Bits)}
    (h1 : st.stop = false) (h2 : ¬ st.CS.length ≤ base) (hc : st.CS = f :: cs)
    (hl : f.list = (w, b) :: rest) (hw : st.W w = .live pw) (hf : Word.live pw ≠ fr) :
    run g L (k + 1) fr base st = run g L k fr base
      { st with CS := ⟨f.v, rest, f.pending⟩ :: cs, RS := mergeRS pw b st.RS } := by
  rw [hc] at h2
  simp only [List.length_cons] at h2
  simp only [run, h1, hc, hl, hw, hf, isComplete]
  simp [hf, h2]

theorem run_eq_root {g : Gr} {L : Nat → Bool} {k : Nat} {fr : Word} {base : Nat} {st : St}
    {f : Frame} {cs : List Frame} {p : Nat} {a : Bits} {rs : List (Nat × Bits)}
    (h1 : st.stop = false) (h2 : ¬ st.CS.length ≤ base) (hc : st.CS = f :: cs)
    (hl : f.list = []) (hrs : st.RS = (p, a) :: rs) (hr : st.W f.v = .live p) :
    run g L (k + 1) fr base st = run g L k fr base
      { (match dec g a with
          | .refine rm =>
            search g L (run g L k) ((members st p).filter (fun v => !rm v)) .fresh
              { st with CS := cs, RS := rs, W := refineW st.W (members st p) rm }
          | d => markDec { st with CS := cs, RS := rs } (members st p) d) with vn := p } := by
  rw [hc] at h2
  simp only [List.length_cons] at h2
  simp only [run, h1, hc, hl, hrs, hr]
  simp [h2]

theorem run_eq_nonroot {g : Gr} {L : Nat → Bool} {k : Nat} {fr : Word} {base : Nat} {st : St}
    {f f1 : Frame} {cs : List Frame} {p : Nat} {a : Bits} {rs : List (Nat × Bits)}
    (h1 : st.stop = false) (h2 : ¬ st.CS.length ≤ base) (hc : st.CS = f :: f1 :: cs)
    (hl : f.list = []) (hrs : st.RS = (p, a) :: rs) (hr : st.W f.v ≠ .live p) :
    run g L (k + 1) fr base st =
      run g L k fr base { st with CS := f1 :: cs, RS := (p, a.or f1.pending) :: rs } := by
  rw [hc] at h2
  simp only [List.length_cons] at h2
  simp only [run, h1, hc, hl, hrs, hr]
  simp [h2]

/-! ## 7. C1 at every turn of `run`, and `search`, by induction on the fuel -/

/-- `run` keeps the invariant of its level at every turn and ends with the stacks of the level
empty (for every run that ends within its fuel). -/
def RunOK (g : Gr) (L : Nat → Bool) (k : Nat) : Prop :=
  ∀ (lv : Lv) (st : St) (up : List (Nat × Bits)) (cs : List Frame), LvOK g L lv → Inv g L lv st up cs →
    (run g L k lv.fr lv.lowCS.length st).stop = false →
    Inv g L lv (run g L k lv.fr lv.lowCS.length st) [] [] ∧
      Mono lv st.W (run g L k lv.fr lv.lowCS.length st).W

/-- `search` on a level: at its end every vertex of the region is complete, with the outcome of
TODAY on the region (the field `decided` of the invariant) and the deferred components (`defs`). -/
def SearchOK (g : Gr) (L : Nat → Bool) (k : Nat) : Prop :=
  ∀ (lv : Lv) (st : St) (starts : List Nat), LvOK g L lv → Inv g L lv st [] [] →
    (∀ v, lv.Rg v ↔ v ∈ starts) → (search g L (run g L k) starts lv.fr st).stop = false →
    Inv g L lv (search g L (run g L k) starts lv.fr st) [] [] ∧
      ∀ v, lv.Rg v → Cmp (search g L (run g L k) starts lv.fr st).W v

theorem no_live_empty {g : Gr} {L : Nat → Bool} {lv : Lv} {st : St} (hI : Inv g L lv st [] [])
    {v : Nat} : ¬ LiveUp lv st.W v := by
  intro ⟨q, h1, h⟩
  have := (hI.liveInv v q h1 h).1
  have := hI.upEmpty.mp rfl
  omega

theorem search_of_run {g : Gr} {L : Nat → Bool} {k : Nat} (hrun : RunOK g L k) : SearchOK g L k := by
  intro lv st starts ok hI hst hstop
  have hbase : st.CS.length = lv.lowCS.length := by rw [hI.csq]; rfl
  have hrs : ∀ fr base st', st'.stop = true → (run g L k fr base st').stop = true :=
    fun fr base st' h => run_stop g L k fr base st' h
  have loop : ∀ (l : List Nat) (st' : St), Inv g L lv st' [] [] → (∀ v ∈ l, lv.Rg v) →
      (l.foldl (fun st'' v0 => if st''.W v0 = lv.fr then
        run g L k lv.fr st.CS.length (visit g L st'' v0) else st'') st').stop = false →
      Inv g L lv (l.foldl (fun st'' v0 => if st''.W v0 = lv.fr then
        run g L k lv.fr st.CS.length (visit g L st'' v0) else st'') st') [] [] ∧
      (∀ v ∈ l, Cmp (l.foldl (fun st'' v0 => if st''.W v0 = lv.fr then
        run g L k lv.fr st.CS.length (visit g L st'' v0) else st'') st').W v) ∧
      (∀ v, Cmp st'.W v → Cmp (l.foldl (fun st'' v0 => if st''.W v0 = lv.fr then
        run g L k lv.fr st.CS.length (visit g L st'' v0) else st'') st').W v) := by
    intro l
    induction l with
    | nil => intro st' h _ _; exact ⟨h, fun v hv => absurd hv List.not_mem_nil, fun _ h => h⟩
    | cons v0 rest ih =>
      intro st' h hR hs
      simp only [List.foldl_cons] at hs ⊢
      have hs1 : (if st'.W v0 = lv.fr then run g L k lv.fr st.CS.length (visit g L st' v0)
          else st').stop = false := by
        apply Classical.byContradiction
        intro hn
        have : (if st'.W v0 = lv.fr then run g L k lv.fr st.CS.length (visit g L st' v0)
            else st').stop = true := by
          cases hh : (if st'.W v0 = lv.fr then run g L k lv.fr st.CS.length (visit g L st' v0)
            else st').stop
          · rw [hh] at hn; exact absurd rfl hn
          · rfl
        rw [search_stop g L (run g L k) hrs lv.fr st rest _ this] at hs
        cases hs
      have one : Inv g L lv (if st'.W v0 = lv.fr then run g L k lv.fr st.CS.length (visit g L st' v0)
          else st') [] [] ∧
          Cmp (if st'.W v0 = lv.fr then run g L k lv.fr st.CS.length (visit g L st' v0)
            else st').W v0 ∧
          ∀ v, Cmp st'.W v → Cmp (if st'.W v0 = lv.fr then
            run g L k lv.fr st.CS.length (visit g L st' v0) else st').W v := by
        by_cases hf : st'.W v0 = lv.fr
        · rw [if_pos hf] at hs1 ⊢
          obtain ⟨hI1, m1⟩ := inv_start ok h (hR v0 (List.mem_cons_self ..)) hf
          rw [hbase] at hs1 ⊢
          obtain ⟨hI2, m2⟩ := hrun lv _ _ _ ok hI1 hs1
          refine ⟨hI2, ?_, fun v hv => m2.2 v (m1.2 v hv)⟩
          have hne : (run g L k lv.fr lv.lowCS.length (visit g L st' v0)).W v0 ≠ lv.fr := by
            apply m2.1 v0 (hR v0 (List.mem_cons_self ..))
            show upd st'.W v0 (.live st'.vn) v0 ≠ lv.fr
            rw [upd_same]; exact live_ne_fr ok _
          rcases hI2.status v0 (hR v0 (List.mem_cons_self ..)) with h' | h' | h'
          · exact absurd h' hne
          · exact absurd h' (no_live_empty hI2)
          · exact h'
        · rw [if_neg hf]
          refine ⟨h, ?_, fun _ h => h⟩
          rcases h.status v0 (hR v0 (List.mem_cons_self ..)) with h' | h' | h'
          · exact absurd h' hf
          · exact absurd h' (no_live_empty h)
          · exact h'
      obtain ⟨o1, o2, o3⟩ := one
      obtain ⟨r1, r2, r3⟩ := ih _ o1 (fun v hv => hR v (List.mem_cons_of_mem _ hv)) hs
      refine ⟨r1, fun v hv => ?_, fun v hv => r3 v (o3 v hv)⟩
      rcases List.mem_cons.mp hv with h' | h'
      · subst h'; exact r3 _ o2
      · exact r2 v h'
  obtain ⟨r1, r2, _⟩ := loop starts st hI (fun v hv => (hst v).mpr hv) hstop
  exact ⟨r1, fun v hv => r2 v ((hst v).mp hv)⟩

theorem run_succ {g : Gr} {L : Nat → Bool} {k : Nat} (hrun : RunOK g L k) (hsearch : SearchOK g L k) :
    RunOK g L (k + 1) := by
  intro lv st up cs ok hI hstop
  have h1 := hI.stop
  by_cases hb : st.CS.length ≤ lv.lowCS.length
  · rw [run_eq_base h1 hb] at hstop ⊢
    have hcs : cs = [] := by
      have := hI.csq
      rw [this, List.length_append] at hb
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hcs
    have hup : up = [] := hI.upEmpty.mpr (hI.csEmpty.mp rfl)
    subst hup
    exact ⟨hI, mono_refl _ _⟩
  · obtain ⟨f, csr, hcs⟩ : ∃ f csr, cs = f :: csr := by
      cases cs with
      | nil => rw [hI.csq] at hb; exact absurd (Nat.le_refl _) hb
      | cons f csr => exact ⟨f, csr, rfl⟩
    subst hcs
    have hc : st.CS = f :: (csr ++ lv.lowCS) := hI.csq
    obtain ⟨qf, hqf1, hqf⟩ := hI.csLive f (List.mem_cons_self ..)
    obtain ⟨hqf2, hvsf⟩ := hI.liveInv f.v qf hqf1 hqf
    have hRgf : lv.Rg f.v := hvsf ▸ hI.vsRg qf hqf1 hqf2
    cases hl : f.list with
    | cons e rest =>
      obtain ⟨w, b⟩ := e
      have hfs := hI.csSuffix f (List.mem_cons_self ..)
      have hfmem : (w, b) ∈ succL g L f.v := by
        rw [← hfs, hl]; exact List.mem_append_right _ (List.mem_cons_self ..)
      cases hw : isComplete (st.W w) with
      | true =>
        rw [run_eq_skip h1 hb hc hl hw] at hstop ⊢
        exact hrun lv _ _ _ ok (inv_skip hI hl (isComplete_iff.mp hw)) hstop
      | false =>
        by_cases hf : st.W w = lv.fr
        · rw [run_eq_visit h1 hb hc hl hw hf] at hstop ⊢
          obtain ⟨hI', m1⟩ := inv_visit ok hI hl hf
          obtain ⟨r1, r2⟩ := hrun lv _ _ _ ok hI' hstop
          exact ⟨r1, mono_trans m1 r2⟩
        · obtain ⟨pw, hpw⟩ : ∃ pw, st.W w = .live pw := by
            rcases succ_status ok hI hRgf hfmem with ⟨_, h⟩ | ⟨_, q, _, hq⟩ | h
            · exact absurd h hf
            · exact ⟨q, hq⟩
            · rw [isComplete_iff.mpr h] at hw; cases hw
          rw [run_eq_merge h1 hb hc hl hpw (hpw ▸ hf)] at hstop ⊢
          obtain ⟨up', hI'⟩ := inv_merge ok hI hl hpw
          exact hrun lv _ _ _ ok hI' hstop
    | nil =>
      obtain ⟨p, a, upr, hup⟩ : ∃ p a upr, up = (p, a) :: upr := by
        cases up with
        | nil =>
          have := hI.upEmpty.mp rfl
          have := hI.csEmpty.mpr this
          cases this
        | cons e upr => exact ⟨e.1, e.2, upr, rfl⟩
      subst hup
      have hrs : st.RS = (p, a) :: (upr ++ lv.lowRS) := hI.rs
      by_cases hr : st.W f.v = .live p
      · rw [run_eq_root h1 hb hc hl hrs hr] at hstop ⊢
        have RF := root_facts ok hI hl hr
        have hMK : ∀ v, v ∈ members st p ↔ SCC g.E lv.Rg f.v v := RF.mem
        have hscc : ∀ v, v ∈ members st p → SCC g.E lv.Rg v = SCC g.E lv.Rg f.v :=
          fun v hv => scc_same ((hMK v).mp hv)
        have hRgm : ∀ v, v ∈ members st p → lv.Rg v := fun v hv => (RF.live v hv).1
        have hSC : SC g.E (SCC g.E lv.Rg f.v) := scc_sc hRgf
        have hEx : Exact g a (SCC g.E lv.Rg f.v) := by
          have e : (fun v => v ∈ members st p) = SCC g.E lv.Rg f.v :=
            funext (fun v => propext (hMK v))
          rw [← e]; exact RF.exact
        have hm := c3_decide g _ a hSC hEx
        have hMne : members st p ≠ [] := fun h => by have := RF.root; rw [h] at this; cases this
        -- the outcome of a member is that of the turn of the component
        have hT : ∀ v, v ∈ members st p → turn g (SCC g.E lv.Rg v) = turn g (SCC g.E lv.Rg f.v) :=
          fun v hv => by rw [hscc v hv]
        have hstop5 : ∀ (st5 : St), (run g L k lv.fr lv.lowCS.length { st5 with vn := p }).stop = false →
            st5.stop = false := by
          intro st5 h
          cases h5 : st5.stop
          · rfl
          · have := run_stop g L k lv.fr lv.lowCS.length { st5 with vn := p } h5
            rw [this] at h; cases h
        -- the marks of a choice other than a refinement
        have marks : ∀ (d : Dec) (mk : Word), (mk = .dead ∨ mk = .acc) →
            (∀ v, v ∈ members st p → (mk = .acc ↔ Today g lv.Rg v .acc)) →
            (∀ v, v ∈ members st p → (d = .dfr ↔ Today g lv.Rg v .dfr)) →
            (markDec { st with CS := csr ++ lv.lowCS, RS := upr ++ lv.lowRS } (members st p) d).W =
              markM st.W (members st p) mk →
            (markDec { st with CS := csr ++ lv.lowCS, RS := upr ++ lv.lowRS } (members st p) d).DEF =
              (if d = .dfr then [members st p] else []) ++ st.DEF →
            (run g L k lv.fr lv.lowCS.length { markDec { st with CS := csr ++ lv.lowCS, RS := upr ++ lv.lowRS } (members st p) d with vn := p }).stop = false →
            Inv g L lv (run g L k lv.fr lv.lowCS.length { markDec { st with CS := csr ++ lv.lowCS, RS := upr ++ lv.lowRS } (members st p) d with vn := p }) [] [] ∧
            Mono lv st.W (run g L k lv.fr lv.lowCS.length { markDec { st with CS := csr ++ lv.lowCS, RS := upr ++ lv.lowRS } (members st p) d with vn := p }).W := by
          intro d mk hmk hacc hdfr hW hD hs
          have hRS : (markDec { st with CS := csr ++ lv.lowCS, RS := upr ++ lv.lowRS }
              (members st p) d).RS = upr ++ lv.lowRS := by cases d <;> rfl
          have hCS : (markDec { st with CS := csr ++ lv.lowCS, RS := upr ++ lv.lowRS }
              (members st p) d).CS = csr ++ lv.lowCS := by cases d <;> rfl
          have hvs : (markDec { st with CS := csr ++ lv.lowCS, RS := upr ++ lv.lowRS }
              (members st p) d).vs = st.vs := by cases d <;> rfl
          have hst : (markDec { st with CS := csr ++ lv.lowCS, RS := upr ++ lv.lowRS }
              (members st p) d).stop = false := by cases d <;> exact h1
          obtain ⟨hI5, m5⟩ := inv_finish ok hI hl hr hRS hCS hst (fun q _ => by rw [hvs])
            (fun v hv => by
              rw [hW]; show (if v ∈ members st p then mk else st.W v) = st.W v; rw [if_neg hv])
            (fun v hv => by
              have e : markM st.W (members st p) mk v = mk := by
                show (if v ∈ members st p then mk else st.W v) = mk; rw [if_pos hv]
              rw [hW]
              refine ⟨?_, by rw [e]; exact hacc v hv⟩
              unfold Cmp; rw [e]
              rcases hmk with h | h
              · exact Or.inl h
              · exact Or.inr h)
            ⟨if d = .dfr then [members st p] else [], hD, fun C hC => by
              by_cases hd : d = .dfr
              · rw [if_pos hd] at hC
                rcases List.mem_cons.mp hC with h | h
                · rw [h]; exact hMne
                · exact absurd h List.not_mem_nil
              · rw [if_neg hd] at hC; exact absurd hC List.not_mem_nil,
              fun v => by
                by_cases hd : d = .dfr
                · rw [if_pos hd]
                  constructor
                  · intro ⟨C, hC, hv⟩
                    rcases List.mem_cons.mp hC with h | h
                    · rw [h] at hv; exact ⟨hv, (hdfr v hv).mp hd⟩
                    · exact absurd h List.not_mem_nil
                  · intro ⟨hv, _⟩; exact ⟨_, List.mem_cons_self .., hv⟩
                · rw [if_neg hd]
                  constructor
                  · intro ⟨C, hC, _⟩; exact absurd hC List.not_mem_nil
                  · intro ⟨hv, ht⟩; exact absurd ((hdfr v hv).mpr ht) hd⟩
          obtain ⟨r1, r2⟩ := hrun lv _ _ _ ok hI5 hs
          exact ⟨r1, mono_trans m5 r2⟩
        cases hd : dec g a with
        | reject =>
          rw [hd] at hm hstop
          have ht : turn g (SCC g.E lv.Rg f.v) = .reject := by
            cases h : turn g (SCC g.E lv.Rg f.v) <;> rw [h] at hm <;> first | rfl | exact hm.elim
          exact marks .reject .dead (Or.inl rfl)
            (fun v hv => ⟨fun h => (by cases h), fun h => by
              have := today_det h (Today.reject (hRgm v hv) (by rw [hT v hv, ht])); cases this⟩)
            (fun v hv => ⟨fun h => (by cases h), fun h => by
              have := today_det h (Today.reject (hRgm v hv) (by rw [hT v hv, ht])); cases this⟩)
            rfl (by show st.DEF = _; rw [if_neg (by intro h; cases h)]; rfl) hstop
        | acc =>
          rw [hd] at hm hstop
          have ht : turn g (SCC g.E lv.Rg f.v) = .acc := by
            cases h : turn g (SCC g.E lv.Rg f.v) <;> rw [h] at hm <;> first | rfl | exact hm.elim
          exact marks .acc .acc (Or.inr rfl)
            (fun v hv => ⟨fun _ => Today.acc (hRgm v hv) (by rw [hT v hv, ht]), fun _ => rfl⟩)
            (fun v hv => ⟨fun h => (by cases h), fun h => by
              have := today_det h (Today.acc (hRgm v hv) (by rw [hT v hv, ht])); cases this⟩)
            rfl (by show st.DEF = _; rw [if_neg (by intro h; cases h)]; rfl) hstop
        | dfr =>
          rw [hd] at hm hstop
          have ht : turn g (SCC g.E lv.Rg f.v) = .dfr := by
            cases h : turn g (SCC g.E lv.Rg f.v) <;> rw [h] at hm <;> first | rfl | exact hm.elim
          exact marks .dfr .dead (Or.inl rfl)
            (fun v hv => ⟨fun h => (by cases h), fun h => by
              have := today_det h (Today.dfr (hRgm v hv) (by rw [hT v hv, ht])); cases this⟩)
            (fun v hv => ⟨fun _ => Today.dfr (hRgm v hv) (by rw [hT v hv, ht]), fun _ => rfl⟩)
            rfl (by show (members st p) :: st.DEF = _; rw [if_pos rfl]; rfl) hstop
        | refine rm =>
          rw [hd] at hm hstop
          obtain ⟨K', ht, hK'⟩ : ∃ K', turn g (SCC g.E lv.Rg f.v) = .refine K' ∧
              ∀ v, K' v ↔ SCC g.E lv.Rg f.v v ∧ rm v = false := by
            cases h : turn g (SCC g.E lv.Rg f.v) <;> rw [h] at hm <;> first | exact hm.elim | exact ⟨_, rfl, hm⟩
          let M := members st p
          let lv' : Lv := ⟨fun v => v ∈ M.filter (fun v => !rm v), .fresh, st.vn, upr ++ lv.lowRS,
            csr ++ lv.lowCS, refineW st.W M rm, st.vs, st.DEF⟩
          have hRg' : ∀ v, lv'.Rg v ↔ v ∈ M ∧ rm v = false := by
            intro v
            show v ∈ M.filter (fun v => !rm v) ↔ _
            rw [List.mem_filter]
            cases rm v <;> simp
          have hRgK : lv'.Rg = K' := by
            funext v; apply propext
            rw [hRg', hK' v, hMK v]
          have hMnc : ∀ v, v ∈ M → ¬ Cmp st.W v := by
            intro v hv hc
            obtain ⟨_, q, _, _, hq⟩ := RF.live v hv
            exact cmp_not_live hc hq
          have ok' : LvOK g L lv' := by
            refine ⟨Or.inr rfl, fun v hv => ok.rgL v (hRgm v ((hRg' v).mp hv).1), ?_, ?_, ?_⟩
            · intro v hv x hx
              rcases RF.close v ((hRg' v).mp hv).1 x hx with h | h
              · by_cases hrm : rm x.1 = true
                · right; show refineW st.W M rm x.1 = .dead ∨ _
                  unfold refineW; rw [if_pos h, if_pos hrm]; exact Or.inl rfl
                · left; exact (hRg' x.1).mpr ⟨h, by cases h' : rm x.1 <;> simp_all⟩
              · right
                have hxm : x.1 ∉ M := fun hm => hMnc _ hm h
                show Cmp (refineW st.W M rm) x.1
                unfold Cmp refineW; rw [if_neg hxm]; exact h
            · intro v hv
              obtain ⟨hm, hr'⟩ := (hRg' v).mp hv
              show refineW st.W M rm v = .fresh
              unfold refineW; rw [if_pos hm, hr']; rfl
            · intro v q _ h
              show q < st.vn
              have h' : refineW st.W M rm v = .live q := h
              unfold refineW at h'
              by_cases hm : v ∈ M
              · rw [if_pos hm] at h'; split at h' <;> cases h'
              · rw [if_neg hm] at h'
                by_cases hq : lv.vb ≤ q
                · exact (hI.liveInv v q hq h').1
                · have := hI.vnb; omega
          have hvb' : lv'.vb = st.vn := rfl
          have hI2 : Inv g L lv' { st with CS := csr ++ lv.lowCS, RS := upr ++ lv.lowRS, W := refineW st.W M rm } [] [] := by
            refine Inv.mk h1 rfl rfl (Nat.le_refl _) (fun _ _ => rfl) ?_ ?_ ?_ (fun _ _ => rfl) ?_
              ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩ ?_ List.Pairwise.nil ?_ ?_
              List.Pairwise.nil ?_ ?_ trivial ?_ ?_ ?_ ?_ ?_ ?_ ⟨[], rfl, ?_, ?_⟩
            all_goals try dsimp only
            · intro q h1' h2'; exact absurd h2' (by show ¬ q < st.vn; omega)
            · intro v q h1' h
              exfalso
              unfold refineW at h
              by_cases hm : v ∈ M
              · rw [if_pos hm] at h; split at h <;> cases h
              · rw [if_neg hm] at h
                have := (hI.liveInv v q (by have := hI.vnb; show lv.vb ≤ q; omega) h).1
                show False; omega
            · intro q h1' h2'; exact absurd h2' (by show ¬ q < st.vn; omega)
            · intro v hv
              obtain ⟨hm, hr'⟩ := (hRg' v).mp hv
              left; unfold refineW; rw [if_pos hm, hr']; rfl
            · intro e he; exact absurd he List.not_mem_nil
            · intro h; exact absurd rfl h
            · intro f1 h; exact absurd h List.not_mem_nil
            · intro e he; exact absurd he List.not_mem_nil
            · intro f1 h; exact absurd h List.not_mem_nil
            · intro f1 h; exact absurd h List.not_mem_nil
            · intro q h1' h2'; exact absurd h2' (by show ¬ q < st.vn; omega)
            · intro q h1' h2'; exact absurd h2' (by show ¬ q < st.vn; omega)
            · intro e he; exact absurd he List.not_mem_nil
            · intro v hv hc
              obtain ⟨hm, hr'⟩ := (hRg' v).mp hv
              unfold Cmp refineW at hc; rw [if_pos hm, hr'] at hc
              rcases hc with h | h <;> cases h
            · intro v hv hc
              obtain ⟨hm, hr'⟩ := (hRg' v).mp hv
              unfold Cmp refineW at hc; rw [if_pos hm, hr'] at hc
              rcases hc with h | h <;> cases h
            · intro C hC; exact absurd hC List.not_mem_nil
            · intro v
              constructor
              · intro ⟨C, hC, _⟩; exact absurd hC List.not_mem_nil
              · intro ⟨hv, hc, _⟩
                obtain ⟨hm, hr'⟩ := (hRg' v).mp hv
                unfold Cmp refineW at hc; rw [if_pos hm, hr'] at hc
                rcases hc with h | h <;> cases h
          have hs4 := hstop5 _ hstop
          obtain ⟨hI4, hC4⟩ := hsearch lv' _ _ ok' hI2 (fun v => Iff.rfl) hs4
          have hT' : ∀ v, v ∈ M → turn g (SCC g.E lv.Rg v) = .refine K' := fun v hv => by
            rw [hT v hv, ht]
          have hTo : ∀ v, v ∈ M → ∀ o, (Today g lv.Rg v o ↔ Today g lv'.Rg v o) := by
            intro v hv o
            rw [today_refine (hRgm v hv) (hT' v hv) o, hRgK]
          obtain ⟨nd', d1, d2, d3⟩ := hI4.defs
          obtain ⟨hI5, m5⟩ := inv_finish ok hI hl hr hI4.rs hI4.csq hI4.stop
            (fun q hq => hI4.vsLow q hq)
            (fun v hv => by
              have hn : ¬ lv'.Rg v := fun h => hv ((hRg' v).mp h).1
              rw [hI4.outside v hn]
              show refineW st.W M rm v = st.W v
              unfold refineW; rw [if_neg hv])
            (fun v hv => by
              by_cases hrm : rm v = true
              · have hn : ¬ lv'.Rg v := fun h => by rw [((hRg' v).mp h).2] at hrm; cases hrm
                have hW4 : (search g L (run g L k) (M.filter (fun v => !rm v)) .fresh
                    { st with CS := csr ++ lv.lowCS, RS := upr ++ lv.lowRS, W := refineW st.W M rm }).W v = .dead := by
                  rw [hI4.outside v hn]
                  show refineW st.W M rm v = .dead
                  unfold refineW; rw [if_pos hv, if_pos hrm]
                refine ⟨Or.inl hW4, ⟨fun h => ?_, fun h => ?_⟩⟩
                · have := hW4.symm.trans h; cases this
                · exact absurd (today_mem ((hTo v hv .acc).mp h) (by decide)) hn
              · have hR : lv'.Rg v := (hRg' v).mpr ⟨hv, by cases h' : rm v <;> simp_all⟩
                exact ⟨hC4 v hR, (hI4.decided v hR (hC4 v hR)).trans (hTo v hv .acc).symm⟩)
            ⟨nd', d1, d2, fun v => by
              rw [d3 v]
              constructor
              · intro ⟨hR, _, ht'⟩
                have hm := ((hRg' v).mp hR).1
                exact ⟨hm, (hTo v hm .dfr).mpr ht'⟩
              · intro ⟨hm, ht'⟩
                have ht2 := (hTo v hm .dfr).mp ht'
                have hR := today_mem ht2 (by decide)
                exact ⟨hR, hC4 v hR, ht2⟩⟩
          obtain ⟨r1, r2⟩ := hrun lv _ _ _ ok hI5 hstop
          exact ⟨r1, mono_trans m5 r2⟩
      · obtain ⟨f1, csr', hcsr⟩ : ∃ f1 csr', csr = f1 :: csr' := by
          obtain ⟨f2, h2, hw2⟩ := hI.rsFrame (p, a) (List.mem_cons_self ..)
          rcases List.mem_cons.mp h2 with h' | h'
          · subst h'; exact absurd hw2 hr
          · cases csr with
            | nil => exact absurd h' List.not_mem_nil
            | cons f1 csr' => exact ⟨f1, csr', rfl⟩
        subst hcsr
        have hc' : st.CS = f :: f1 :: (csr' ++ lv.lowCS) := hc
        rw [run_eq_nonroot h1 hb hc' hl hrs hr] at hstop ⊢
        exact hrun lv _ _ _ ok (inv_nonroot hI hl hr) hstop

/-- C1. "THE ROOT-STACK INVARIANT. At every step of `run` ..." For every fuel: from a state with
the invariant of its level, `run` keeps the invariant at each turn (`inv_visit`, `inv_skip`,
`inv_merge`, `inv_nonroot`, and `inv_finish` for a root with its marks or its refinement) and
ends with the stacks of the level empty; `search` completes its region with the outcomes of TODAY
on the region. -/
theorem c1_run (g : Gr) (L : Nat → Bool) : ∀ k, RunOK g L k ∧ SearchOK g L k := by
  intro k
  induction k with
  | zero =>
    have h0 : RunOK g L 0 := by
      intro lv st up cs _ _ h
      exact absurd h (by simp [run])
    exact ⟨h0, search_of_run h0⟩
  | succ k ih =>
    have h1 := run_succ ih.1 ih.2
    exact ⟨h1, search_of_run h1⟩

/-! ## 8. TOP and the main statement M -/

/-- The level of TOP: the region `L`, fresh word 0, empty stacks below. -/
def topLv (L : Nat → Bool) : Lv :=
  ⟨fun v => L v = true, .zero, 0, [], [], fun _ => .zero, fun _ => 0, []⟩

theorem top_ok (g : Gr) (L : Nat → Bool) : LvOK g L (topLv L) := by
  refine ⟨Or.inl rfl, fun _ h => h, fun v _ x hx => Or.inl ?_, fun _ _ => rfl, fun _ _ _ h => by cases h⟩
  obtain ⟨y, _, _, hL, hx'⟩ := mem_succL.mp hx
  show L x.1 = true
  rw [hx']; exact hL

theorem top_init (g : Gr) (L : Nat → Bool) : Inv g L (topLv L) St.init [] [] := by
  refine Inv.mk rfl rfl rfl (Nat.le_refl _) (fun q h => absurd h (Nat.not_lt_zero q))
    (fun q _ h => absurd h (Nat.not_lt_zero q)) (fun _ _ _ h => by cases h)
    (fun q _ h => absurd h (Nat.not_lt_zero q)) (fun _ _ => rfl) (fun _ _ => Or.inl rfl)
    ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩ (fun e h => absurd h List.not_mem_nil)
    List.Pairwise.nil (fun h => absurd rfl h) (fun f h => absurd h List.not_mem_nil) List.Pairwise.nil
    (fun e h => absurd h List.not_mem_nil) (fun f h => absurd h List.not_mem_nil) trivial
    (fun f h => absurd h List.not_mem_nil) (fun q _ h => absurd h (Nat.not_lt_zero q))
    (fun q _ h => absurd h (Nat.not_lt_zero q)) (fun e h => absurd h List.not_mem_nil) ?_ ?_ ?_
  · intro v _ h; rcases h with h | h <;> cases h
  · intro v _ h; rcases h with h | h <;> cases h
  · refine ⟨[], rfl, fun C h => absurd h List.not_mem_nil, fun v => ⟨?_, ?_⟩⟩
    · intro ⟨C, h, _⟩; exact absurd h List.not_mem_nil
    · intro ⟨_, h, _⟩; rcases h with h | h <;> cases h

/-- TOP: at its end (within its fuel) every vertex of `L` is complete, ACCEPTED exactly when TODAY
on `L` gives it ACC, and DEF2 holds exactly the vertices to which TODAY on `L` gives DEF. -/
theorem top_spec (g : Gr) (n : Nat) (L : Nat → Bool) (hB : Below n (fun v => L v = true))
    (fuel : Nat) (hs : (top g n L fuel).stop = false) :
    Inv g L (topLv L) (top g n L fuel) [] [] ∧ ∀ v, L v = true → Cmp (top g n L fuel).W v := by
  have hst : ∀ v, (topLv L).Rg v ↔ v ∈ (List.range n).filter L := by
    intro v
    show L v = true ↔ _
    rw [List.mem_filter, List.mem_range]
    exact ⟨fun h => ⟨hB v h, h⟩, fun h => h.2⟩
  exact (c1_run g L fuel).2 (topLv L) St.init _ (top_ok g L) (top_init g L) hst hs

/-- The state of the new method on the reached set `A`: `L := TRIM_BITS(A)`, then TOP on `L`. -/
def methodSt (g : Gr) (n : Nat) (A : Nat → Bool) (fuel : Nat) : St :=
  top g n (trimBits g.E' n A) fuel

/-- `ACC := ACC1 union { v : W(v) = ACCEPTED }`. -/
def accNew (g : Gr) (n : Nat) (A : Nat → Bool) (fuel : Nat) (v : Nat) : Prop :=
  acc1 g A v = true ∨ (methodSt g n A fuel).W v = .acc

/-- `DEF := DEF1 union DEF2`: the singletons of DEF1 (in ascending order) and the components that
`decide` deferred. -/
def defNew (g : Gr) (n : Nat) (A : Nat → Bool) (fuel : Nat) : List (List Nat) :=
  ((List.range n).filter (def1 g A)).map (fun v => [v]) ++ (methodSt g n A fuel).DEF

theorem method_L (g : Gr) (n : Nat) (A : Nat → Bool) (hB : Below n (fun v => A v = true)) :
    (fun v => trimBits g.E' n A v = true) = Lset g A ∧ Below n (fun v => trimBits g.E' n A v = true) := by
  have h := t1_trimBits g n A hB
  refine ⟨funext (fun v => propext (h v)), fun v hv => hB v (core_sub v ((h v).mp hv))⟩

theorem method_acc (g : Gr) (n : Nat) (A : Nat → Bool) (hB : Below n (fun v => A v = true))
    (fuel : Nat) (hs : (methodSt g n A fuel).stop = false) (v : Nat) :
    (methodSt g n A fuel).W v = .acc ↔ Today g (Lset g A) v .acc := by
  obtain ⟨hL, hLB⟩ := method_L g n A hB
  obtain ⟨hI, hC⟩ := top_spec g n _ hLB fuel hs
  rw [← hL]
  by_cases hv : trimBits g.E' n A v = true
  · exact hI.decided v hv (hC v hv)
  · have hw := hI.outside v hv
    constructor
    · intro h
      have : Word.zero = Word.acc := hw.symm.trans h
      cases this
    · intro h; exact absurd (today_mem h (by decide)) hv

/-- M (1). "ACC = the union of the components in ACC_ref", REF = TODAY on the same vertex set `A`
(the vertices reached in the unrestricted product, step 2). For every run that ends within its
fuel. -/
theorem m_acc (g : Gr) (n : Nat) (A : Nat → Bool) (hB : Below n (fun v => A v = true))
    (fuel : Nat) (hs : (methodSt g n A fuel).stop = false) (v : Nat) :
    accNew g n A fuel v ↔ Today g (fun u => A u = true) v .acc := by
  unfold accNew
  rw [method_acc g n A hB fuel hs v]
  exact mset_acc g n A hB v

theorem method_def (g : Gr) (n : Nat) (A : Nat → Bool) (hB : Below n (fun v => A v = true))
    (fuel : Nat) (hs : (methodSt g n A fuel).stop = false) :
    defNew g n A fuel ≠ [] ↔ (∃ v, def1 g A v = true) ∨ ∃ v, Today g (Lset g A) v .dfr := by
  obtain ⟨hL, hLB⟩ := method_L g n A hB
  obtain ⟨hI, hC⟩ := top_spec g n _ hLB fuel hs
  obtain ⟨nd, h1, h2, h3⟩ := hI.defs
  have hD : (methodSt g n A fuel).DEF = nd := by
    have e : (methodSt g n A fuel).DEF = nd ++ [] := h1
    rw [List.append_nil] at e; exact e
  unfold defNew
  rw [hD]
  constructor
  · intro hne
    obtain ⟨C, hC'⟩ := List.exists_mem_of_ne_nil _ hne
    rcases List.mem_append.mp hC' with h | h
    · obtain ⟨v, hv, _⟩ := List.mem_map.mp h
      exact Or.inl ⟨v, (List.mem_filter.mp hv).2⟩
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (h2 C h)
      obtain ⟨_, _, ht⟩ := (h3 v).mp ⟨C, h, hv⟩
      exact Or.inr ⟨v, by rw [← hL]; exact ht⟩
  · intro h
    rcases h with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hA : A v = true := by
        unfold def1 at hv; simp only [Bool.and_eq_true] at hv; exact hv.1.1.1
      apply List.ne_nil_of_mem (a := [v])
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_range.mpr (hB v hA), hv⟩, rfl⟩
    · rw [← hL] at hv
      have hm := today_mem hv (by decide)
      obtain ⟨C, hC', hvC⟩ := (h3 v).mpr ⟨hm, hC v hm, hv⟩
      exact List.ne_nil_of_mem (List.mem_append_right _ hC')

/-- M (2). "ACC is not empty or DEF is not empty, iff ACC_ref is not empty or DEF_ref is not
empty." For every run that ends within its fuel. -/
theorem m_some (g : Gr) (n : Nat) (A : Nat → Bool) (hB : Below n (fun v => A v = true))
    (fuel : Nat) (hs : (methodSt g n A fuel).stop = false) :
    ((∃ v, accNew g n A fuel v) ∨ defNew g n A fuel ≠ []) ↔
      ∃ v, Today g (fun u => A u = true) v .acc ∨ Today g (fun u => A u = true) v .dfr := by
  rw [method_def g n A hB fuel hs, ← mset_some g n A hB]
  constructor
  · intro h
    rcases h with ⟨v, h⟩ | ⟨v, h⟩ | ⟨v, h⟩
    · unfold accNew at h
      rw [method_acc g n A hB fuel hs v] at h
      rcases h with h | h
      · exact ⟨v, Or.inl h⟩
      · exact ⟨v, Or.inr (Or.inl h)⟩
    · exact ⟨v, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨v, Or.inr (Or.inr (Or.inr h))⟩
  · intro ⟨v, h⟩
    rcases h with h | h | h | h
    · exact Or.inl ⟨v, Or.inl h⟩
    · exact Or.inl ⟨v, Or.inr ((method_acc g n A hB fuel hs v).mpr h)⟩
    · exact Or.inr (Or.inl ⟨v, h⟩)
    · exact Or.inr (Or.inr ⟨v, h⟩)

/-- M (3). "In particular, with no leads-to clause (N = 0, so DEF = DEF_ref = {}): the new method
reports an accepting fair cycle iff today's `accepting_component_with_conditions` returns a
component." (With N = 0 that function returns a component exactly when ACC_ref is not empty.) -/
theorem m_noleads (g : Gr) (n : Nat) (A : Nat → Bool) (hB : Below n (fun v => A v = true))
    (fuel : Nat) (hs : (methodSt g n A fuel).stop = false) (hN : g.N = 0) :
    defNew g n A fuel = [] ∧ (∀ v, ¬ Today g (fun u => A u = true) v .dfr) ∧
      ((∃ v, accNew g n A fuel v) ↔ ∃ v, Today g (fun u => A u = true) v .acc) := by
  refine ⟨?_, fun v => today_no_dfr hN, ⟨fun ⟨v, h⟩ => ⟨v, (m_acc g n A hB fuel hs v).mp h⟩,
    fun ⟨v, h⟩ => ⟨v, (m_acc g n A hB fuel hs v).mpr h⟩⟩⟩
  apply Classical.byContradiction
  intro hne
  rcases (method_def g n A hB fuel hs).mp hne with ⟨v, hv⟩ | ⟨v, hv⟩
  · have := ((mset_noleads g n A hB hN).1 v).1
    rw [this] at hv; cases hv
  · exact today_no_dfr hN hv

/-! ## 9. Counterexamples to the original statements (findings 2, 3, 4; finding 1 is
`f1b_original_false` in `LiveSearch.lean`) -/

/-- Edge facts that are all false. -/
def ef0 : EF := ⟨fun _ => false, fun _ => false, fun _ => false⟩

/-- The graph of findings 2 and 3: `u = 0`, `w = 1`, `z = 2`; edges `0 -> 1`, `1 -> 0`, `0 -> 2`; one
leads-to clause, triggered at `1`, answered by no edge. -/
def exG : Gr :=
  ⟨[⟨0, 1, ef0⟩, ⟨1, 0, ef0⟩, ⟨0, 2, ef0⟩], 0, 0, 1, 0, fun _ _ => false, fun _ _ => false,
    fun _ v => v == 1, fun _ => false⟩

/-- `L = {0, 1}`: the vertex 2 has no successor, so trimming removes it. -/
def exL : Nat → Bool := fun v => v == 0 || v == 1

theorem exL_trim : ∀ v, v < 3 → trimBits exG.E' 3 (fun v => decide (v < 3)) v = exL v := by
  decide

/-- Finding 3: the ORIGINAL C2 ("every edge of E' from a vertex of M \ Rm leads to a vertex of M or
to a vertex with W in {DEAD, ACCEPTED}") is false. At EVERY state of the top-level search on
`L = {0, 1}` that holds the invariant, and for every set `M` of vertices of `L` with `0` in it, the
edge `0 -> 2` of `E'` leads out of `M` to a vertex with `W = 0`. (The component `{0, 1}` is refined
with `Rm = {1}`, so `0` is in `M \ Rm` when the refinement starts.) -/
theorem c2_original_false (st : St) (up : List (Nat × Bits)) (cs : List Frame)
    (hI : Inv exG exL (topLv exL) st up cs) (M : List Nat) (hM : ∀ v ∈ M, exL v = true)
    (h0 : 0 ∈ M) : ¬ ∀ x ∈ exG.E', x.src ∈ M → x.dst ∈ M ∨ Cmp st.W x.dst := by
  intro h
  have hx : (⟨0, 2, ef0⟩ : Edge) ∈ exG.E' :=
    mem_E'.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by decide⟩
  rcases h _ hx h0 with h2 | h2
  · have := hM 2 h2
    cases this
  · have hw : st.W 2 = .zero := hI.outside 2 (by show ¬ exL 2 = true; decide)
    rcases h2 with h2 | h2 <;> rw [hw] at h2 <;> cases h2

/-- Finding 2: the ORIGINAL C1 (b), with "counted" over all time, is false in a nested search. In
the outer search the edge `0 -> 1` is internal to the root block `{0, 1}` (its bits are in the
bits of the block by C1 (c)); the refinement removes `1` (its trigger is unanswered) and marks it
DEAD. At EVERY state of the nested search on `{0}` that holds the invariant, `1` is DEAD, so the
old counted edge `0 -> 1` has an end in no block, while `0` is in the region of the search. -/
theorem c1b_original_false (lv : Lv) (hR : lv.Rg = (· = 0)) (h1 : lv.W0 1 = .dead) (st : St)
    (up : List (Nat × Bits)) (cs : List Frame) (hI : Inv exG exL lv st up cs) :
    (1, efacts ⟨0, 1, ef0⟩) ∈ succL exG exL 0 ∧ lv.Rg 0 ∧ st.W 1 = .dead ∧
      ¬ ∃ q, st.W 1 = .live q := by
  have hw : st.W 1 = .dead := by rw [hI.outside 1 (by rw [hR]; decide)]; exact h1
  refine ⟨?_, by rw [hR], hw, fun ⟨q, hq⟩ => by rw [hw] at hq; cases hq⟩
  rw [mem_succL]
  exact ⟨⟨0, 1, ef0⟩, mem_E'.mpr ⟨List.mem_cons_self .., by decide⟩, rfl, rfl, rfl⟩

/-- In the outer search of finding 2, every root block that holds `0` holds `1` too, so the edge
`0 -> 1` is internal to it and counted there (its bits are in the exact bits of C1 (c)). -/
theorem c1b_outer {st : St} {p : Nat} {a : Bits} {upr : List (Nat × Bits)} {f : Frame}
    {csr : List Frame} (hI : Inv exG exL (topLv exL) st ((p, a) :: upr) (f :: csr))
    (hl : f.list = []) (hr : st.W f.v = .live p) (h0 : 0 ∈ members st p) :
    1 ∈ members st p ∧ Exact exG a (fun v => v ∈ members st p) := by
  have RF := root_facts (top_ok exG exL) hI hl hr
  refine ⟨?_, RF.exact⟩
  have hs0 := (RF.mem 0).mp h0
  have hR : ∀ v, (topLv exL).Rg v ↔ exL v = true := fun _ => Iff.rfl
  have s01 : Step exG.E (topLv exL).Rg 0 1 :=
    ⟨(show exL 0 = true from rfl), (show exL 1 = true from rfl), ⟨0, 1, ef0⟩, List.mem_cons_self .., rfl, rfl⟩
  have s10 : Step exG.E (topLv exL).Rg 1 0 :=
    ⟨(show exL 1 = true from rfl), (show exL 0 = true from rfl), ⟨1, 0, ef0⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, rfl⟩
  exact (RF.mem 1).mpr ⟨hs0.1.snoc s01, (Path.single s10).trans hs0.2⟩

/-- Reach from the initial vertices over a list of edges. -/
def ReachE (E : List Edge) (Init : Nat → Prop) (v : Nat) : Prop :=
  ∃ i, Init i ∧ Path E (fun _ => True) i v

/-- Finding 4: M with "REF := TODAY(Reach(G, Init))" read as the reach over G (the restricted
product) is false. `G` has only a self-loop at `1`; the unrestricted product `U` adds `0 -> 1`;
`Init = {0}`. The new method runs on the reach of `U` (`A = {0, 1}`) and accepts `1` (ACC1);
TODAY on the reach of `G` (`{0}`) accepts nothing. Stated for the set-level method, which is the
method of every run that ends within its fuel (`m_acc` with `method_acc`). -/
theorem m_original_false : ¬ ∀ (g : Gr) (U : List Edge) (Init : Nat → Prop) (A : Nat → Bool) (n : Nat),
    Below n (fun v => A v = true) → (∀ v, A v = true ↔ ReachE U Init v) →
    ∀ v, (acc1 g A v = true ∨ Today g (Lset g A) v .acc) ↔ Today g (ReachE g.E Init) v .acc := by
  intro h
  let g : Gr := ⟨[⟨1, 1, ef0⟩], 0, 0, 0, 0, fun _ _ => false, fun _ _ => false, fun _ _ => false,
    fun _ => false⟩
  let U : List Edge := [⟨0, 1, ef0⟩, ⟨1, 1, ef0⟩]
  let A : Nat → Bool := fun v => v == 0 || v == 1
  have hreach : ∀ i v, Path U (fun _ => True) i v → (i = 0 ∨ i = 1) → (v = 0 ∨ v = 1) := by
    intro i v hp
    induction hp with
    | refl _ => exact id
    | @step a b c s _ ih =>
      intro _
      apply ih
      obtain ⟨_, _, x, hx, h1, h2⟩ := s
      rcases List.mem_cons.mp hx with hx | hx
      · subst hx; exact Or.inr h2.symm
      · rcases List.mem_cons.mp hx with hx | hx
        · subst hx; exact Or.inr h2.symm
        · exact absurd hx List.not_mem_nil
  have hA : ∀ v, A v = true ↔ ReachE U (· = 0) v := by
    intro v
    constructor
    · intro hv
      have : v = 0 ∨ v = 1 := by
        simp only [A, Bool.or_eq_true, beq_iff_eq] at hv; exact hv
      rcases this with h0 | h1
      · exact ⟨0, rfl, h0 ▸ Path.refl trivial⟩
      · exact ⟨0, rfl, h1 ▸ Path.single ⟨trivial, trivial, ⟨0, 1, ef0⟩, List.mem_cons_self .., rfl, rfl⟩⟩
    · intro ⟨i, hi, hp⟩
      rcases hreach i v hp (Or.inl hi) with h0 | h1
      · subst h0; rfl
      · subst h1; rfl
  have hB : Below 2 (fun v => A v = true) := by
    intro v hv
    simp only [A, Bool.or_eq_true, beq_iff_eq] at hv
    omega
  have h1 := (h g U (· = 0) A 2 hB hA 1).mp (Or.inl rfl)
  have hm := today_mem h1 (by decide)
  obtain ⟨i, hi, hp⟩ := hm
  subst hi
  rcases hp.first with he | ⟨z, ⟨_, _, x, hx, h1, _⟩, _⟩
  · cases he
  · rcases List.mem_cons.mp hx with hx | hx
    · subst hx; cases h1
    · exact absurd hx List.not_mem_nil

end Talia.LiveSearch
