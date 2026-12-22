/-!
# The slot Bloom filter of the disk tier

The filter core of the model is built: the block
index `hi * blocks / 2^64` and the bit positions taken from `lo` are `slot` and `positions` of
`src/explore/seen_filter.rs` (:42-44, :34-40), with insert and query at :23-31 and :136-143.
Blocks of 512 bits and 6 positions are one case of the parameters of the model (`bits` is any
function). The filter is opt-in. The per-slot run lookup, the offset table and the OR merge of
the algorithm are not built: the Rust code extends one filter in place (`seen_filter.rs`:354-390),
and its confirmation pass searches sorted runs (`src/explore/seen_confirm_decide.rs`). The Rust
check that the filter answers "no" only where a sealed run catalog covers the runs (`seen_filter.rs`:94,
164-167) is not in this model. This file proves the model, not that Rust code.

The model:

- A fingerprint `Fp` is a pair `(hi, lo)` of `Fin W64`, `W64 = 2^64`. `Fin` puts the bound
  below `2^64` into the type, so no theorem needs a bound hypothesis, and `.val` gives the
  natural-number arithmetic of `slot` directly. `BitVec 64` would add a bit-level interface
  that no statement here uses (`bits` is an arbitrary function).
- Fingerprints are compared as the 128-bit number `Fp.toNat = hi * 2^64 + lo`.
- A file is a list of fingerprints; `Sorted` is strictly increasing by `Fp.toNat`.
- `slot S fp = hi * S / 2^64`.
- The offset table `off S F j` is DEFINED from the file: the number of members whose slot is
  below `j`. `run S F i` is the sublist of the file between `off S F i` and `off S F (i+1)`.
- A filter is a function from a block number and a position below `B` to `Bool`
  (`Filter B`). The blocks with a number of `S` or more are never set (`build_block_ge`).
- `bits` is a parameter of each theorem: ANY function from `lo` to a list of positions below
  `B`. The theorems hold for every such function. The list may have any length and may
  repeat a position; the number of positions `k` is its length, and no theorem needs it.
- `insert` sets each position of `bits fp.lo`, one after the other, in block `slot S fp`;
  `query` answers `maybe` when each of these positions is set; `build` inserts a list.
- `lookup` reads the run of `slot S fp` as a sublist of the file and searches it by list
  membership. `bsearch` is a binary search on a list; `bsearch_iff` proves that on a sorted
  list it equals membership, and `lookupBS_eq` that the lookup with it is the same lookup.
- The merge: `orF` is the bitwise OR of two filters, block by block.

The six statements: `no_false_no` (1), `no_is_exact` (2),
`slot_run_complete` (3), `lookup_exact` and `lookup_build_exact` (4), `or_merge` (5),
`insert_order` (6).

NOT PROVED HERE: the rate of a false "maybe". It is a probability over the fingerprints and
the mix of `lo`; the performance job measures it. The proofs here hold for every `bits`
function, a bad one too: a false "maybe" changes the time of a lookup, never its answer.
-/

namespace Talia.SlotBloom

/-! ## Fingerprints and their order -/

/-- `2^64`: the bound of each half of a fingerprint. -/
def W64 : Nat := 2 ^ 64

/-- A fingerprint: a 128-bit number, as its two 64-bit halves `hi` and `lo`. -/
structure Fp where
  hi : Fin W64
  lo : Fin W64
  deriving DecidableEq

/-- The 128-bit number of a fingerprint. Fingerprints are compared by it (hi first). -/
def Fp.toNat (x : Fp) : Nat := x.hi.val * W64 + x.lo.val

/-- Two fingerprints with the same halves are equal. -/
theorem Fp.ext' : ∀ {x y : Fp}, x.hi = y.hi → x.lo = y.lo → x = y
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- An arithmetic fact: with `b2` below `W`, `a1 * W + a2 ≤ b1 * W + b2` gives
`a1 ≤ b1`. -/
theorem hi_le_aux {W a1 a2 b1 b2 : Nat} (hb : b2 < W)
    (h : a1 * W + a2 ≤ b1 * W + b2) : a1 ≤ b1 := by
  apply Nat.le_of_not_lt
  intro hlt
  have h1 : (b1 + 1) * W ≤ a1 * W := Nat.mul_le_mul_right W hlt
  have h2 : (b1 + 1) * W = b1 * W + W := Nat.succ_mul b1 W
  omega

/-- The order of the 128-bit numbers is "hi first": `x ≤ y` gives `x.hi ≤ y.hi`. -/
theorem hi_le_of_toNat_le {x y : Fp} (h : x.toNat ≤ y.toNat) : x.hi.val ≤ y.hi.val := by
  unfold Fp.toNat at h
  exact hi_le_aux y.lo.isLt h

/-- Two fingerprints with the same 128-bit number are equal. -/
theorem Fp.toNat_inj {x y : Fp} (h : x.toNat = y.toNat) : x = y := by
  have h1 := hi_le_of_toNat_le (Nat.le_of_eq h)
  have h2 := hi_le_of_toNat_le (Nat.le_of_eq h.symm)
  have hhi : x.hi = y.hi := Fin.ext (Nat.le_antisymm h1 h2)
  apply Fp.ext' hhi
  apply Fin.ext
  unfold Fp.toNat at h
  rw [hhi] at h
  omega

/-! ## The slot -/

/-- The slot of a fingerprint in a file of `S` slots: `floor(hi * S / 2^64)`. It reads `hi`
only. -/
def slot (S : Nat) (x : Fp) : Nat := x.hi.val * S / W64

/-- The slot is a number in `0 .. S-1` when `S ≥ 1`. -/
theorem slot_lt {S : Nat} (hS : 0 < S) (x : Fp) : slot S x < S := by
  unfold slot
  apply Nat.div_lt_of_lt_mul
  have h1 : (x.hi.val + 1) * S ≤ W64 * S := Nat.mul_le_mul_right S x.hi.isLt
  have h2 : (x.hi.val + 1) * S = x.hi.val * S + S := Nat.succ_mul x.hi.val S
  omega

/-- The slot is monotone: `x ≤ y` as 128-bit numbers gives `slot x ≤ slot y`. -/
theorem slot_mono (S : Nat) {x y : Fp} (h : x.toNat ≤ y.toNat) : slot S x ≤ slot S y := by
  unfold slot
  exact Nat.div_le_div_right (Nat.mul_le_mul_right S (hi_le_of_toNat_le h))

/-! ## Runs of a list ordered by a key (general lemmas) -/

section Runs

variable {α : Type} (k : α → Nat)

/-- A list whose keys never go down. -/
abbrev Mono (l : List α) : Prop := l.Pairwise (fun a b => k a ≤ k b)

theorem filter_lt_pos {j : Nat} {a : α} (l : List α) (h : k a < j) :
    (a :: l).filter (fun x => decide (k x < j)) = a :: l.filter (fun x => decide (k x < j)) :=
  List.filter_cons_of_pos (decide_eq_true h)

theorem filter_lt_neg {j : Nat} {a : α} (l : List α) (h : ¬ k a < j) :
    (a :: l).filter (fun x => decide (k x < j)) = l.filter (fun x => decide (k x < j)) :=
  List.filter_cons_of_neg (fun hh => h (of_decide_eq_true hh))

/-- No member with a key below `j`: the filter is empty. -/
theorem filter_lt_nil {j : Nat} : ∀ (l : List α), (∀ x ∈ l, j ≤ k x) →
    l.filter (fun x => decide (k x < j)) = []
  | [], _ => rfl
  | a :: t, h => by
    rw [filter_lt_neg k t (Nat.not_lt.mpr (h a (List.mem_cons.mpr (Or.inl rfl))))]
    exact filter_lt_nil t (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))

/-- Each member with a key below `j`: the filter keeps each member. -/
theorem filter_lt_all {j : Nat} : ∀ (l : List α), (∀ x ∈ l, k x < j) →
    (l.filter (fun x => decide (k x < j))).length = l.length
  | [], _ => rfl
  | a :: t, h => by
    rw [filter_lt_pos k t (h a (List.mem_cons.mpr (Or.inl rfl))), List.length_cons,
      List.length_cons, filter_lt_all t (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))]

/-- In a list whose keys never go down, the first `count` members (`count` = the number of
members with a key below `j`) are exactly the members with a key below `j`. -/
theorem take_count (j : Nat) : ∀ (l : List α), Mono k l →
    l.take (l.filter (fun x => decide (k x < j))).length =
      l.filter (fun x => decide (k x < j))
  | [], _ => rfl
  | a :: t, h => by
    have h1 := (List.pairwise_cons.mp h).1
    have ht : Mono k t := (List.pairwise_cons.mp h).2
    by_cases ha : k a < j
    · rw [filter_lt_pos k t ha, List.length_cons, List.take_succ_cons, take_count j t ht]
    · have hnil : t.filter (fun x => decide (k x < j)) = [] :=
        filter_lt_nil k t (fun x hx => by have h2 : k a ≤ k x := h1 x hx; omega)
      rw [filter_lt_neg k t ha, hnil]
      rfl

/-- In a list whose keys never go down, the members after the first `count` are exactly the
members with a key of `j` or more. -/
theorem mem_drop_count (j : Nat) (x : α) : ∀ (l : List α), Mono k l →
    (x ∈ l.drop (l.filter (fun y => decide (k y < j))).length ↔ x ∈ l ∧ j ≤ k x)
  | [], _ => by simp
  | a :: t, h => by
    have h1 := (List.pairwise_cons.mp h).1
    have ht : Mono k t := (List.pairwise_cons.mp h).2
    by_cases ha : k a < j
    · rw [filter_lt_pos k t ha, List.length_cons, List.drop_succ_cons, mem_drop_count j x t ht,
        List.mem_cons]
      constructor
      · intro hx
        exact ⟨Or.inr hx.1, hx.2⟩
      · rintro ⟨hx | hx, hj⟩
        · subst hx
          omega
        · exact ⟨hx, hj⟩
    · have hnil : t.filter (fun y => decide (k y < j)) = [] :=
        filter_lt_nil k t (fun y hy => by have h2 : k a ≤ k y := h1 y hy; omega)
      rw [filter_lt_neg k t ha, hnil, List.length_nil, List.drop_zero]
      constructor
      · intro hx
        refine ⟨hx, ?_⟩
        rcases List.mem_cons.mp hx with hx | hx
        · subst hx
          omega
        · have h2 : k a ≤ k x := h1 x hx
          omega
      · exact fun hx => hx.1

/-- Filtering first by "key below `j`" does not change the count of the keys below `i`,
for `i ≤ j`. -/
theorem count_filter_le {i j : Nat} (hij : i ≤ j) : ∀ (l : List α),
    ((l.filter (fun x => decide (k x < j))).filter (fun x => decide (k x < i))).length =
      (l.filter (fun x => decide (k x < i))).length
  | [] => rfl
  | a :: t => by
    by_cases hi : k a < i
    · have hj : k a < j := by omega
      rw [filter_lt_pos k t hj, filter_lt_pos k t hi, filter_lt_pos k _ hi, List.length_cons,
        List.length_cons, count_filter_le hij t]
    · by_cases hj : k a < j
      · rw [filter_lt_pos k t hj, filter_lt_neg k t hi, filter_lt_neg k _ hi,
          count_filter_le hij t]
      · rw [filter_lt_neg k t hj, filter_lt_neg k t hi, count_filter_le hij t]

/-- The run between the count below `i` and the count below `i + 1` holds exactly the
members with the key `i`. -/
theorem mem_run_gen (i : Nat) (x : α) (l : List α) (h : Mono k l) :
    x ∈ (l.take (l.filter (fun y => decide (k y < i + 1))).length).drop
        (l.filter (fun y => decide (k y < i))).length ↔ x ∈ l ∧ k x = i := by
  rw [take_count k (i + 1) l h]
  have hm : Mono k (l.filter (fun y => decide (k y < i + 1))) :=
    List.Pairwise.sublist (List.filter_sublist ..) h
  rw [← count_filter_le k (Nat.le_add_right i 1) l, mem_drop_count k i x _ hm, List.mem_filter]
  constructor
  · rintro ⟨⟨hx, hlt⟩, hge⟩
    have := of_decide_eq_true hlt
    exact ⟨hx, by omega⟩
  · rintro ⟨hx, hi⟩
    exact ⟨⟨hx, decide_eq_true (by omega)⟩, by omega⟩

end Runs

/-! ## The file, the offset table and the run of a slot -/

/-- A file: strictly increasing as 128-bit numbers (sorted, no duplicates). -/
abbrev Sorted (F : List Fp) : Prop := F.Pairwise (fun a b => a.toNat < b.toNat)

/-- The offset table, calculated from the file: `off S F j` is the number of members whose
slot is below `j`. -/
def off (S : Nat) (F : List Fp) (j : Nat) : Nat :=
  (F.filter (fun x => decide (slot S x < j))).length

/-- The run of slot `i`: the members at the positions `off S F i .. off S F (i+1) - 1`. -/
def run (S : Nat) (F : List Fp) (i : Nat) : List Fp :=
  (F.take (off S F (i + 1))).drop (off S F i)

/-- A sorted file has slots that never go down. -/
theorem sorted_mono {S : Nat} {F : List Fp} (hF : Sorted F) : Mono (slot S) F :=
  List.Pairwise.imp (fun h => slot_mono S (Nat.le_of_lt h)) hF

/-- `off[0] = 0`. -/
theorem off_zero (S : Nat) (F : List Fp) : off S F 0 = 0 := by
  unfold off
  rw [filter_lt_nil (slot S) F (fun x _ => Nat.zero_le _)]
  rfl

/-- `off[S] = |F|`, for `S ≥ 1`. -/
theorem off_last {S : Nat} (hS : 0 < S) (F : List Fp) : off S F S = F.length :=
  filter_lt_all (slot S) F (fun x _ => slot_lt hS x)

/-- THE RUN OF A SLOT. In a sorted file, the run of slot `i` holds exactly the members whose
slot is `i`. It does not state anything about a file that is not sorted, or about an offset
table that is stored and not calculated from the file. -/
theorem mem_run {S : Nat} {F : List Fp} (hF : Sorted F) (i : Nat) (x : Fp) :
    x ∈ run S F i ↔ x ∈ F ∧ slot S x = i := by
  unfold run off
  exact mem_run_gen (slot S) i x F (sorted_mono hF)

/-- STATEMENT 3, THE SLOT RUN IS COMPLETE: in a sorted file `F`, a fingerprint is in `F` if
and only if it is in the run of its own slot. It uses the monotone slot and the sorted file
only; the filter plays no part. It does NOT state that the run is found fast, and it says
nothing about a file that is not sorted or an offset table that is not calculated from `F`. -/
theorem slot_run_complete {S : Nat} {F : List Fp} (hF : Sorted F) (fp : Fp) :
    fp ∈ F ↔ fp ∈ run S F (slot S fp) := by
  rw [mem_run hF]
  exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩

/-! ## The filter: INSERT, QUERY and the build -/

/-- A filter of blocks of `B` bits: block number, then position, to the bit. -/
abbrev Filter (B : Nat) := Nat → Fin B → Bool

/-- The filter with each bit 0. -/
def empty {B : Nat} : Filter B := fun _ _ => false

/-- Set the position `p` of block `j`. -/
def setBit {B : Nat} (f : Filter B) (j : Nat) (p : Fin B) : Filter B :=
  fun j' p' => f j' p' || (decide (j' = j) && decide (p' = p))

/-- INSERT: in block `slot S fp`, set each position of `bits fp.lo`, one after the other. -/
def insert {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) (f : Filter B) (fp : Fp) :
    Filter B :=
  (bits fp.lo).foldl (fun g p => setBit g (slot S fp) p) f

/-- The answer of QUERY. -/
inductive Answer
  | maybe
  | no
  deriving DecidableEq

/-- QUERY: `maybe` if each position of `bits fp.lo` is set in block `slot S fp`, else `no`. -/
def query {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) (f : Filter B) (fp : Fp) :
    Answer :=
  if (bits fp.lo).all (f (slot S fp)) then .maybe else .no

/-- The filter built by INSERT of each fingerprint of the list `L`, in the order of `L`. -/
def build {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) (L : List Fp) : Filter B :=
  L.foldl (insert S bits) empty

/-- Setting the positions `ps` one after the other in block `j0`. -/
theorem foldl_setBit_iff {B : Nat} (j0 : Nat) : ∀ (ps : List (Fin B)) (f : Filter B)
    (j : Nat) (p : Fin B),
    ps.foldl (fun g q => setBit g j0 q) f j p = true ↔ (f j p = true ∨ (j = j0 ∧ p ∈ ps))
  | [], f, j, p => by simp
  | q :: qs, f, j, p => by
    rw [List.foldl_cons, foldl_setBit_iff j0 qs]
    simp only [setBit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, Or.inr h2⟩
    · rintro (h | ⟨h1, h2 | h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩

/-- A bit after INSERT: it was set before, or it is in block `slot S fp` at a position of
`bits fp.lo`. -/
theorem insert_iff {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) (f : Filter B)
    (fp : Fp) (j : Nat) (p : Fin B) :
    insert S bits f fp j p = true ↔ (f j p = true ∨ (j = slot S fp ∧ p ∈ bits fp.lo)) :=
  foldl_setBit_iff (slot S fp) (bits fp.lo) f j p

/-- A bit after the inserts of the list `L`, from the filter `f`. -/
theorem foldl_insert_iff {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) :
    ∀ (L : List Fp) (f : Filter B) (j : Nat) (p : Fin B),
    L.foldl (insert S bits) f j p = true ↔
      (f j p = true ∨ ∃ x ∈ L, j = slot S x ∧ p ∈ bits x.lo)
  | [], f, j, p => by simp
  | y :: ys, f, j, p => by
    rw [List.foldl_cons, foldl_insert_iff S bits ys, insert_iff]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨x, hx, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons.mpr (Or.inl rfl), h1, h2⟩
      · exact Or.inr ⟨x, List.mem_cons.mpr (Or.inr hx), h1, h2⟩
    · rintro (h | ⟨x, hx, h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hx with hx | hx
        · subst hx
          exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr ⟨x, hx, h1, h2⟩

/-- THE BITS OF A BUILT FILTER: a bit of the filter built from `L` is set exactly when some
member `x` of `L` has the block `slot S x` and the position in `bits x.lo`. -/
theorem build_iff {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) (L : List Fp)
    (j : Nat) (p : Fin B) :
    build S bits L j p = true ↔ ∃ x ∈ L, j = slot S x ∧ p ∈ bits x.lo := by
  unfold build
  rw [foldl_insert_iff]
  exact ⟨fun h => h.resolve_left (by simp [empty]), Or.inr⟩

/-- The filter has `S` blocks: for `S ≥ 1`, a block with a number of `S` or more is never
set by a build. -/
theorem build_block_ge {B : Nat} {S : Nat} (hS : 0 < S) (bits : Fin W64 → List (Fin B))
    (L : List Fp) {j : Nat} (hj : S ≤ j) (p : Fin B) : build S bits L j p = false := by
  cases h : build S bits L j p
  · rfl
  · obtain ⟨x, _, h1, _⟩ := (build_iff S bits L j p).mp h
    have h2 := slot_lt hS x
    exfalso
    omega

/-- Two filters with the same set bits are equal. -/
theorem filter_ext {B : Nat} {f g : Filter B} (h : ∀ j p, f j p = true ↔ g j p = true) :
    f = g := by
  funext j p
  cases hf : f j p <;> cases hg : g j p
  · rfl
  · have := (h j p).2 hg
    rw [hf] at this
    cases this
  · have := (h j p).1 hf
    rw [hg] at this
    cases this
  · rfl

/-- STATEMENT 1, NO FALSE "NO": the filter is built by INSERT of the list `L`, in any order
and with any repeats, and `L` holds each member of the file `F`. Then QUERY answers `maybe`
for each member of `F`. It holds for every `bits` function. It does NOT state how often
QUERY answers `maybe` for a fingerprint that is not in `F` (that rate is a probability and
is not proved here). -/
theorem no_false_no {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) {F L : List Fp}
    (hL : ∀ x ∈ F, x ∈ L) {fp : Fp} (h : fp ∈ F) :
    query S bits (build S bits L) fp = .maybe := by
  have hc : (bits fp.lo).all (build S bits L (slot S fp)) = true :=
    List.all_eq_true.mpr (fun p hp => (build_iff S bits L (slot S fp) p).mpr
      ⟨fp, hL fp h, rfl, hp⟩)
  unfold query
  rw [if_pos hc]

/-- STATEMENT 2, "NO" IS EXACT: for the filter built from a list `L` that holds each member
of `F`, the answer `no` means that the fingerprint is not in `F`. It is the contrapositive of
statement 1. It does NOT state the converse: `maybe` does not mean that the fingerprint is
in `F`. -/
theorem no_is_exact {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) {F L : List Fp}
    (hL : ∀ x ∈ F, x ∈ L) {fp : Fp} (h : query S bits (build S bits L) fp = .no) :
    fp ∉ F := by
  intro hm
  rw [no_false_no S bits hL hm] at h
  cases h

/-! ## The lookup in one file -/

/-- The answer of a lookup. -/
inductive Found
  | present
  | absent
  deriving DecidableEq

/-- THE LOOKUP: `absent` without a disk read when QUERY answers `no`; else the run of
`slot S fp` is read from the file and searched (here: list membership). -/
def lookup {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) (F : List Fp) (f : Filter B)
    (fp : Fp) : Found :=
  match query S bits f fp with
  | .no => .absent
  | .maybe => if fp ∈ run S F (slot S fp) then .present else .absent

/-- STATEMENT 4, THE LOOKUP IS EXACT (general form): for a sorted file `F` and ANY filter `f`
that answers `maybe` for each member of `F`, `lookup` answers `present` exactly for the
members of `F`. No property of `bits` is needed, and a false `maybe` leads to `absent` after
the read of the run: it changes the time, never the answer. It does NOT state how many
disk reads happen, and it does not cover a stored offset table that differs from the one
calculated from `F`. -/
theorem lookup_exact {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) {F : List Fp}
    (hF : Sorted F) {f : Filter B} (hsound : ∀ x ∈ F, query S bits f x = .maybe) (fp : Fp) :
    lookup S bits F f fp = .present ↔ fp ∈ F := by
  unfold lookup
  split
  · next hq =>
    constructor
    · intro h
      cases h
    · intro hm
      have h2 := hsound fp hm
      rw [hq] at h2
      cases h2
  · next =>
    by_cases hm : fp ∈ run S F (slot S fp)
    · rw [if_pos hm]
      exact ⟨fun _ => (slot_run_complete hF fp).mpr hm, fun _ => rfl⟩
    · rw [if_neg hm]
      exact ⟨fun h => (by cases h), fun h => absurd ((slot_run_complete hF fp).mp h) hm⟩

/-- STATEMENT 4, THE LOOKUP IS EXACT, for the filter built from the file: `F` is sorted and
the filter is built by INSERT of a list `L` that holds each member of `F` (any order). Then
`lookup` answers `present` if and only if the fingerprint is in `F`. It holds for every
`bits` function. It does NOT state the rate of a false `maybe`. -/
theorem lookup_build_exact {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B))
    {F L : List Fp} (hF : Sorted F) (hL : ∀ x ∈ F, x ∈ L) (fp : Fp) :
    lookup S bits F (build S bits L) fp = .present ↔ fp ∈ F :=
  lookup_exact S bits hF (fun _ hx => no_false_no S bits hL hx) fp

/-! ## The binary search on a run -/

/-- A binary search on a list by the 128-bit number: look at the middle member, then search
the half before it or the half after it. `n` is a step bound (fuel); `bsearch` gives it the
length of the list, which is enough: each step removes at least one member. The recursion is
on `n`, so no well-founded recursion is needed. -/
def bsearchN : Nat → Fp → List Fp → Bool
  | 0, _, _ => false
  | n + 1, x, l =>
    match l.drop (l.length / 2) with
    | [] => false
    | mid :: rest =>
      if x.toNat < mid.toNat then bsearchN n x (l.take (l.length / 2))
      else if mid.toNat < x.toNat then bsearchN n x rest
      else true

/-- The binary search on a list, with the step bound of its length. -/
def bsearch (x : Fp) (l : List Fp) : Bool := bsearchN l.length x l

/-- The binary search with a step bound of at least the length of the list is membership, on
a sorted list. -/
theorem bsearchN_iff (x : Fp) : ∀ (n : Nat) (l : List Fp), l.length ≤ n → Sorted l →
    (bsearchN n x l = true ↔ x ∈ l)
  | 0, l, hn, _ => by
    constructor
    · intro hb
      cases hb
    · intro hx
      have := List.length_pos_of_mem hx
      omega
  | n + 1, l, hn, hl => by
    unfold bsearchN
    split
    · rename_i h
      have h1 := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at h1
      constructor
      · intro hb
        cases hb
      · intro hx
        have := List.length_pos_of_mem hx
        omega
    · rename_i mid rest h
      have h1 := congrArg List.length h
      simp only [List.length_drop, List.length_cons] at h1
      have hnA : (l.take (l.length / 2)).length ≤ n := by
        simp only [List.length_take]
        omega
      have hnR : rest.length ≤ n := by omega
      have hl' : l = l.take (l.length / 2) ++ mid :: rest := by
        rw [← h]
        exact (List.take_append_drop ..).symm
      have hs : Sorted (l.take (l.length / 2) ++ mid :: rest) := by
        rw [← hl']
        exact hl
      obtain ⟨hA, hR, hAR⟩ := List.pairwise_append.mp hs
      obtain ⟨hmid, hrest⟩ := List.pairwise_cons.mp hR
      have hmem : x ∈ l ↔ x ∈ l.take (l.length / 2) ∨ x = mid ∨ x ∈ rest := by
        rw [← List.mem_cons, ← List.mem_append, ← hl']
      by_cases hlt : x.toNat < mid.toNat
      · rw [if_pos hlt, bsearchN_iff x n _ hnA hA, hmem]
        constructor
        · exact Or.inl
        · rintro (h1 | h1 | h1)
          · exact h1
          · subst h1
            exact absurd hlt (Nat.lt_irrefl _)
          · have h2 : mid.toNat < x.toNat := hmid x h1
            omega
      · by_cases hgt : mid.toNat < x.toNat
        · rw [if_neg hlt, if_pos hgt, bsearchN_iff x n rest hnR hrest, hmem]
          constructor
          · exact fun h1 => Or.inr (Or.inr h1)
          · rintro (h1 | h1 | h1)
            · have h2 : x.toNat < mid.toNat := hAR x h1 mid (List.mem_cons.mpr (Or.inl rfl))
              omega
            · subst h1
              exact absurd hgt (Nat.lt_irrefl _)
            · exact h1
        · rw [if_neg hlt, if_neg hgt]
          have he : x = mid := Fp.toNat_inj (by omega)
          exact ⟨fun _ => hmem.mpr (Or.inr (Or.inl he)), fun _ => rfl⟩

/-- THE BINARY SEARCH IS MEMBERSHIP: on a sorted list, `bsearch` answers `true` exactly for
the members. It does NOT state the number of comparisons. -/
theorem bsearch_iff (x : Fp) (l : List Fp) (hl : Sorted l) : bsearch x l = true ↔ x ∈ l :=
  bsearchN_iff x l.length l (Nat.le_refl _) hl

/-- The run of a slot of a sorted file is sorted. -/
theorem run_sorted {S : Nat} {F : List Fp} (hF : Sorted F) (i : Nat) : Sorted (run S F i) := by
  unfold run
  exact List.Pairwise.sublist ((List.drop_sublist ..).trans (List.take_sublist ..)) hF

/-- The lookup with the binary search on the run in place of list membership. -/
def lookupBS {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) (F : List Fp) (f : Filter B)
    (fp : Fp) : Found :=
  match query S bits f fp with
  | .no => .absent
  | .maybe => if bsearch fp (run S F (slot S fp)) then .present else .absent

/-- The lookup with the binary search is the lookup with list membership, on a sorted file,
for every filter. So `lookup_exact` holds for it too. -/
theorem lookupBS_eq {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) {F : List Fp}
    (hF : Sorted F) (f : Filter B) (fp : Fp) :
    lookupBS S bits F f fp = lookup S bits F f fp := by
  unfold lookupBS lookup
  cases query S bits f fp
  · show (if bsearch fp (run S F (slot S fp)) = true then Found.present else Found.absent) =
      (if fp ∈ run S F (slot S fp) then Found.present else Found.absent)
    by_cases hm : fp ∈ run S F (slot S fp)
    · rw [if_pos hm, if_pos ((bsearch_iff fp _ (run_sorted hF _)).mpr hm)]
    · have hb : ¬ bsearch fp (run S F (slot S fp)) = true :=
        fun hb => hm ((bsearch_iff fp _ (run_sorted hF _)).mp hb)
      rw [if_neg hm, if_neg hb]
  · rfl

/-! ## The order of the inserts and the OR merge -/

/-- Two lists with the same members build the same filter: the order and the repeats of the
inserts do not matter. -/
theorem build_same_members {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B))
    {L1 L2 : List Fp} (h : ∀ x, x ∈ L1 ↔ x ∈ L2) : build S bits L1 = build S bits L2 :=
  filter_ext (fun j p => by
    rw [build_iff, build_iff]
    exact ⟨fun ⟨x, hx, h1, h2⟩ => ⟨x, (h x).mp hx, h1, h2⟩,
      fun ⟨x, hx, h1, h2⟩ => ⟨x, (h x).mpr hx, h1, h2⟩⟩)

/-- STATEMENT 6, INSERT ORDER: the filter built from a permutation of a list is the filter
built from the list. (`build_same_members` is the stronger form: any two lists with the
same members.) It does NOT state anything about inserts that run at the same time in
several threads. -/
theorem insert_order {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) {L1 L2 : List Fp}
    (h : L1.Perm L2) : build S bits L1 = build S bits L2 :=
  build_same_members S bits (fun _ => h.mem_iff)

/-- The bitwise OR of two filters, block by block. -/
def orF {B : Nat} (f g : Filter B) : Filter B := fun j p => f j p || g j p

/-- STATEMENT 5, THE OR MERGE: two files `F1` and `F2` with the same `S` and the same `bits`
function, and a list `U` whose members are exactly the members of `F1` or `F2` (for
example their sorted union). Then the OR of the two built filters is the filter built from
`U`. It does NOT hold for two filters with a different `bits` function (another mix or
seed) or a different `S`, and it does not state how the sorted union is calculated. -/
theorem or_merge {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B)) {F1 F2 U : List Fp}
    (hU : ∀ x, x ∈ U ↔ x ∈ F1 ∨ x ∈ F2) :
    orF (build S bits F1) (build S bits F2) = build S bits U := by
  apply filter_ext
  intro j p
  simp only [orF, Bool.or_eq_true, build_iff]
  constructor
  · rintro (⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩)
    · exact ⟨x, (hU x).mpr (Or.inl hx), h1, h2⟩
    · exact ⟨x, (hU x).mpr (Or.inr hx), h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    rcases (hU x).mp hx with hx | hx
    · exact Or.inl ⟨x, hx, h1, h2⟩
    · exact Or.inr ⟨x, hx, h1, h2⟩

/-- The lookup in the merged file is exact: `U` is sorted and has exactly the members of
`F1` or `F2`, its offset table is calculated from `U`, and its filter is the OR of the two
built filters. Then `lookup` answers `present` if and only if the fingerprint is in `F1` or
in `F2`. -/
theorem merge_lookup_exact {B : Nat} (S : Nat) (bits : Fin W64 → List (Fin B))
    {F1 F2 U : List Fp} (hU : ∀ x, x ∈ U ↔ x ∈ F1 ∨ x ∈ F2) (hS : Sorted U) (fp : Fp) :
    lookup S bits U (orF (build S bits F1) (build S bits F2)) fp = .present ↔
      fp ∈ F1 ∨ fp ∈ F2 := by
  rw [or_merge S bits hU, lookup_build_exact S bits hS (fun _ hx => hx), hU]

end Talia.SlotBloom
