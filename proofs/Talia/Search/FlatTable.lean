/-!
# The flat seen table of the native search in `--fingerprint` mode

The Rust code is written at the same time as this file: nothing ties these theorems to it.
This file proves the sequential algorithm of the flat seen table (its statements 1 to 7, listed
below), not Rust code.

The model:

- A fingerprint `Fp` is a pair `(hi, lo)` of `Fin W64`, `W64 = 2^64`. `emptyFp` is `(0, 0)`,
  the value EMPTY of a slot. The proofs use only the equality of fingerprints and `emptyFp`.
- A shard (`Shard`) holds a list `slots` of fingerprints, a number `len` and a flag `zero`.
  `cap` is the length of `slots`; no separate field holds it, so the length of the slots and
  `cap` cannot disagree. A list and not `Fin cap → Fp`: `cap` changes at a growth, and a list
  of a new length needs no cast between two `Fin` types. `slotAt` reads a position (EMPTY
  past the end, which no operation reads); `setSlot` writes one.
- `home` is a parameter of each theorem: ANY function from `cap` and a fingerprint to a number.
  The step `i` of the walk of `fp` reads position `(home cap fp + i) % cap`. For the home of the
  algorithm, which is below `cap`, this is the sequence `home, home+1, ..., cap-1, 0, 1, ...`.
  The theorems hold for every home function, a bad one too: a bad home changes the probe
  length, never an answer.
- `probe` is the bounded walk of at most `cap` steps: `found p` at the first slot equal to
  `fp`, `absent p` at the first EMPTY slot, and `full` when `cap` steps meet neither.
  `probe_ends` proves that `full` cannot happen while fewer than `cap` slots are non-empty, and
  `insertS_never_full` that it does not happen in an insert.
- `insertS`, `containsS` and `growS` are the operations of the algorithm on one shard.
  `grow` puts each non-empty old slot, in position order, at the ABSENT position of its probe in
  `next cap` EMPTY slots (`next` is the growth of the layout). `alloc` gives a shard with `cap = 0` its
  `start` EMPTY slots (one bucket), and the shard keeps a seed capacity `first` (the 16 shards of a
  group have different seeds): a growth below the seed goes to `min (4 * cap) first`, above it by
  the dense rule.
- A `Layout` is the capacity rule: which numbers of slots are valid, how many members a table of
  `cap` slots holds (`limit`), and the growth (`next`). Every theorem holds for every layout with the
  five facts of `Layout` (a table has an empty slot; a growth keeps the capacity valid and leaves
  room for one more member). `denseLayout` is the layout of the Rust code (a multiple of four
  slots, `⌊7 cap / 8⌋` members, a growth by one eighth of the buckets, rounded up) and
  `doublingLayout` the old layout, `--disable-opt dense-seen`. `dense_growth_step`,
  `dense_after_growth` and `dense_seeds` state the size of a growth, the 30% bound on the unused slots
  after a growth (for `cap ≥ 512`), and the distinct first capacities of 16 shards. The probe of
  the dense table (a start at the first slot of a bucket, then the next slots, wrapping) is the walk of
  `probe`: `home` is any function, so nothing changes for it.
- `members` of the algorithm is `MemS`: the fingerprints in non-empty slots, and `(0, 0)`
  when `zero` is set. `Inv` is the invariant of a shard: the probe invariant (statement 1), each
  non-empty value in one slot only, `len` = the number of non-empty slots, the load rule
  (statement 6), and `cap` = 0 or a valid capacity of the layout.
- A table of `S` shards is a function `Fin S → Shard`; `shard` is a parameter: ANY function
  `Fp → Fin S`. `insertT`, `containsT` and `growT` act on the shard of the fingerprint.

The statements:

1. Probe invariant: `ProbeInv`; kept by every operation: `inv_init`, `inv_insert`, `inv_grow`
   (the invariant `Inv` holds it); the step of an insert: `probeInv_setSlot`.
2. Termination: `probe_ends` (fewer than `cap` non-empty slots: FOUND or ABSENT within `cap`
   steps), `probe_found` and `probe_absent` (the walk stops at the first slot equal to `fp` or
   EMPTY), `insertS_never_full` (each probe of an insert ends).
3. FOUND is exact: `probe_found_iff`; with the zero flag: `containsS_iff`.
4. Insert: `insert_true_iff`, `insert_members`, `insert_len`.
5. Growth: `grow_members`, `grow_len`, `grow_cap`, `inv_grow`, `grow_load`.
6. Load: `load_rule`, `len_lt_cap`, with `inv_insert` and `inv_grow` after each operation.
7. Shards: `insertT_other`, `insertT_at`, `insertT_reads`, `containsT_reads`, `memT_iff`,
   `memT_disjoint`, `insertT_spec`, `containsT_iff`, `growT_spec`.
Sequences of inserts from the empty table: `run_spec`, `run_from_empty`, `containsT_after_run`.

NOT PROVED HERE: several workers and the shard lock (statements 8 and 9 belong to the self-model);
the bytes in memory and the layout of a slot; the overflow of `cap`, `len` and the positions
(the model uses unbounded natural numbers); the probe length and the speed; the byte counter of
the tables; the Rust code itself.
-/

namespace Talia.FlatTable

/-! ## Fingerprints and slots -/

/-- `2^64`: the bound of each half of a fingerprint. -/
def W64 : Nat := 2 ^ 64

/-- A fingerprint: two 64-bit words `hi` and `lo`. -/
structure Fp where
  hi : Fin W64
  lo : Fin W64
  deriving DecidableEq

/-- EMPTY: the fingerprint `(0, 0)`. A slot that holds it is empty. -/
def emptyFp : Fp := ⟨⟨0, Nat.two_pow_pos 64⟩, ⟨0, Nat.two_pow_pos 64⟩⟩

/-- The value at position `p` of the slots; EMPTY past the end. -/
def slotAt : List Fp → Nat → Fp
  | [], _ => emptyFp
  | a :: _, 0 => a
  | _ :: l, n + 1 => slotAt l n

/-- The slots with position `p` set to `x`; unchanged when `p` is past the end. -/
def setSlot : List Fp → Nat → Fp → List Fp
  | [], _, _ => []
  | _ :: l, 0, x => x :: l
  | a :: l, n + 1, x => a :: setSlot l n x

/-- The number of non-empty slots. -/
def filled : List Fp → Nat
  | [] => 0
  | a :: l => (if a = emptyFp then 0 else 1) + filled l

/-- Each non-empty value is in one slot only. -/
abbrev Once (l : List Fp) : Prop := l.Pairwise (fun a b => a ≠ emptyFp → a ≠ b)

/-- A write keeps the number of slots. -/
theorem length_setSlot : ∀ (l : List Fp) (p : Nat) (x : Fp), (setSlot l p x).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | a :: l, n + 1, x => by
    show (a :: setSlot l n x).length = (a :: l).length
    rw [List.length_cons, List.length_cons, length_setSlot l n x]

/-- A write at a position below `cap` is read back. -/
theorem slotAt_setSlot_same : ∀ (l : List Fp) (p : Nat) (x : Fp), p < l.length →
    slotAt (setSlot l p x) p = x
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: l, n + 1, x, h => slotAt_setSlot_same l n x (by rw [List.length_cons] at h; omega)

/-- A write does not change another position. -/
theorem slotAt_setSlot_ne : ∀ (l : List Fp) (p q : Nat) (x : Fp), q ≠ p →
    slotAt (setSlot l p x) q = slotAt l q
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: l, n + 1, m + 1, x, h => slotAt_setSlot_ne l n m x (fun e => h (by rw [e]))

/-- Past the end, the read gives EMPTY. -/
theorem slotAt_out : ∀ (l : List Fp) (p : Nat), l.length ≤ p → slotAt l p = emptyFp
  | [], _, _ => rfl
  | _ :: _, 0, h => by rw [List.length_cons] at h; omega
  | _ :: l, n + 1, h => slotAt_out l n (by rw [List.length_cons] at h; omega)

/-- A write of a non-empty value leaves each non-empty slot non-empty. -/
theorem slotAt_ne_setSlot {l : List Fp} {p q : Nat} {x : Fp} (hq : slotAt l q ≠ emptyFp)
    (hx : x ≠ emptyFp) : slotAt (setSlot l p x) q ≠ emptyFp := by
  by_cases hqp : q = p
  · rw [hqp] at hq ⊢
    by_cases hp : p < l.length
    · rw [slotAt_setSlot_same l p x hp]
      exact hx
    · exact absurd (slotAt_out l p (Nat.le_of_not_lt hp)) hq
  · rw [slotAt_setSlot_ne l p q x hqp]
    exact hq

/-- A value is in the slots exactly when it is at a position below `cap`. -/
theorem mem_iff_slotAt : ∀ (l : List Fp) (x : Fp), x ∈ l ↔ ∃ p, p < l.length ∧ slotAt l p = x
  | [], x => by simp
  | a :: l, x => by
    rw [List.mem_cons, mem_iff_slotAt l x]
    constructor
    · rintro (h | ⟨p, hp, hg⟩)
      · exact ⟨0, by rw [List.length_cons]; omega, h.symm⟩
      · exact ⟨p + 1, by rw [List.length_cons]; omega, hg⟩
    · rintro ⟨p, hp, hg⟩
      cases p with
      | zero => exact Or.inl hg.symm
      | succ n => exact Or.inr ⟨n, by rw [List.length_cons] at hp; omega, hg⟩

/-- At most `cap` slots are non-empty. -/
theorem filled_le : ∀ l : List Fp, filled l ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
    have ih := filled_le l
    show (if a = emptyFp then 0 else 1) + filled l ≤ (a :: l).length
    rw [List.length_cons]
    split <;> omega

/-- A write of a non-empty value into an EMPTY slot adds one non-empty slot. -/
theorem filled_setSlot : ∀ (l : List Fp) (p : Nat) (x : Fp), p < l.length →
    slotAt l p = emptyFp → x ≠ emptyFp → filled (setSlot l p x) = filled l + 1
  | [], _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, x, _, ha, hx => by
    have ha' : a = emptyFp := ha
    show (if x = emptyFp then 0 else 1) + filled l = (if a = emptyFp then 0 else 1) + filled l + 1
    rw [if_neg hx, if_pos ha']
    omega
  | a :: l, n + 1, x, h, ha, hx => by
    have ih := filled_setSlot l n x (by rw [List.length_cons] at h; omega) ha hx
    show (if a = emptyFp then 0 else 1) + filled (setSlot l n x) =
      (if a = emptyFp then 0 else 1) + filled l + 1
    rw [ih]
    omega

/-- When no slot is EMPTY, all `cap` slots are non-empty. -/
theorem filled_all : ∀ l : List Fp, (∀ p, p < l.length → slotAt l p ≠ emptyFp) →
    filled l = l.length
  | [], _ => rfl
  | a :: l, h => by
    have h0 : a ≠ emptyFp := h 0 (by rw [List.length_cons]; omega)
    have ih := filled_all l (fun p hp => h (p + 1) (by rw [List.length_cons]; omega))
    show (if a = emptyFp then 0 else 1) + filled l = (a :: l).length
    rw [if_neg h0, ih, List.length_cons]
    omega

/-- Each slot of `n` new slots is EMPTY. -/
theorem slotAt_replicate : ∀ (n p : Nat), slotAt (List.replicate n emptyFp) p = emptyFp
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, p + 1 => slotAt_replicate n p

/-- New slots: none is non-empty. -/
theorem filled_replicate : ∀ n : Nat, filled (List.replicate n emptyFp) = 0
  | 0 => rfl
  | n + 1 => by
    show (if emptyFp = emptyFp then 0 else 1) + filled (List.replicate n emptyFp) = 0
    rw [if_pos rfl, filled_replicate n]

/-- New slots hold no value twice. -/
theorem once_replicate : ∀ n : Nat, Once (List.replicate n emptyFp)
  | 0 => List.Pairwise.nil
  | n + 1 => List.Pairwise.cons (fun _ _ h => absurd rfl h) (once_replicate n)

/-- A value in new slots is EMPTY. -/
theorem eq_of_mem_replicate' {n : Nat} {x : Fp} (h : x ∈ List.replicate n emptyFp) :
    x = emptyFp := by
  obtain ⟨p, _, hp⟩ := (mem_iff_slotAt _ x).mp h
  rw [← hp, slotAt_replicate]

/-- After a write of `x`, a value in the slots was there before or is `x`. -/
theorem mem_setSlot {l : List Fp} {p : Nat} {x y : Fp} (h : y ∈ setSlot l p x) :
    y ∈ l ∨ y = x := by
  obtain ⟨q, hq, hg⟩ := (mem_iff_slotAt _ y).mp h
  rw [length_setSlot] at hq
  by_cases hqp : q = p
  · rw [hqp] at hg hq
    rw [slotAt_setSlot_same l p x hq] at hg
    exact Or.inr hg.symm
  · rw [slotAt_setSlot_ne l p q x hqp] at hg
    exact Or.inl ((mem_iff_slotAt l y).mpr ⟨q, hq, hg⟩)

/-- A write of `x` into an EMPTY slot below `cap`: the non-empty values afterwards are the old
ones and `x`. -/
theorem mem_setSlot_iff {l : List Fp} {p : Nat} {x y : Fp} (hp : p < l.length)
    (he : slotAt l p = emptyFp) (hy : y ≠ emptyFp) : y ∈ setSlot l p x ↔ y ∈ l ∨ y = x := by
  constructor
  · exact mem_setSlot
  · rintro (hm | hm)
    · obtain ⟨q, hq, hg⟩ := (mem_iff_slotAt l y).mp hm
      have hqp : q ≠ p := fun e => hy (by rw [← hg, e, he])
      exact (mem_iff_slotAt _ y).mpr ⟨q, by rw [length_setSlot]; exact hq,
        by rw [slotAt_setSlot_ne l p q x hqp]; exact hg⟩
    · rw [hm]
      exact (mem_iff_slotAt _ x).mpr ⟨p, by rw [length_setSlot]; exact hp,
        slotAt_setSlot_same l p x hp⟩

/-- A write of a value that is not in the slots keeps each non-empty value in one slot. -/
theorem once_setSlot : ∀ (l : List Fp) (p : Nat) (x : Fp), Once l → x ∉ l →
    Once (setSlot l p x)
  | [], _, _, h, _ => h
  | _ :: l, 0, x, h, hx => by
    show (x :: l).Pairwise _
    refine List.Pairwise.cons (fun b hb _ hxb =>
      hx (List.mem_cons.mpr (Or.inr (by rw [hxb]; exact hb)))) ?_
    exact (List.pairwise_cons.mp h).2
  | a :: l, n + 1, x, h, hx => by
    show (a :: setSlot l n x).Pairwise _
    have h1 := (List.pairwise_cons.mp h).1
    have h2 := (List.pairwise_cons.mp h).2
    refine List.Pairwise.cons (fun b hb ha hab => ?_)
      (once_setSlot l n x h2 (fun hm => hx (List.mem_cons.mpr (Or.inr hm))))
    rcases mem_setSlot hb with hb | hb
    · exact h1 b hb ha hab
    · exact hx (List.mem_cons.mpr (Or.inl (hab.trans hb).symm))

/-! ## The probe -/

/-- The result of PROBE: FOUND at a position, ABSENT at a position, or `full`: `cap` steps met
neither (`probe_ends` shows that this does not happen while a slot is EMPTY). -/
inductive Probe
  | found (p : Nat)
  | absent (p : Nat)
  | full

/-- The walk from the start `h`: `n` steps are left, `i` steps are done. Step `i` reads position
`(h + i) % cap`. -/
def walk (sl : List Fp) (fp : Fp) (h : Nat) : Nat → Nat → Probe
  | 0, _ => .full
  | n + 1, i =>
    if slotAt sl ((h + i) % sl.length) = fp then .found ((h + i) % sl.length)
    else if slotAt sl ((h + i) % sl.length) = emptyFp then .absent ((h + i) % sl.length)
    else walk sl fp h n (i + 1)

/-- PROBE(fp): the walk from `home cap fp`, at most `cap` steps. -/
def probe (home : Nat → Fp → Nat) (sl : List Fp) (fp : Fp) : Probe :=
  walk sl fp (home sl.length fp) sl.length 0

/-- One step of the walk. -/
theorem walk_succ (sl : List Fp) (fp : Fp) (h n i : Nat) : walk sl fp h (n + 1) i =
    if slotAt sl ((h + i) % sl.length) = fp then .found ((h + i) % sl.length)
    else if slotAt sl ((h + i) % sl.length) = emptyFp then .absent ((h + i) % sl.length)
    else walk sl fp h n (i + 1) := rfl

/-- The walk passes step `k`: the slot there is neither `fp` nor EMPTY. -/
abbrev Pass (sl : List Fp) (fp : Fp) (h k : Nat) : Prop :=
  slotAt sl ((h + k) % sl.length) ≠ fp ∧ slotAt sl ((h + k) % sl.length) ≠ emptyFp

/-- A FOUND of the walk is at its first step `j` whose slot is `fp` or EMPTY, and that slot is
`fp`. -/
theorem walk_found (sl : List Fp) (fp : Fp) (h : Nat) : ∀ (n i p : Nat),
    walk sl fp h n i = .found p →
    ∃ j, i ≤ j ∧ j < i + n ∧ p = (h + j) % sl.length ∧ slotAt sl p = fp ∧
      ∀ k, i ≤ k → k < j → Pass sl fp h k
  | 0, _, _, hw => by cases hw
  | n + 1, i, p, hw => by
    rw [walk_succ] at hw
    by_cases h1 : slotAt sl ((h + i) % sl.length) = fp
    · rw [if_pos h1] at hw
      cases hw
      exact ⟨i, Nat.le_refl i, by omega, rfl, h1, fun k hk1 hk2 => absurd hk2 (by omega)⟩
    · rw [if_neg h1] at hw
      by_cases h2 : slotAt sl ((h + i) % sl.length) = emptyFp
      · rw [if_pos h2] at hw
        cases hw
      · rw [if_neg h2] at hw
        obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := walk_found sl fp h n (i + 1) p hw
        refine ⟨j, by omega, by omega, hj3, hj4, fun k hk1 hk2 => ?_⟩
        by_cases hki : k = i
        · rw [hki]
          exact ⟨h1, h2⟩
        · exact hj5 k (by omega) hk2

/-- An ABSENT of the walk is at its first step `j` whose slot is `fp` or EMPTY, and that slot is
EMPTY. -/
theorem walk_absent (sl : List Fp) (fp : Fp) (h : Nat) : ∀ (n i p : Nat),
    walk sl fp h n i = .absent p →
    ∃ j, i ≤ j ∧ j < i + n ∧ p = (h + j) % sl.length ∧ slotAt sl p = emptyFp ∧
      slotAt sl p ≠ fp ∧ ∀ k, i ≤ k → k < j → Pass sl fp h k
  | 0, _, _, hw => by cases hw
  | n + 1, i, p, hw => by
    rw [walk_succ] at hw
    by_cases h1 : slotAt sl ((h + i) % sl.length) = fp
    · rw [if_pos h1] at hw
      cases hw
    · rw [if_neg h1] at hw
      by_cases h2 : slotAt sl ((h + i) % sl.length) = emptyFp
      · rw [if_pos h2] at hw
        cases hw
        exact ⟨i, Nat.le_refl i, by omega, rfl, h2, h1, fun k hk1 hk2 => absurd hk2 (by omega)⟩
      · rw [if_neg h2] at hw
        obtain ⟨j, hj1, hj2, hj3, hj4, hj5, hj6⟩ := walk_absent sl fp h n (i + 1) p hw
        refine ⟨j, by omega, by omega, hj3, hj4, hj5, fun k hk1 hk2 => ?_⟩
        by_cases hki : k = i
        · rw [hki]
          exact ⟨h1, h2⟩
        · exact hj6 k (by omega) hk2

/-- A `full` of the walk: each of its steps passed. -/
theorem walk_full (sl : List Fp) (fp : Fp) (h : Nat) : ∀ (n i : Nat),
    walk sl fp h n i = .full → ∀ k, i ≤ k → k < i + n → Pass sl fp h k
  | 0, _, _, _, hk1, hk2 => absurd hk2 (by omega)
  | n + 1, i, hw, k, hk1, hk2 => by
    rw [walk_succ] at hw
    by_cases h1 : slotAt sl ((h + i) % sl.length) = fp
    · rw [if_pos h1] at hw
      cases hw
    · rw [if_neg h1] at hw
      by_cases h2 : slotAt sl ((h + i) % sl.length) = emptyFp
      · rw [if_pos h2] at hw
        cases hw
      · rw [if_neg h2] at hw
        by_cases hki : k = i
        · rw [hki]
          exact ⟨h1, h2⟩
        · exact walk_full sl fp h n (i + 1) hw k (by omega) (by omega)

/-- The walk of `cap` steps from any start reads every position below `cap`. -/
theorem cover (c h q : Nat) (hq : q < c) : ∃ k, k < c ∧ (h + k) % c = q := by
  have hr : h % c < c := Nat.mod_lt h (by omega)
  have hd := Nat.div_add_mod h c
  by_cases hqr : h % c ≤ q
  · refine ⟨q - h % c, by omega, ?_⟩
    have e : h + (q - h % c) = q + c * (h / c) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  · refine ⟨q + c - h % c, by omega, ?_⟩
    have e : h + (q + c - h % c) = q + c * (h / c + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-- STATEMENT 2, the FOUND of PROBE: at step `j` below `cap`, the slot is `fp`, and each earlier
step passed a slot that is neither `fp` nor EMPTY. -/
theorem probe_found {home : Nat → Fp → Nat} {sl : List Fp} {fp : Fp} {p : Nat}
    (hw : probe home sl fp = .found p) :
    ∃ j, j < sl.length ∧ p = (home sl.length fp + j) % sl.length ∧ slotAt sl p = fp ∧
      ∀ k, k < j → Pass sl fp (home sl.length fp) k := by
  unfold probe at hw
  obtain ⟨j, _, hj2, hj3, hj4, hj5⟩ := walk_found sl fp _ _ 0 p hw
  exact ⟨j, by omega, hj3, hj4, fun k hk => hj5 k (Nat.zero_le k) hk⟩

/-- STATEMENT 2, the ABSENT of PROBE: at step `j` below `cap`, the slot is EMPTY, and each
earlier step passed a slot that is neither `fp` nor EMPTY. -/
theorem probe_absent {home : Nat → Fp → Nat} {sl : List Fp} {fp : Fp} {p : Nat}
    (hw : probe home sl fp = .absent p) :
    ∃ j, j < sl.length ∧ p = (home sl.length fp + j) % sl.length ∧ slotAt sl p = emptyFp ∧
      slotAt sl p ≠ fp ∧ ∀ k, k < j → Pass sl fp (home sl.length fp) k := by
  unfold probe at hw
  obtain ⟨j, _, hj2, hj3, hj4, hj5, hj6⟩ := walk_absent sl fp _ _ 0 p hw
  exact ⟨j, by omega, hj3, hj4, hj5, fun k hk => hj6 k (Nat.zero_le k) hk⟩

/-- A `full` of PROBE: each of the `cap` steps passed. -/
theorem probe_full {home : Nat → Fp → Nat} {sl : List Fp} {fp : Fp}
    (hw : probe home sl fp = .full) : ∀ k, k < sl.length → Pass sl fp (home sl.length fp) k := by
  unfold probe at hw
  intro k hk
  exact walk_full sl fp _ _ 0 hw k (Nat.zero_le k) (by omega)

/-- PROBE does not end in `full` while fewer than `cap` slots are non-empty. -/
theorem probe_not_full {home : Nat → Fp → Nat} {sl : List Fp} (hlt : filled sl < sl.length)
    (fp : Fp) : probe home sl fp ≠ .full := by
  intro hf
  have hall : ∀ q, q < sl.length → slotAt sl q ≠ emptyFp := by
    intro q hq
    obtain ⟨k, hk, hkq⟩ := cover sl.length (home sl.length fp) q hq
    have h2 := (probe_full hf k hk).2
    rw [hkq] at h2
    exact h2
  have := filled_all sl hall
  omega

/-- STATEMENT 2, TERMINATION: when fewer than `cap` slots are non-empty (`len < cap` under the
invariant), PROBE ends with FOUND or ABSENT at a step `j` below `cap`. It holds for every home
function and every content of the slots. -/
theorem probe_ends {home : Nat → Fp → Nat} {sl : List Fp} (hlt : filled sl < sl.length)
    (fp : Fp) : ∃ j, j < sl.length ∧
      (probe home sl fp = .found ((home sl.length fp + j) % sl.length) ∨
        probe home sl fp = .absent ((home sl.length fp + j) % sl.length)) := by
  cases hpr : probe home sl fp with
  | found p =>
    obtain ⟨j, hj, hpj, _, _⟩ := probe_found hpr
    exact ⟨j, hj, Or.inl (by rw [hpj])⟩
  | absent p =>
    obtain ⟨j, hj, hpj, _, _, _⟩ := probe_absent hpr
    exact ⟨j, hj, Or.inr (by rw [hpj])⟩
  | full => exact absurd hpr (probe_not_full hlt fp)

/-! ## The probe invariant (statement 1) and FOUND is exact (statement 3) -/

/-- STATEMENT 1, THE PROBE INVARIANT: for each non-empty slot at position `q` below `cap`, the
walk of its value reaches `q` at a step `d` below `cap`, and each slot before that step is
non-empty. -/
def ProbeInv (home : Nat → Fp → Nat) (sl : List Fp) : Prop :=
  ∀ q, q < sl.length → slotAt sl q ≠ emptyFp →
    ∃ d, d < sl.length ∧ (home sl.length (slotAt sl q) + d) % sl.length = q ∧
      ∀ j, j < d → slotAt sl ((home sl.length (slotAt sl q) + j) % sl.length) ≠ emptyFp

/-- STATEMENT 3, FOUND IS EXACT: under the probe invariant, for a fingerprint other than
`(0, 0)`, PROBE gives FOUND if and only if the fingerprint is in a slot. It needs no load
rule: a full table gives the same answer. -/
theorem probe_found_iff {home : Nat → Fp → Nat} {sl : List Fp} (hinv : ProbeInv home sl)
    {fp : Fp} (hfp : fp ≠ emptyFp) : (∃ p, probe home sl fp = .found p) ↔ fp ∈ sl := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨j, hj, hpj, hget, _⟩ := probe_found hp
    have hc : 0 < sl.length := by omega
    exact (mem_iff_slotAt sl fp).mpr ⟨p, by rw [hpj]; exact Nat.mod_lt _ hc, hget⟩
  · intro hm
    obtain ⟨q, hq, hget⟩ := (mem_iff_slotAt sl fp).mp hm
    obtain ⟨d, hd, hdq, hpath⟩ := hinv q hq (by rw [hget]; exact hfp)
    rw [hget] at hdq hpath
    cases hpr : probe home sl fp with
    | found p => exact ⟨p, rfl⟩
    | absent p =>
      exfalso
      obtain ⟨j, _, hpj, hemp, _, hpass⟩ := probe_absent hpr
      by_cases hjd : j < d
      · exact hpath j hjd (by rw [← hpj]; exact hemp)
      · by_cases hjd' : j = d
        · rw [hjd', hdq] at hpj
          rw [hpj, hget] at hemp
          exact hfp hemp
        · exact (hpass d (by omega)).1 (by rw [hdq]; exact hget)
    | full =>
      exfalso
      exact (probe_full hpr d hd).1 (by rw [hdq]; exact hget)

/-- Under the probe invariant, an ABSENT of PROBE means that the fingerprint is in no slot. -/
theorem not_mem_of_absent {home : Nat → Fp → Nat} {sl : List Fp} (hinv : ProbeInv home sl)
    {fp : Fp} (hfp : fp ≠ emptyFp) {p : Nat} (hpr : probe home sl fp = .absent p) :
    fp ∉ sl := by
  intro hm
  obtain ⟨p', hp'⟩ := (probe_found_iff hinv hfp).mpr hm
  rw [hpr] at hp'
  cases hp'

/-- STATEMENT 1, THE STEP OF AN INSERT: writing a non-empty `fp` at the ABSENT position of its
probe keeps the probe invariant. -/
theorem probeInv_setSlot {home : Nat → Fp → Nat} {sl : List Fp} (hinv : ProbeInv home sl)
    {fp : Fp} (hfp : fp ≠ emptyFp) {p : Nat} (hpr : probe home sl fp = .absent p) :
    ProbeInv home (setSlot sl p fp) := by
  obtain ⟨j, hj, hpj, _, _, hpass⟩ := probe_absent hpr
  have hp : p < sl.length := by rw [hpj]; exact Nat.mod_lt _ (by omega)
  intro q hq hne
  rw [length_setSlot] at hq ⊢
  by_cases hqp : q = p
  · rw [hqp, slotAt_setSlot_same sl p fp hp]
    exact ⟨j, hj, hpj.symm, fun k hk => slotAt_ne_setSlot (hpass k hk).2 hfp⟩
  · rw [slotAt_setSlot_ne sl p q fp hqp] at hne ⊢
    obtain ⟨d, hd, hdq, hpath⟩ := hinv q hq hne
    exact ⟨d, hd, hdq, fun k hk => slotAt_ne_setSlot (hpath k hk) hfp⟩

/-- When a non-empty `fp` is in no slot and fewer than `cap` slots are non-empty, PROBE gives
ABSENT at an EMPTY position below `cap`. -/
theorem exists_absent {home : Nat → Fp → Nat} {sl : List Fp} (hinv : ProbeInv home sl)
    {fp : Fp} (hfp : fp ≠ emptyFp) (hnm : fp ∉ sl) (hlt : filled sl < sl.length) :
    ∃ p, probe home sl fp = .absent p ∧ p < sl.length ∧ slotAt sl p = emptyFp := by
  cases hpr : probe home sl fp with
  | found p => exact absurd ((probe_found_iff hinv hfp).mp ⟨p, hpr⟩) hnm
  | absent p =>
    obtain ⟨j, hj, hpj, hemp, _, _⟩ := probe_absent hpr
    exact ⟨p, rfl, by rw [hpj]; exact Nat.mod_lt _ (by omega), hemp⟩
  | full => exact absurd hpr (probe_not_full hlt fp)

/-! ## The capacity rule -/

/-- The capacities of a table. `Valid` says which numbers of slots a table may have, `limit c` how
many members a table of `c` slots holds before it must grow, and `next c` the number of slots after
a growth. The theorems below hold for every layout with these facts: a table has an empty slot
(`limit c < c`), a growth does not shrink it, keeps the capacity valid, and leaves room for one
more member (`limit c + 1 ≤ limit (next c)`). `denseLayout` is the layout of the Rust code (buckets
of four slots, 7/8 full, a growth of one eighth), `doublingLayout` the old one
(`--disable-opt dense-seen`). The probe order is not part of the layout: `home` is a parameter,
and the dense probe (the first slot of the bucket of the home, then the next slots, wrapping) is
the walk of `probe` from a start position that is a multiple of four. -/
structure Layout where
  Valid : Nat → Prop
  limit : Nat → Nat
  start : Nat
  next : Nat → Nat → Nat
  start_valid : Valid start
  limit_lt : ∀ c, Valid c → limit c < c
  next_ge : ∀ f c, Valid f → Valid c → c ≤ next f c
  next_valid : ∀ f c, Valid f → Valid c → Valid (next f c)
  limit_step : ∀ f c, Valid f → Valid c → limit c + 1 ≤ limit (next f c)

/-- The dense layout: a positive multiple of four slots; `⌊7 c / 8⌋` members; a growth by
`4 * ⌈(c / 4) / 8⌉` slots (one eighth of the buckets, rounded up, at least one bucket). -/
def denseLayout : Layout where
  Valid c := 0 < c ∧ c % 4 = 0
  limit c := 7 * c / 8
  start := 4
  next f c := if c < f then min (4 * c) f else c + 4 * ((c / 4 + 7) / 8)
  start_valid := by
    constructor <;> omega
  limit_lt := by
    intro c ⟨h1, _⟩
    omega
  next_ge := by
    intro f c ⟨hf1, hf2⟩ ⟨h1, h2⟩
    split <;> omega
  next_valid := by
    intro f c ⟨hf1, hf2⟩ ⟨h1, h2⟩
    split <;> constructor <;> omega
  limit_step := by
    intro f c ⟨hf1, hf2⟩ ⟨h1, h2⟩
    split <;> omega

/-- The old layout: `4 * 2^j` slots, `⌊3 c / 4⌋` members, twice the slots at a growth. -/
def doublingLayout : Layout where
  Valid c := ∃ j, c = 4 * 2 ^ j
  limit c := 3 * c / 4
  start := 4
  next _ c := 2 * c
  start_valid := ⟨0, rfl⟩
  limit_lt := by
    rintro c ⟨j, rfl⟩
    have := Nat.two_pow_pos j
    omega
  next_ge := by
    rintro f c _ ⟨j, rfl⟩
    omega
  next_valid := by
    rintro f c _ ⟨j, rfl⟩
    exact ⟨j + 1, by rw [Nat.pow_succ]; omega⟩
  limit_step := by
    rintro f c _ ⟨j, rfl⟩
    have := Nat.two_pow_pos j
    omega

/-- A growth of a dense table from its seed capacity or above adds at most one eighth of its
slots and four more. -/
theorem dense_growth_step (f c : Nat) (_hf : denseLayout.Valid f) (hv : denseLayout.Valid c)
    (hc : f ≤ c) :
    c < denseLayout.next f c ∧ 8 * denseLayout.next f c ≤ 9 * c + 32 := by
  obtain ⟨h1, h2⟩ := hv
  have : ¬ c < f := by omega
  show c < (if c < f then min (4 * c) f else c + 4 * ((c / 4 + 7) / 8)) ∧
    8 * (if c < f then min (4 * c) f else c + 4 * ((c / 4 + 7) / 8)) ≤ 9 * c + 32
  rw [if_neg this]
  omega

/-- THE DENSITY OF THE DENSE LAYOUT: a growth is forced when `limit c` members are in `c` slots.
For `c ≥ 512` and a seed of at most 572 (the seeds of the 16 shards of a group are
`4 * (128 + k)`) the table after it has `next f c` slots, and the unused slots are at most 30%
of the members: `next f c ≤ 1.3 * limit c`. -/
theorem dense_after_growth (f c : Nat) (hf : denseLayout.Valid f) (hv : denseLayout.Valid c)
    (hf1 : 512 ≤ f) (hf2 : f ≤ 572) (h512 : 512 ≤ c) :
    10 * denseLayout.next f c ≤ 13 * denseLayout.limit c := by
  obtain ⟨h1, h2⟩ := hv
  obtain ⟨g1, g2⟩ := hf
  show 10 * (if c < f then min (4 * c) f else c + 4 * ((c / 4 + 7) / 8)) ≤ 13 * (7 * c / 8)
  split <;> omega

/-- THE SEEDS AND THE START: every table starts with one bucket (`start` = 4 slots); the seeds
of the 16 shards of a group, `4 * (128 + k)` slots for `k < 16`, are valid and different; and
from the start a shard reaches its seed in four growths (4, 16, 64, 256, then the seed), so a
run that stores few states holds one bucket per shard. After the seed the shards grow by the
dense rule, from 16 different capacities. -/
theorem dense_seeds (k : Nat) (hk : k < 16) :
    denseLayout.Valid (4 * (16 * 8 + k)) ∧ denseLayout.start = 4 ∧
    denseLayout.next (4 * (16 * 8 + k)) 4 = 16 ∧
    denseLayout.next (4 * (16 * 8 + k)) 16 = 64 ∧
    denseLayout.next (4 * (16 * 8 + k)) 64 = 256 ∧
    denseLayout.next (4 * (16 * 8 + k)) 256 = 4 * (16 * 8 + k) := by
  refine ⟨⟨by omega, by omega⟩, rfl, ?_, ?_, ?_, ?_⟩ <;>
  · show (if _ < 4 * (16 * 8 + k) then _ else _) = _
    rw [if_pos (by omega)]
    omega

/-! ## GROW -/

/-- Put `fp` at the ABSENT position of its probe (unchanged on FOUND or `full`, which do not
happen in a growth: `fold_regrow`). -/
def place (home : Nat → Fp → Nat) (sl : List Fp) (fp : Fp) : List Fp :=
  match probe home sl fp with
  | .found _ => sl
  | .absent p => setSlot sl p fp
  | .full => sl

/-- One old slot in a growth: an EMPTY slot is skipped, a value is placed. -/
def regrow (home : Nat → Fp → Nat) (acc : List Fp) (s : Fp) : List Fp :=
  if s = emptyFp then acc else place home acc s

/-- GROW of the slots into `n` slots: `n` EMPTY slots, then each old slot in position order. -/
def grow (home : Nat → Fp → Nat) (n : Nat) (sl : List Fp) : List Fp :=
  sl.foldl (regrow home) (List.replicate n emptyFp)

/-- The re-insert of a list of old values, one after the other, into slots with the probe
invariant that hold none of them, with room for all: the slots keep their number and the
invariant, each value is in one slot, the count adds up, and the members are the old members
and the list. -/
theorem fold_regrow (home : Nat → Fp → Nat) : ∀ (l acc : List Fp),
    ProbeInv home acc → Once acc → Once l → (∀ x, x ∈ l → x ≠ emptyFp → x ∉ acc) →
    filled acc + filled l ≤ acc.length →
    (l.foldl (regrow home) acc).length = acc.length ∧
    ProbeInv home (l.foldl (regrow home) acc) ∧
    Once (l.foldl (regrow home) acc) ∧
    filled (l.foldl (regrow home) acc) = filled acc + filled l ∧
    ∀ x, x ≠ emptyFp → (x ∈ l.foldl (regrow home) acc ↔ x ∈ acc ∨ x ∈ l)
  | [], acc, hi, ho, _, _, _ => ⟨rfl, hi, ho, rfl, fun x _ => by simp⟩
  | a :: l, acc, hi, ho, hl, hdis, hcount => by
    rw [List.foldl_cons]
    have hl' : Once l := (List.pairwise_cons.mp hl).2
    have ha_l := (List.pairwise_cons.mp hl).1
    by_cases ha : a = emptyFp
    · have hstep : regrow home acc a = acc := by
        unfold regrow
        rw [if_pos ha]
      rw [hstep]
      have hfa : filled (a :: l) = filled l := by
        show (if a = emptyFp then 0 else 1) + filled l = filled l
        rw [if_pos ha]
        omega
      obtain ⟨r1, r2, r3, r4, r5⟩ := fold_regrow home l acc hi ho hl'
        (fun x hx => hdis x (List.mem_cons.mpr (Or.inr hx))) (by omega)
      refine ⟨r1, r2, r3, by omega, fun x hx => ?_⟩
      rw [r5 x hx, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact absurd (h.trans ha) hx
        · exact Or.inr h
    · have hfa : filled (a :: l) = filled l + 1 := by
        show (if a = emptyFp then 0 else 1) + filled l = filled l + 1
        rw [if_neg ha]
        omega
      have hna : a ∉ acc := hdis a (List.mem_cons.mpr (Or.inl rfl)) ha
      obtain ⟨p, hpr, hp, hemp⟩ := exists_absent hi ha hna (by omega)
      have hstep : regrow home acc a = setSlot acc p a := by
        unfold regrow
        rw [if_neg ha]
        simp only [place, hpr]
      rw [hstep]
      have hdis' : ∀ x, x ∈ l → x ≠ emptyFp → x ∉ setSlot acc p a := by
        intro x hx hxe hm
        rcases mem_setSlot hm with h | h
        · exact hdis x (List.mem_cons.mpr (Or.inr hx)) hxe h
        · exact ha_l x hx ha h.symm
      obtain ⟨r1, r2, r3, r4, r5⟩ := fold_regrow home l (setSlot acc p a)
        (probeInv_setSlot hi ha hpr) (once_setSlot acc p a ho hna) hl' hdis'
        (by rw [length_setSlot, filled_setSlot acc p a hp hemp ha]; omega)
      refine ⟨by rw [r1, length_setSlot], r2, r3,
        by rw [r4, filled_setSlot acc p a hp hemp ha]; omega, fun x hx => ?_⟩
      rw [r5 x hx, mem_setSlot_iff hp hemp hx, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-- GROW of slots that hold each non-empty value once, into `n` slots with room for all of them:
`n` slots, the probe invariant in the new slots, each value once, the same number of non-empty
slots, the same non-empty values. It needs nothing of the old probe invariant or of the load. -/
theorem grow_spec (home : Nat → Fp → Nat) (n : Nat) (sl : List Fp) (ho : Once sl)
    (hn : filled sl ≤ n) :
    (grow home n sl).length = n ∧ ProbeInv home (grow home n sl) ∧
    Once (grow home n sl) ∧ filled (grow home n sl) = filled sl ∧
    ∀ x, x ≠ emptyFp → (x ∈ grow home n sl ↔ x ∈ sl) := by
  have hrep : ProbeInv home (List.replicate n emptyFp) :=
    fun q _ hne => absurd (slotAt_replicate _ q) hne
  obtain ⟨r1, r2, r3, r4, r5⟩ := fold_regrow home sl (List.replicate n emptyFp)
    hrep (once_replicate _) ho (fun x _ hx hm => hx (eq_of_mem_replicate' hm))
    (by rw [filled_replicate, List.length_replicate]; omega)
  refine ⟨by unfold grow; rw [r1, List.length_replicate], r2, r3,
    by unfold grow; rw [r4, filled_replicate]; omega, fun x hx => ?_⟩
  unfold grow
  rw [r5 x hx]
  exact ⟨fun h => h.elim (fun h' => absurd (eq_of_mem_replicate' h') hx) id, Or.inr⟩

/-! ## One shard -/

/-- One shard: the slots (`cap` = their number), `len`, and the flag `zero`. -/
structure Shard where
  slots : List Fp
  len : Nat
  zero : Bool
  /-- The number of slots of its first table. -/
  first : Nat

/-- A shard with `cap = 0`, whose first table will have `first` slots. -/
def Shard.init (first : Nat) : Shard := ⟨[], 0, false, first⟩

/-- `members` of the algorithm: `(0, 0)` when `zero` is set, and each non-empty value of the
slots. -/
def MemS (t : Shard) (x : Fp) : Prop :=
  (x = emptyFp ∧ t.zero = true) ∨ (x ≠ emptyFp ∧ x ∈ t.slots)

/-- The invariant of a shard under a layout: the probe invariant, each non-empty value once, `len` =
the number of non-empty slots, the load rule `len ≤ limit cap` (a table with slots), `cap` = 0 or a
valid capacity, and a valid first capacity. -/
structure Inv (L : Layout) (home : Nat → Fp → Nat) (t : Shard) : Prop where
  pinv : ProbeInv home t.slots
  once : Once t.slots
  lenEq : t.len = filled t.slots
  load : t.slots.length = 0 ∨ t.len ≤ L.limit t.slots.length
  capForm : t.slots.length = 0 ∨ L.Valid t.slots.length
  firstValid : L.Valid t.first

/-- `contains(fp)`: the flag for `(0, 0)`, else whether PROBE gives FOUND. -/
def containsS (home : Nat → Fp → Nat) (t : Shard) (fp : Fp) : Bool :=
  if fp = emptyFp then t.zero else
    match probe home t.slots fp with
    | .found _ => true
    | .absent _ => false
    | .full => false

/-- `if cap == 0: allocate the first table, of `start` EMPTY slots` (one bucket). -/
def alloc (L : Layout) (t : Shard) : Shard :=
  if t.slots.length = 0 then { t with slots := List.replicate L.start emptyFp } else t

/-- GROW of a shard with slots: the slots grow to `next cap`, `len` and `zero` stay. -/
def growS (L : Layout) (home : Nat → Fp → Nat) (t : Shard) : Shard :=
  { t with slots := grow home (L.next t.first t.slots.length) t.slots }

/-- The insert of a fingerprint other than `(0, 0)` into a shard with slots: FOUND gives false;
ABSENT grows first when `len + 1 > limit cap` (then the ABSENT position of the probe in the new
slots), writes the fingerprint, adds one to `len` and gives true. -/
def insertAt (L : Layout) (home : Nat → Fp → Nat) (t0 : Shard) (fp : Fp) : Shard × Bool :=
  match probe home t0.slots fp with
  | .found _ => (t0, false)
  | .absent p =>
    if L.limit t0.slots.length < t0.len + 1 then
      ({ growS L home t0 with slots := place home (growS L home t0).slots fp, len := t0.len + 1 },
        true)
    else
      ({ t0 with slots := setSlot t0.slots p fp, len := t0.len + 1 }, true)
  | .full => (t0, false)

/-- `insert(fp)` of the algorithm on one shard: the new shard and the result. -/
def insertS (L : Layout) (home : Nat → Fp → Nat) (t : Shard) (fp : Fp) : Shard × Bool :=
  if fp = emptyFp then ({ t with zero := true }, !t.zero) else insertAt L home (alloc L t) fp

/-- STATEMENT 1 (and 6) FOR THE EMPTY SHARD: the shard with `cap = 0` and a valid first capacity
holds the invariant. -/
theorem inv_init (L : Layout) (home : Nat → Fp → Nat) (first : Nat) (hf : L.Valid first) :
    Inv L home (Shard.init first) :=
  ⟨fun q hq _ => absurd hq (Nat.not_lt_zero q), List.Pairwise.nil, rfl, Or.inl rfl, Or.inl rfl, hf⟩

/-- The allocation of a shard with `cap = 0` keeps the invariant, `len`, `zero` and the members,
and gives slots. -/
theorem alloc_spec {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (hi : Inv L home t) :
    Inv L home (alloc L t) ∧ 0 < (alloc L t).slots.length ∧ (alloc L t).len = t.len ∧
    (alloc L t).zero = t.zero ∧ ∀ x, x ≠ emptyFp → (x ∈ (alloc L t).slots ↔ x ∈ t.slots) := by
  unfold alloc
  by_cases h0 : t.slots.length = 0
  · rw [if_pos h0]
    have hnil : t.slots = [] := List.eq_nil_of_length_eq_zero h0
    have hlen : t.len = 0 := by
      have h1 := hi.lenEq
      rw [hnil] at h1
      exact h1
    have hfp : 0 < L.start := by
      have := L.limit_lt _ L.start_valid
      omega
    refine ⟨⟨fun q _ hne => absurd (slotAt_replicate _ q) hne, once_replicate _, ?_, ?_, ?_,
      hi.firstValid⟩, ?_, rfl, rfl, fun x hx => ?_⟩
    · show t.len = filled (List.replicate L.start emptyFp)
      rw [filled_replicate, hlen]
    · refine Or.inr ?_
      show t.len ≤ L.limit (List.replicate L.start emptyFp).length
      rw [hlen]
      exact Nat.zero_le _
    · refine Or.inr ?_
      show L.Valid (List.replicate L.start emptyFp).length
      rw [List.length_replicate]
      exact L.start_valid
    · show 0 < (List.replicate L.start emptyFp).length
      rw [List.length_replicate]
      exact hfp
    · show x ∈ List.replicate L.start emptyFp ↔ x ∈ t.slots
      rw [hnil]
      exact ⟨fun h => absurd (eq_of_mem_replicate' h) hx, fun h => by cases h⟩
  · rw [if_neg h0]
    exact ⟨hi, by omega, rfl, rfl, fun _ _ => Iff.rfl⟩

/-- The insert of a fingerprint other than `(0, 0)` into a shard with the invariant and with
slots: the invariant holds after it; it gives true exactly when the fingerprint was in no
slot; the non-empty values after it are the old ones and the fingerprint; `zero` stays; `len`
grows by one exactly when it gives true. -/
theorem insertAt_spec {L : Layout} (home : Nat → Fp → Nat) (t0 : Shard) (fp : Fp)
    (hi : Inv L home t0) (hc : 0 < t0.slots.length) (hfp : fp ≠ emptyFp) :
    Inv L home (insertAt L home t0 fp).1 ∧
    ((insertAt L home t0 fp).2 = true ↔ fp ∉ t0.slots) ∧
    (∀ x, x ≠ emptyFp → (x ∈ (insertAt L home t0 fp).1.slots ↔ x ∈ t0.slots ∨ x = fp)) ∧
    (insertAt L home t0 fp).1.zero = t0.zero ∧
    (insertAt L home t0 fp).1.len =
      (if (insertAt L home t0 fp).2 = true then t0.len + 1 else t0.len) := by
  have hv : L.Valid t0.slots.length := by
    rcases hi.capForm with h | h
    · omega
    · exact h
  have hll := L.limit_lt _ hv
  have hnx := L.next_ge _ _ hi.firstValid hv
  have hstep := L.limit_step _ _ hi.firstValid hv
  have hload : t0.len ≤ L.limit t0.slots.length := by
    rcases hi.load with h | h
    · omega
    · exact h
  have hlt : filled t0.slots < t0.slots.length := by
    have h1 := hi.lenEq
    omega
  cases hpr : probe home t0.slots fp with
  | found p =>
    have hm : fp ∈ t0.slots := (probe_found_iff hi.pinv hfp).mp ⟨p, hpr⟩
    have e : insertAt L home t0 fp = (t0, false) := by simp only [insertAt, hpr]
    rw [e]
    refine ⟨hi, ⟨fun h => (by cases h), fun h => absurd hm h⟩,
      fun x _ => ⟨Or.inl, fun h => h.elim id (fun e => by rw [e]; exact hm)⟩, rfl, rfl⟩
  | full => exact absurd hpr (probe_not_full hlt fp)
  | absent p =>
    have hnm : fp ∉ t0.slots := not_mem_of_absent hi.pinv hfp hpr
    obtain ⟨j, hj, hpj, hemp, _, _⟩ := probe_absent hpr
    have hp : p < t0.slots.length := by rw [hpj]; exact Nat.mod_lt _ hc
    by_cases hg : L.limit t0.slots.length < t0.len + 1
    · have e : insertAt L home t0 fp = ({ growS L home t0 with
          slots := place home (growS L home t0).slots fp, len := t0.len + 1 }, true) := by
        simp only [insertAt, hpr, if_pos hg]
      rw [e]
      obtain ⟨g1, g2, g3, g4, g5⟩ :=
        grow_spec home (L.next t0.first t0.slots.length) t0.slots hi.once (by omega)
      have hng : fp ∉ grow home (L.next t0.first t0.slots.length) t0.slots :=
        fun h => hnm ((g5 fp hfp).mp h)
      obtain ⟨p', hpr', hp', hemp'⟩ := exists_absent g2 hfp hng (by rw [g4, g1]; omega)
      have hpl : place home (grow home (L.next t0.first t0.slots.length) t0.slots) fp = setSlot (grow home (L.next t0.first t0.slots.length) t0.slots) p' fp := by
        simp only [place, hpr']
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, hi.firstValid⟩, ⟨fun _ => hnm, fun _ => rfl⟩, fun x hx => ?_,
        rfl, rfl⟩
      · show ProbeInv home (place home (grow home (L.next t0.first t0.slots.length) t0.slots) fp)
        rw [hpl]
        exact probeInv_setSlot g2 hfp hpr'
      · show Once (place home (grow home (L.next t0.first t0.slots.length) t0.slots) fp)
        rw [hpl]
        exact once_setSlot _ p' fp g3 hng
      · show t0.len + 1 = filled (place home (grow home (L.next t0.first t0.slots.length) t0.slots) fp)
        rw [hpl, filled_setSlot _ p' fp hp' hemp' hfp, g4, hi.lenEq]
      · refine Or.inr ?_
        show t0.len + 1 ≤ L.limit (place home (grow home (L.next t0.first t0.slots.length) t0.slots) fp).length
        rw [hpl, length_setSlot, g1]
        omega
      · refine Or.inr ?_
        show L.Valid (place home (grow home (L.next t0.first t0.slots.length) t0.slots) fp).length
        rw [hpl, length_setSlot, g1]
        exact L.next_valid _ _ hi.firstValid hv
      · show x ∈ place home (grow home (L.next t0.first t0.slots.length) t0.slots) fp ↔ x ∈ t0.slots ∨ x = fp
        rw [hpl, mem_setSlot_iff hp' hemp' hx, g5 x hx]
    · have e : insertAt L home t0 fp =
          ({ t0 with slots := setSlot t0.slots p fp, len := t0.len + 1 }, true) := by
        simp only [insertAt, hpr, if_neg hg]
      rw [e]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, hi.firstValid⟩, ⟨fun _ => hnm, fun _ => rfl⟩, fun x hx => ?_,
        rfl, rfl⟩
      · exact probeInv_setSlot hi.pinv hfp hpr
      · exact once_setSlot _ p fp hi.once hnm
      · show t0.len + 1 = filled (setSlot t0.slots p fp)
        rw [filled_setSlot _ p fp hp hemp hfp, hi.lenEq]
      · refine Or.inr ?_
        show t0.len + 1 ≤ L.limit (setSlot t0.slots p fp).length
        rw [length_setSlot]
        omega
      · show (setSlot t0.slots p fp).length = 0 ∨ L.Valid (setSlot t0.slots p fp).length
        rw [length_setSlot]
        exact hi.capForm
      · show x ∈ setSlot t0.slots p fp ↔ x ∈ t0.slots ∨ x = fp
        exact mem_setSlot_iff hp hemp hx

/-- The insert into one shard with the invariant: the invariant after it, the result, the
members after it and `len` after it. -/
theorem insertS_spec {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (fp : Fp)
    (hi : Inv L home t) :
    Inv L home (insertS L home t fp).1 ∧
    ((insertS L home t fp).2 = true ↔ ¬ MemS t fp) ∧
    (∀ x, MemS (insertS L home t fp).1 x ↔ MemS t x ∨ x = fp) ∧
    (insertS L home t fp).1.len =
      (if (insertS L home t fp).2 = true ∧ fp ≠ emptyFp then t.len + 1 else t.len) := by
  by_cases hfp : fp = emptyFp
  · have e : insertS L home t fp = ({ t with zero := true }, !t.zero) := by
      unfold insertS
      rw [if_pos hfp]
    rw [e]
    refine ⟨⟨hi.pinv, hi.once, hi.lenEq, hi.load, hi.capForm, hi.firstValid⟩, ?_, fun x => ?_, ?_⟩
    · unfold MemS
      cases hz : t.zero <;> simp [hfp]
    · unfold MemS
      rw [hfp]
      by_cases hx : x = emptyFp
      · simp [hx]
      · simp [hx]
    · simp [hfp]
  · have e : insertS L home t fp = insertAt L home (alloc L t) fp := by
      unfold insertS
      rw [if_neg hfp]
    rw [e]
    obtain ⟨a1, a2, a3, a4, a5⟩ := alloc_spec home t hi
    obtain ⟨s1, s2, s3, s4, s5⟩ := insertAt_spec home (alloc L t) fp a1 a2 hfp
    refine ⟨s1, ?_, fun x => ?_, ?_⟩
    · rw [s2]
      constructor
      · intro h hm
        rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hfp h1
        · exact h ((a5 fp hfp).mpr h2)
      · intro h hm
        exact h (Or.inr ⟨hfp, (a5 fp hfp).mp hm⟩)
    · unfold MemS
      rw [s4, a4]
      by_cases hx : x = emptyFp
      · constructor
        · rintro (⟨_, hz⟩ | ⟨hne, _⟩)
          · exact Or.inl (Or.inl ⟨hx, hz⟩)
          · exact absurd hx hne
        · rintro ((⟨_, hz⟩ | ⟨hne, _⟩) | hxf)
          · exact Or.inl ⟨hx, hz⟩
          · exact absurd hx hne
          · exact (hfp (by rw [← hxf]; exact hx)).elim
      · rw [s3 x hx, a5 x hx]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2 | h2⟩)
          · exact absurd h1 hx
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
          · exact Or.inr h2
        · rintro ((⟨h1, _⟩ | ⟨_, h2⟩) | h2)
          · exact absurd h1 hx
          · exact Or.inr ⟨hx, Or.inl h2⟩
          · exact Or.inr ⟨hx, Or.inr h2⟩
    · rw [s5, a3]
      by_cases hr : (insertAt L home (alloc L t) fp).2 = true
      · simp [hr, hfp]
      · simp [hr]

/-- STATEMENT 1 (and 6) FOR INSERT: an insert keeps the invariant of a shard: the probe
invariant, each value once, `len`, the load rule and the form of `cap`. -/
theorem inv_insert {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (fp : Fp) (hi : Inv L home t) :
    Inv L home (insertS L home t fp).1 :=
  (insertS_spec home t fp hi).1

/-- STATEMENT 4, THE RESULT: under the invariant, `insert(fp)` gives true exactly when `fp` was
not a member. -/
theorem insert_true_iff {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (fp : Fp) (hi : Inv L home t) :
    (insertS L home t fp).2 = true ↔ ¬ MemS t fp :=
  (insertS_spec home t fp hi).2.1

/-- STATEMENT 4, THE MEMBERS: under the invariant, the members after `insert(fp)` are the old
members and `fp`. -/
theorem insert_members {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (fp : Fp) (hi : Inv L home t)
    (x : Fp) : MemS (insertS L home t fp).1 x ↔ MemS t x ∨ x = fp :=
  (insertS_spec home t fp hi).2.2.1 x

/-- STATEMENT 4, `len`: under the invariant, `len` grows by one when the insert gives true and
`fp` is not `(0, 0)`; else it stays. -/
theorem insert_len {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (fp : Fp) (hi : Inv L home t) :
    (insertS L home t fp).1.len =
      (if (insertS L home t fp).2 = true ∧ fp ≠ emptyFp then t.len + 1 else t.len) :=
  (insertS_spec home t fp hi).2.2.2

/-- STATEMENT 3 WITH THE ZERO FLAG: under the probe invariant, `contains(fp)` is true exactly
when `fp` is a member. For `cap = 0` the walk has no step and the answer is false for a
fingerprint other than `(0, 0)`. -/
theorem containsS_iff (home : Nat → Fp → Nat) (t : Shard) (hp : ProbeInv home t.slots)
    (fp : Fp) : containsS home t fp = true ↔ MemS t fp := by
  unfold containsS MemS
  by_cases hfp : fp = emptyFp
  · rw [if_pos hfp]
    constructor
    · intro h
      exact Or.inl ⟨hfp, h⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd hfp h
  · rw [if_neg hfp]
    cases hpr : probe home t.slots fp with
    | found p =>
      show true = true ↔ _
      exact ⟨fun _ => Or.inr ⟨hfp, (probe_found_iff hp hfp).mp ⟨p, hpr⟩⟩, fun _ => rfl⟩
    | absent p =>
      show false = true ↔ _
      refine ⟨fun h => absurd h (by decide), ?_⟩
      rintro (⟨h, _⟩ | ⟨_, hm⟩)
      · exact absurd h hfp
      · exact absurd hm (not_mem_of_absent hp hfp hpr)
    | full =>
      show false = true ↔ _
      refine ⟨fun h => absurd h (by decide), ?_⟩
      rintro (⟨h, _⟩ | ⟨_, hm⟩)
      · exact absurd h hfp
      · obtain ⟨p, hp'⟩ := (probe_found_iff hp hfp).mpr hm
        rw [hpr] at hp'
        cases hp'

/-- GROW of a shard with the invariant and with slots: the invariant after it, the same members,
the same `len`, `cap` becomes `next cap`, and there is room for one more member before the next
growth: `len + 1 ≤ limit cap'`. -/
theorem growS_spec {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (hi : Inv L home t)
    (hc : 0 < t.slots.length) :
    Inv L home (growS L home t) ∧ (∀ x, MemS (growS L home t) x ↔ MemS t x) ∧
    (growS L home t).len = t.len ∧
    (growS L home t).slots.length = L.next t.first t.slots.length ∧
    (growS L home t).len + 1 ≤ L.limit (growS L home t).slots.length := by
  have hv : L.Valid t.slots.length := by
    rcases hi.capForm with h | h
    · omega
    · exact h
  have hnx := L.next_ge _ _ hi.firstValid hv
  have hstep := L.limit_step _ _ hi.firstValid hv
  have hload : t.len ≤ L.limit t.slots.length := by
    rcases hi.load with h | h
    · omega
    · exact h
  have hf := filled_le t.slots
  have hl := hi.lenEq
  obtain ⟨g1, g2, g3, g4, g5⟩ := grow_spec home (L.next t.first t.slots.length) t.slots hi.once (by omega)
  refine ⟨⟨g2, g3, ?_, ?_, ?_, hi.firstValid⟩, fun x => ?_, rfl, g1, ?_⟩
  · show t.len = filled (grow home (L.next t.first t.slots.length) t.slots)
    rw [g4]
    exact hi.lenEq
  · refine Or.inr ?_
    show t.len ≤ L.limit (grow home (L.next t.first t.slots.length) t.slots).length
    rw [g1]
    omega
  · refine Or.inr ?_
    show L.Valid (grow home (L.next t.first t.slots.length) t.slots).length
    rw [g1]
    exact L.next_valid _ _ hi.firstValid hv
  · show (x = emptyFp ∧ t.zero = true) ∨ (x ≠ emptyFp ∧ x ∈ grow home (L.next t.first t.slots.length) t.slots) ↔
      (x = emptyFp ∧ t.zero = true) ∨ (x ≠ emptyFp ∧ x ∈ t.slots)
    constructor
    · rintro (h | ⟨hx, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hx, (g5 x hx).mp hm⟩
    · rintro (h | ⟨hx, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hx, (g5 x hx).mpr hm⟩
  · show t.len + 1 ≤ L.limit (grow home (L.next t.first t.slots.length) t.slots).length
    rw [g1]
    omega

/-- STATEMENT 1 (and 6) FOR GROW, and statement 5, "keeps statement 1": GROW keeps the invariant
of a shard with slots. -/
theorem inv_grow {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (hi : Inv L home t)
    (hc : 0 < t.slots.length) : Inv L home (growS L home t) :=
  (growS_spec home t hi hc).1

/-- STATEMENT 5, THE MEMBERS: GROW loses no member and adds none. -/
theorem grow_members {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (hi : Inv L home t)
    (hc : 0 < t.slots.length) (x : Fp) : MemS (growS L home t) x ↔ MemS t x :=
  (growS_spec home t hi hc).2.1 x

/-- STATEMENT 5, `len`: GROW keeps `len`. It is also the number of non-empty slots after the
growth (`inv_grow`). -/
theorem grow_len {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (hi : Inv L home t)
    (hc : 0 < t.slots.length) : (growS L home t).len = t.len :=
  (growS_spec home t hi hc).2.2.1

/-- STATEMENT 5, `cap`: GROW gives `cap` the capacity that the layout names. -/
theorem grow_cap {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (hi : Inv L home t)
    (hc : 0 < t.slots.length) : (growS L home t).slots.length = L.next t.first t.slots.length :=
  (growS_spec home t hi hc).2.2.2.1

/-- STATEMENT 5, THE LOAD BOUND: after GROW of a shard with the invariant (so with
`len ≤ limit cap`), the table has room for one more member: `len + 1 ≤ limit cap'`. -/
theorem grow_load {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (hi : Inv L home t)
    (hc : 0 < t.slots.length) :
    (growS L home t).len + 1 ≤ L.limit (growS L home t).slots.length :=
  (growS_spec home t hi hc).2.2.2.2

/-- STATEMENT 6, THE LOAD RULE: a shard with the invariant has `len = 0` when `cap = 0`, and
`len ≤ limit cap` when `cap > 0`. The invariant holds for the empty shard and after each insert
and growth (`inv_init`, `inv_insert`, `inv_grow`); `contains` changes nothing. -/
theorem load_rule {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (hi : Inv L home t) :
    (t.slots.length = 0 ∧ t.len = 0) ∨ (0 < t.slots.length ∧ t.len ≤ L.limit t.slots.length) := by
  have h2 := hi.lenEq
  by_cases h0 : t.slots.length = 0
  · have hnil : t.slots = [] := List.eq_nil_of_length_eq_zero h0
    rw [hnil] at h2
    exact Or.inl ⟨h0, h2⟩
  · rcases hi.load with h | h
    · exact absurd h h0
    · exact Or.inr ⟨by omega, h⟩

/-- STATEMENT 6 GIVES STATEMENT 2 ITS HYPOTHESIS: under the invariant with `cap > 0`,
`len < cap`, and fewer than `cap` slots are non-empty. -/
theorem len_lt_cap {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (hi : Inv L home t)
    (hc : 0 < t.slots.length) : t.len < t.slots.length ∧ filled t.slots < t.slots.length := by
  have hv : L.Valid t.slots.length := by
    rcases hi.capForm with h | h
    · omega
    · exact h
  have hll := L.limit_lt _ hv
  have h2 := hi.lenEq
  have h1 : t.len ≤ L.limit t.slots.length := by
    rcases hi.load with h | h
    · omega
    · exact h
  omega

/-- STATEMENT 2 IN AN INSERT: under the invariant, the probe of an insert ends, in the slots
after the allocation and in the slots after a growth. -/
theorem insertS_never_full {L : Layout} (home : Nat → Fp → Nat) (t : Shard) (fp : Fp)
    (hi : Inv L home t) :
    probe home (alloc L t).slots fp ≠ .full ∧ probe home (growS L home (alloc L t)).slots fp ≠ .full := by
  obtain ⟨a1, a2, _, _, _⟩ := alloc_spec home t hi
  have g1 := inv_grow home (alloc L t) a1 a2
  have hv : L.Valid (alloc L t).slots.length := by
    rcases a1.capForm with h | h
    · omega
    · exact h
  have hc : 0 < (growS L home (alloc L t)).slots.length := by
    rw [grow_cap home (alloc L t) a1 a2]
    have := L.next_ge _ _ a1.firstValid hv
    omega
  exact ⟨probe_not_full (len_lt_cap home (alloc L t) a1 a2).2 fp,
    probe_not_full (len_lt_cap home _ g1 hc).2 fp⟩

/-! ## The table of `S` shards (statement 7) -/

/-- A table of `S` shards. -/
abbrev Table (S : Nat) := Fin S → Shard

/-- The table with shard `i` replaced by `s`. -/
def upd {S : Nat} (T : Table S) (i : Fin S) (s : Shard) : Table S :=
  fun j => if j = i then s else T j

/-- The table of shards with `cap = 0`, shard `i` with the first capacity `first i`. -/
def initT {S : Nat} (first : Fin S → Nat) : Table S := fun i => Shard.init (first i)

/-- `insert(fp)` on the table: the insert into shard `shard fp`. -/
def insertT {S : Nat} (L : Layout) (home : Nat → Fp → Nat) (shard : Fp → Fin S) (T : Table S) (fp : Fp) :
    Table S × Bool :=
  (upd T (shard fp) (insertS L home (T (shard fp)) fp).1, (insertS L home (T (shard fp)) fp).2)

/-- `contains(fp)` on the table: the contains of shard `shard fp`. -/
def containsT {S : Nat} (home : Nat → Fp → Nat) (shard : Fp → Fin S) (T : Table S) (fp : Fp) :
    Bool :=
  containsS home (T (shard fp)) fp

/-- GROW of shard `i` of the table. -/
def growT {S : Nat} (L : Layout) (home : Nat → Fp → Nat) (T : Table S) (i : Fin S) : Table S :=
  upd T i (growS L home (T i))

/-- A member of the table: a member of one of its shards. -/
def MemT {S : Nat} (T : Table S) (x : Fp) : Prop := ∃ i, MemS (T i) x

/-- The invariant of a table: each shard holds its invariant, and each member of shard `i` has
`shard x = i`. -/
structure InvT {S : Nat} (L : Layout) (home : Nat → Fp → Nat) (shard : Fp → Fin S) (T : Table S) : Prop where
  inv : ∀ i, Inv L home (T i)
  own : ∀ i x, MemS (T i) x → shard x = i

/-- The replaced shard. -/
theorem upd_same {S : Nat} (T : Table S) (i : Fin S) (s : Shard) : upd T i s i = s := if_pos rfl

/-- Another shard is not replaced. -/
theorem upd_other {S : Nat} (T : Table S) {i j : Fin S} (s : Shard) (h : j ≠ i) :
    upd T i s j = T j := if_neg h

/-- STATEMENT 7, WRITES: `insert(fp)` changes no shard other than `shard fp`. -/
theorem insertT_other {S : Nat} {L : Layout} (home : Nat → Fp → Nat) (shard : Fp → Fin S) (T : Table S)
    (fp : Fp) (j : Fin S) (h : j ≠ shard fp) : (insertT L home shard T fp).1 j = T j :=
  upd_other T _ h

/-- STATEMENT 7: shard `shard fp` after `insert(fp)` on the table is the shard after the insert of
statement 4. -/
theorem insertT_at {S : Nat} {L : Layout} (home : Nat → Fp → Nat) (shard : Fp → Fin S) (T : Table S)
    (fp : Fp) : (insertT L home shard T fp).1 (shard fp) = (insertS L home (T (shard fp)) fp).1 :=
  upd_same T _ _

/-- STATEMENT 7, READS: the result of `insert(fp)` and the new shard `shard fp` depend only on
shard `shard fp`: two tables with the same shard `shard fp` give the same. -/
theorem insertT_reads {S : Nat} {L : Layout} (home : Nat → Fp → Nat) (shard : Fp → Fin S) (T T' : Table S)
    (fp : Fp) (h : T (shard fp) = T' (shard fp)) :
    (insertT L home shard T fp).2 = (insertT L home shard T' fp).2 ∧
    (insertT L home shard T fp).1 (shard fp) = (insertT L home shard T' fp).1 (shard fp) := by
  refine ⟨?_, ?_⟩
  · show (insertS L home (T (shard fp)) fp).2 = (insertS L home (T' (shard fp)) fp).2
    rw [h]
  · rw [insertT_at, insertT_at, h]

/-- STATEMENT 7, READS: `contains(fp)` depends only on shard `shard fp`. -/
theorem containsT_reads {S : Nat} (home : Nat → Fp → Nat) (shard : Fp → Fin S) (T T' : Table S)
    (fp : Fp) (h : T (shard fp) = T' (shard fp)) :
    containsT home shard T fp = containsT home shard T' fp := by
  show containsS home (T (shard fp)) fp = containsS home (T' (shard fp)) fp
  rw [h]

/-- STATEMENT 7, MEMBERSHIP: under the table invariant, `x` is a member of the table exactly
when it is a member of shard `shard x`. -/
theorem memT_iff {S : Nat} {L : Layout} {home : Nat → Fp → Nat} {shard : Fp → Fin S} {T : Table S}
    (hT : InvT L home shard T) (x : Fp) : MemT T x ↔ MemS (T (shard x)) x :=
  ⟨fun ⟨i, hi⟩ => by rw [hT.own i x hi]; exact hi, fun h => ⟨shard x, h⟩⟩

/-- STATEMENT 7, DISJOINT: under the table invariant, no fingerprint is a member of two
shards. -/
theorem memT_disjoint {S : Nat} {L : Layout} {home : Nat → Fp → Nat} {shard : Fp → Fin S} {T : Table S}
    (hT : InvT L home shard T) {i j : Fin S} {x : Fp} (hi : MemS (T i) x) (hj : MemS (T j) x) :
    i = j :=
  (hT.own i x hi).symm.trans (hT.own j x hj)

/-- The empty table holds the table invariant. -/
theorem invT_init {S : Nat} (L : Layout) (home : Nat → Fp → Nat) (shard : Fp → Fin S)
    (first : Fin S → Nat) (hf : ∀ i, L.Valid (first i)) :
    InvT L home shard (initT first) :=
  ⟨fun i => inv_init L home (first i) (hf i), fun _ x hm => by
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · cases h⟩

/-- The empty table has no member. -/
theorem memT_init {S : Nat} (first : Fin S → Nat) (x : Fp) : ¬ MemT (initT first) x := by
  rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · cases h
  · cases h

/-- STATEMENTS 4 AND 7 FOR THE TABLE: under the table invariant, `insert(fp)` keeps it, gives
true exactly when `fp` was not a member of the table, and the members of the table after it
are the old members and `fp`. -/
theorem insertT_spec {S : Nat} {L : Layout} (home : Nat → Fp → Nat) (shard : Fp → Fin S) (T : Table S)
    (fp : Fp) (hT : InvT L home shard T) :
    InvT L home shard (insertT L home shard T fp).1 ∧
    ((insertT L home shard T fp).2 = true ↔ ¬ MemT T fp) ∧
    (∀ x, MemT (insertT L home shard T fp).1 x ↔ MemT T x ∨ x = fp) := by
  obtain ⟨s1, s2, s3, _⟩ := insertS_spec home (T (shard fp)) fp (hT.inv _)
  have hown : ∀ i x, MemS ((insertT L home shard T fp).1 i) x → shard x = i := by
    intro i x hm
    by_cases hi : i = shard fp
    · rw [hi] at hm ⊢
      rw [insertT_at] at hm
      rcases (s3 x).mp hm with h | h
      · exact hT.own _ x h
      · rw [h]
    · rw [insertT_other home shard T fp i hi] at hm
      exact hT.own i x hm
  have hinv : InvT L home shard (insertT L home shard T fp).1 := by
    refine ⟨fun i => ?_, hown⟩
    by_cases hi : i = shard fp
    · rw [hi, insertT_at]
      exact s1
    · rw [insertT_other home shard T fp i hi]
      exact hT.inv i
  refine ⟨hinv, ?_, fun x => ?_⟩
  · show (insertS L home (T (shard fp)) fp).2 = true ↔ ¬ MemT T fp
    rw [s2, memT_iff hT fp]
  · rw [memT_iff hinv x, memT_iff hT x]
    by_cases hx : shard x = shard fp
    · rw [hx, insertT_at, s3 x]
    · rw [insertT_other home shard T fp (shard x) hx]
      exact ⟨Or.inl, fun h => h.elim id (fun e => (hx (by rw [e])).elim)⟩

/-- STATEMENTS 3 AND 7 FOR THE TABLE: under the table invariant, `contains(fp)` is true exactly
when `fp` is a member of the table. -/
theorem containsT_iff {S : Nat} {L : Layout} (home : Nat → Fp → Nat) (shard : Fp → Fin S) (T : Table S)
    (hT : InvT L home shard T) (fp : Fp) : containsT home shard T fp = true ↔ MemT T fp := by
  rw [memT_iff hT fp]
  exact containsS_iff home _ (hT.inv _).pinv fp

/-- STATEMENTS 5 AND 7 FOR THE TABLE: GROW of shard `i` keeps the table invariant and the members
of the table, and changes no other shard. -/
theorem growT_spec {S : Nat} {L : Layout} (home : Nat → Fp → Nat) (shard : Fp → Fin S) (T : Table S)
    (hT : InvT L home shard T) (i : Fin S) (hc : 0 < (T i).slots.length) :
    InvT L home shard (growT L home T i) ∧ (∀ x, MemT (growT L home T i) x ↔ MemT T x) ∧
    (∀ j, j ≠ i → growT L home T i j = T j) := by
  obtain ⟨g1, g2, _, _, _⟩ := growS_spec home (T i) (hT.inv i) hc
  have hmem : ∀ j x, MemS (growT L home T i j) x ↔ MemS (T j) x := by
    intro j x
    by_cases hj : j = i
    · rw [hj]
      unfold growT
      rw [upd_same]
      exact g2 x
    · unfold growT
      rw [upd_other _ _ hj]
  refine ⟨⟨fun j => ?_, fun j x hm => hT.own j x ((hmem j x).mp hm)⟩,
    fun x => ⟨fun ⟨j, hj⟩ => ⟨j, (hmem j x).mp hj⟩, fun ⟨j, hj⟩ => ⟨j, (hmem j x).mpr hj⟩⟩,
    fun j hj => upd_other _ _ hj⟩
  by_cases hj : j = i
  · rw [hj]
    unfold growT
    rw [upd_same]
    exact g1
  · unfold growT
    rw [upd_other _ _ hj]
    exact hT.inv j

/-! ## A sequence of inserts -/

/-- The table after the inserts of a list, in its order. -/
def finalT {S : Nat} (L : Layout) (home : Nat → Fp → Nat) (shard : Fp → Fin S) : Table S → List Fp → Table S
  | T, [] => T
  | T, fp :: l => finalT L home shard (insertT L home shard T fp).1 l

/-- The fingerprints whose insert gave true, in the order of the list. -/
def winners {S : Nat} (L : Layout) (home : Nat → Fp → Nat) (shard : Fp → Fin S) :
    Table S → List Fp → List Fp
  | _, [] => []
  | T, fp :: l => (if (insertT L home shard T fp).2 = true then [fp] else []) ++
      winners L home shard (insertT L home shard T fp).1 l

/-- The number of inserts of the list that gave true. -/
def wins {S : Nat} (L : Layout) (home : Nat → Fp → Nat) (shard : Fp → Fin S) : Table S → List Fp → Nat
  | _, [] => 0
  | T, fp :: l => (if (insertT L home shard T fp).2 = true then 1 else 0) +
      wins L home shard (insertT L home shard T fp).1 l

/-- The inserts of a list into a table with the invariant: the invariant after them; the
members are the old members and the list; each fingerprint whose insert gave true is there
once, and these are exactly the fingerprints of the list that were not members; the number of
inserts that gave true is their number. -/
theorem run_spec {S : Nat} {L : Layout} (home : Nat → Fp → Nat) (shard : Fp → Fin S) :
    ∀ (l : List Fp) (T : Table S), InvT L home shard T →
    InvT L home shard (finalT L home shard T l) ∧
    (∀ x, MemT (finalT L home shard T l) x ↔ MemT T x ∨ x ∈ l) ∧
    (winners L home shard T l).Nodup ∧
    (∀ x, x ∈ winners L home shard T l ↔ x ∈ l ∧ ¬ MemT T x) ∧
    wins L home shard T l = (winners L home shard T l).length
  | [], T, hT => ⟨hT, fun x => by simp [finalT], List.nodup_nil, fun x => by simp [winners], rfl⟩
  | fp :: l, T, hT => by
    obtain ⟨i1, i2, i3⟩ := insertT_spec home shard T fp hT
    obtain ⟨r1, r2, r3, r4, r5⟩ := run_spec home shard l _ i1
    refine ⟨r1, fun x => ?_, ?_, fun x => ?_, ?_⟩
    · show MemT (finalT L home shard (insertT L home shard T fp).1 l) x ↔ _
      rw [r2 x, i3 x, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    · show ((if (insertT L home shard T fp).2 = true then [fp] else []) ++
        winners L home shard (insertT L home shard T fp).1 l).Nodup
      by_cases hr : (insertT L home shard T fp).2 = true
      · rw [if_pos hr]
        show (fp :: winners L home shard (insertT L home shard T fp).1 l).Nodup
        rw [List.nodup_cons]
        exact ⟨fun hm => ((r4 fp).mp hm).2 ((i3 fp).mpr (Or.inr rfl)), r3⟩
      · rw [if_neg hr]
        exact r3
    · show x ∈ (if (insertT L home shard T fp).2 = true then [fp] else []) ++
        winners L home shard (insertT L home shard T fp).1 l ↔ x ∈ fp :: l ∧ ¬ MemT T x
      rw [List.mem_append, r4 x, i3 x, List.mem_cons]
      by_cases hr : (insertT L home shard T fp).2 = true
      · rw [if_pos hr]
        have hnm : ¬ MemT T fp := i2.mp hr
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · rw [List.mem_singleton.mp h]
            exact ⟨Or.inl rfl, hnm⟩
          · exact ⟨Or.inr h1, fun h => h2 (Or.inl h)⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inl (List.mem_singleton.mpr h1)
          · by_cases hxf : x = fp
            · exact Or.inl (List.mem_singleton.mpr hxf)
            · exact Or.inr ⟨h1, fun h => h.elim h2 hxf⟩
      · rw [if_neg hr]
        have hm : MemT T fp := Classical.byContradiction (fun h => hr (i2.mpr h))
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · cases h
          · exact ⟨Or.inr h1, fun h => h2 (Or.inl h)⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact (h2 (by rw [h1]; exact hm)).elim
          · exact Or.inr ⟨h1, fun h => h.elim h2 (fun e => h2 (by rw [e]; exact hm))⟩
    · show (if (insertT L home shard T fp).2 = true then 1 else 0) +
          wins L home shard (insertT L home shard T fp).1 l =
        ((if (insertT L home shard T fp).2 = true then [fp] else []) ++
          winners L home shard (insertT L home shard T fp).1 l).length
      rw [r5, List.length_append]
      by_cases hr : (insertT L home shard T fp).2 = true
      · simp [hr]
      · simp [hr]

/-- The list without the value `a`. -/
def without (a : Fp) : List Fp → List Fp
  | [] => []
  | b :: l => if b = a then without a l else b :: without a l

/-- The members of the list without `a`. -/
theorem mem_without (a x : Fp) : ∀ l : List Fp, x ∈ without a l ↔ x ∈ l ∧ x ≠ a
  | [] => by simp [without]
  | b :: l => by
    by_cases hb : b = a
    · have e : without a (b :: l) = without a l := if_pos hb
      rw [e, mem_without a x l, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (h1.trans hb) h2
        · exact ⟨h1, h2⟩
    · have e : without a (b :: l) = b :: without a l := if_neg hb
      rw [e, List.mem_cons, mem_without a x l, List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨Or.inl h, fun e' => hb (by rw [← h]; exact e')⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩

/-- Removing a value does not make a list longer. -/
theorem length_without_le (a : Fp) : ∀ l : List Fp, (without a l).length ≤ l.length
  | [] => Nat.le_refl 0
  | b :: l => by
    have ih := length_without_le a l
    by_cases hb : b = a
    · have e : without a (b :: l) = without a l := if_pos hb
      rw [e, List.length_cons]
      omega
    · have e : without a (b :: l) = b :: without a l := if_neg hb
      rw [e, List.length_cons, List.length_cons]
      omega

/-- Removing a member makes a list shorter. -/
theorem length_without_lt (a : Fp) : ∀ l : List Fp, a ∈ l → (without a l).length < l.length
  | [], h => by cases h
  | b :: l, h => by
    by_cases hb : b = a
    · have e : without a (b :: l) = without a l := if_pos hb
      rw [e, List.length_cons]
      have := length_without_le a l
      omega
    · have e : without a (b :: l) = b :: without a l := if_neg hb
      have hl : a ∈ l := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hb
        · exact h'
      have := length_without_lt a l hl
      rw [e, List.length_cons, List.length_cons]
      omega

/-- A list without repeats whose members are in `B` is not longer than `B`. -/
theorem nodup_length_le : ∀ (A B : List Fp), A.Nodup → (∀ x, x ∈ A → x ∈ B) →
    A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: A, B, hA, hsub => by
    rw [List.nodup_cons] at hA
    have hB : a ∈ B := hsub a (List.mem_cons.mpr (Or.inl rfl))
    have h1 := nodup_length_le A (without a B) hA.2 (fun x hx =>
      (mem_without a x B).mpr ⟨hsub x (List.mem_cons.mpr (Or.inr hx)),
        fun e => hA.1 (by rw [← e]; exact hx)⟩)
    have h2 := length_without_lt a B hB
    rw [List.length_cons]
    omega

/-- THE SEQUENCE FROM THE EMPTY TABLE: for any list of inserts into the empty table of `S`
shards, for every home and shard function: the table invariant holds after them; the members
are exactly the inserted fingerprints; the fingerprints whose insert gave true have no repeat
and are exactly the inserted fingerprints; and the number of inserts that gave true is the
length of every list without repeats that has the members of the list (the number of distinct
fingerprints). -/
theorem run_from_empty {S : Nat} (L : Layout) (home : Nat → Fp → Nat) (shard : Fp → Fin S)
    (first : Fin S → Nat) (hf : ∀ i, L.Valid (first i)) (l : List Fp) :
    InvT L home shard (finalT L home shard (initT first) l) ∧
    (∀ x, MemT (finalT L home shard (initT first) l) x ↔ x ∈ l) ∧
    (winners L home shard (initT first) l).Nodup ∧
    (∀ x, x ∈ winners L home shard (initT first) l ↔ x ∈ l) ∧
    ∀ D : List Fp, D.Nodup → (∀ x, x ∈ D ↔ x ∈ l) → wins L home shard (initT first) l = D.length := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := run_spec home shard l (initT first) (invT_init L home shard first hf)
  have hw : ∀ x, x ∈ winners L home shard (initT first) l ↔ x ∈ l :=
    fun x => by rw [r4 x]; exact ⟨fun h => h.1, fun h => ⟨h, memT_init first x⟩⟩
  refine ⟨r1, fun x => ?_, r3, hw, fun D hD hDl => ?_⟩
  · rw [r2 x]
    exact ⟨fun h => h.elim (fun h' => absurd h' (memT_init first x)) id, Or.inr⟩
  · rw [r5]
    have h1 := nodup_length_le _ D r3 (fun x hx => (hDl x).mpr ((hw x).mp hx))
    have h2 := nodup_length_le D _ hD (fun x hx => (hw x).mpr ((hDl x).mp hx))
    omega

/-- STATEMENT 4, "SO": after the inserts of a list into the empty table, `contains(x)` is true
exactly when `x` was inserted: an inserted fingerprint is found, one never inserted is not. -/
theorem containsT_after_run {S : Nat} (L : Layout) (home : Nat → Fp → Nat) (shard : Fp → Fin S)
    (first : Fin S → Nat) (hf : ∀ i, L.Valid (first i)) (l : List Fp) (x : Fp) :
    containsT home shard (finalT L home shard (initT first) l) x = true ↔ x ∈ l := by
  obtain ⟨r1, r2, _⟩ := run_from_empty L home shard first hf l
  rw [containsT_iff home shard _ r1 x, r2 x]

end Talia.FlatTable
