/-!
# The seen set moves to disk: the abstract protocol and its safety

This file proves, on an abstract model, that the move of the seen set to disk
(`src/explore/seen_disk.rs`) keeps every stored fingerprint and invents none, that the lookup after
the move is exact, that the confirm pass stores each new fingerprint once, that the sweep of R keeps
the set and every answer, and that the search result does not depend on the level at which the move
happens. Executable self models of the same protocol:
`tests/self/seen_move/move.tal`, `tests/self/seen_files/confirm.tal`,
`tests/self/confirm_commit/confirm_commit.tal`.

It imports nothing: no `Talia.*`, no Mathlib. Fingerprints are an arbitrary type `Fp` with decidable
equality; `partOf : Fp → Nat` is the partition of a fingerprint (`partition`, `seen_disk.rs:62`: the top 8 bits).

## What the model contains

* The RAM table before the move is a list `table` of fingerprints (`flat.rs`), looked up by
  membership (`Store.ram`).
* After the move the seen set is a `Disk`: the listed runs (a run is `(partition, fingerprints)`, as in
  `move.tal`; `files.runs[part]` in `seen_disk.rs`), R's pinned entries (stored, in no run) and R's
  cached entries (stored, already in a run).
* The move (`move`), the sweep of R (`sweep`, with any rule for the entries that R keeps), the lookup
  of a state in R and then in the runs (`check`), and the confirm pass over the candidates of a batch
  (`late`, `admit`), in the order of the candidates, one decision for each fingerprint.
* A level of an abstract breadth-first search over a successor function (`Store.level`) and the
  search of `k` levels with the move at any set of levels (`search`).

## What the model leaves out (this is what the theorems do NOT say about the Rust code)

* Byte layout, files, pages, direct I/O, errors, stops, faults, the memory limit and the rule that
  decides when to move (`move_rule`): the move is a choice that the search makes at any level; the
  theorems hold for every choice. Failures of the move (a refused sweep, a failed listing) are not
  modeled: the theorems are about the runs that succeed.
* Sorting. A run is a list, not a sorted list; the merge of the confirm pass (`decide`, with its heap)
  is replaced by one scan of the candidates in their order. The order inside a run does not appear
  in any statement.
* The filter F and the "waits" entries of R. Every lookup that misses R is a candidate; the model
  is the case where F always answers "maybe". (F answers "no" only for a fingerprint that is in no
  run; the state is then stored at once and the set that results is the same. The proof that F never
  answers a false "no" is not here.)
* Concurrency. The workers, the shard locks and the chunk joins are one sequential order of events.
  A batch is one list of candidates; the move happens between levels (a move between two chunks of a
  level is not stated).
* Discovery keys, state IDs, rows, the parent of a state, and exact mode (key bytes). A candidate is
  its fingerprint; two states with one fingerprint are one fingerprint.
* The age ranking and the cap of R. Which cached entries R keeps after a sweep is an arbitrary
  predicate `keep`; the sweep trigger is not modeled either.
* The count checks of the Rust code (count 4, count 5) are not theorems about Rust here; the
  invariant `Inv` states the property that count 5 checks (`runs_nodup`, `pinned_new`).
-/

namespace Talia.Search.SeenMove

set_option linter.unusedSectionVars false

/-! ## The decision rule for a batch -/

section Decide
variable {Fp : Type} [DecidableEq Fp]

/-- One decision of the confirm pass for one candidate `c`. `p` says that the candidate is already
stored; `acc` holds the candidates found new so far. A candidate that is stored, or that equals one
found new before it, is a duplicate and is dropped; any other is new and is appended.
Rust: `src/explore/seen_confirm_decide.rs` `decide` (the `last`/`last_seen` reuse of the decision
for an equal fingerprint, and the `decision` call for a candidate absent from all runs). -/
def newStep (p : Fp → Bool) (acc : List Fp) (c : Fp) : List Fp :=
  if p c = true ∨ c ∈ acc then acc else acc ++ [c]

/-- The new states of a batch: the candidates in order, each decided by `newStep`.
Rust: the loop of `decide` in `seen_confirm_decide.rs`; for a search in RAM, the insert of
`flat.rs` for each successor in order. -/
def newOf (p : Fp → Bool) (batch : List Fp) : List Fp :=
  batch.foldl (newStep p) []

theorem nodup_snoc {l : List Fp} {c : Fp} (h : l.Nodup) (hc : c ∉ l) : (l ++ [c]).Nodup := by
  rw [List.nodup_append]
  refine ⟨h, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
  intro a ha b hb
  have : b = c := by simpa using hb
  subst this
  intro hab
  exact hc (hab ▸ ha)

theorem foldl_newStep (p : Fp → Bool) :
    ∀ (cs acc : List Fp),
      (∀ x, x ∈ cs.foldl (newStep p) acc ↔ x ∈ acc ∨ (x ∈ cs ∧ p x = false)) ∧
      (acc.Nodup → (cs.foldl (newStep p) acc).Nodup)
  | [], acc => by simp
  | c :: cs, acc => by
    have ih := foldl_newStep p cs
    by_cases h : p c = true ∨ c ∈ acc
    · have hs : newStep p acc c = acc := by simp [newStep, h]
      obtain ⟨i1, i2⟩ := ih acc
      refine ⟨fun x => ?_, fun hn => ?_⟩
      · simp only [List.foldl_cons, hs, i1, List.mem_cons]
        constructor
        · rintro (h1 | ⟨h1, h2⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨Or.inr h1, h2⟩
        · rintro (h1 | ⟨h1 | h1, h2⟩)
          · exact Or.inl h1
          · subst h1
            rcases h with h | h
            · rw [h] at h2; cases h2
            · exact Or.inl h
          · exact Or.inr ⟨h1, h2⟩
      · simpa [hs] using i2 hn
    · have hs : newStep p acc c = acc ++ [c] := by simp [newStep, h]
      have hp : p c = false := by
        cases hpc : p c
        · rfl
        · exact absurd (Or.inl hpc) h
      have hca : c ∉ acc := fun hh => h (Or.inr hh)
      obtain ⟨i1, i2⟩ := ih (acc ++ [c])
      refine ⟨fun x => ?_, fun hn => ?_⟩
      · rw [List.foldl_cons, hs, i1]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        by_cases hx : x = c
        · subst hx; simp [hp]
        · simp [hx]
      · simpa [hs] using i2 (nodup_snoc hn hca)

/-- A fingerprint is a new state of the batch iff it is in the batch and not stored. -/
theorem mem_newOf (p : Fp → Bool) (batch : List Fp) (x : Fp) :
    x ∈ newOf p batch ↔ x ∈ batch ∧ p x = false := by
  have := (foldl_newStep p batch []).1 x
  simpa [newOf] using this

/-- Each new state appears once. -/
theorem nodup_newOf (p : Fp → Bool) (batch : List Fp) : (newOf p batch).Nodup :=
  (foldl_newStep p batch []).2 List.nodup_nil

/-- Dropping candidates that are stored before the decision changes nothing: R's lookup is only a
shortcut for a decision that the confirm pass would make anyway. -/
theorem foldl_filter (p keep : Fp → Bool) (hk : ∀ c, keep c = false → p c = true) :
    ∀ (cs acc : List Fp),
      (cs.filter keep).foldl (newStep p) acc = cs.foldl (newStep p) acc
  | [], acc => by simp
  | c :: cs, acc => by
    by_cases h : keep c = true
    · simp [h, foldl_filter p keep hk cs]
    · have hf : keep c = false := by simpa using h
      have hs : newStep p acc c = acc := by simp [newStep, hk c hf]
      simp [hf, hs, foldl_filter p keep hk cs]

theorem newOf_filter (p keep : Fp → Bool) (hk : ∀ c, keep c = false → p c = true)
    (batch : List Fp) : newOf p (batch.filter keep) = newOf p batch :=
  foldl_filter p keep hk batch []

/-- The decision depends only on the answers of `p`. -/
theorem newOf_congr {p q : Fp → Bool} (h : ∀ x, p x = q x) (batch : List Fp) :
    newOf p batch = newOf q batch := by
  have : p = q := funext h
  subst this; rfl


/-- Two decision functions that agree on the batch decide it alike. -/
theorem foldl_congr {p q : Fp → Bool} :
    ∀ (cs acc : List Fp), (∀ c ∈ cs, p c = q c) →
      cs.foldl (newStep p) acc = cs.foldl (newStep q) acc
  | [], acc, _ => rfl
  | c :: cs, acc, h => by
    have hc : p c = q c := h c (List.mem_cons_self ..)
    have : newStep p acc c = newStep q acc c := by simp [newStep, hc]
    rw [List.foldl_cons, List.foldl_cons, this]
    exact foldl_congr cs _ (fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem newOf_congr_on {p q : Fp → Bool} (batch : List Fp) (h : ∀ c ∈ batch, p c = q c) :
    newOf p batch = newOf q batch :=
  foldl_congr batch [] h

end Decide

/-! ## The seen set on disk -/

/-- The seen set after the move. `runs`: the listed runs, each `(partition, fingerprints)` (the
tal model `move.tal` `listed`; Rust `files.runs[part]`, `src/explore/seen_disk.rs`, a list of
`RunMeta` for each partition). `pinned`: the entries of R that are stored and in no run
(`recent_pinned`, `seen_disk.rs` `check_stored`). `cached`: the entries of R that a sweep kept and
that a run holds (the retained half, `flat_retain_bounded`, `seen_flat_sweep.rs`). -/
structure Disk (Fp : Type) where
  runs : List (Nat × List Fp)
  pinned : List Fp
  cached : List Fp

section DiskDefs
variable {Fp : Type} [DecidableEq Fp] (partOf : Fp → Nat)

/-- All fingerprints that the runs hold, the union of the runs. -/
def runsU (rs : List (Nat × List Fp)) : List Fp := rs.flatMap (fun r => r.2)

/-- A candidate is looked up in the runs of its own partition only.
Rust: `decide` reads the runs `runs[q]` of the partition `q` of the candidate
(`seen_confirm_decide.rs:264`, `runs: &[RunMeta]`; `partition`, `seen_disk.rs:62`). -/
def inRuns (rs : List (Nat × List Fp)) (x : Fp) : Bool :=
  rs.any (fun r => r.1 == partOf x && decide (x ∈ r.2))

theorem inRuns_iff (rs : List (Nat × List Fp)) (x : Fp) :
    inRuns partOf rs x = true ↔ ∃ r ∈ rs, r.1 = partOf x ∧ x ∈ r.2 := by
  simp [inRuns, List.any_eq_true]

theorem mem_runsU (rs : List (Nat × List Fp)) (x : Fp) :
    x ∈ runsU rs ↔ ∃ r ∈ rs, x ∈ r.2 := by
  simp [runsU, List.mem_flatMap]

/-- When every run holds only fingerprints of its own partition, the partitioned lookup finds
exactly the members of the union of the runs. -/
theorem inRuns_iff_mem (rs : List (Nat × List Fp)) (hp : ∀ r ∈ rs, ∀ x ∈ r.2, partOf x = r.1)
    (x : Fp) : inRuns partOf rs x = true ↔ x ∈ runsU rs := by
  rw [inRuns_iff, mem_runsU]
  constructor
  · rintro ⟨r, hr, _, hx⟩; exact ⟨r, hr, hx⟩
  · rintro ⟨r, hr, hx⟩; exact ⟨r, hr, (hp r hr x hx).symm, hx⟩

theorem runsU_append (a b : List (Nat × List Fp)) : runsU (a ++ b) = runsU a ++ runsU b := by
  simp [runsU, List.flatMap_append]

/-- The sweep of a table into runs: one run for each non-empty partition `q < P`, in partition
order (empty runs are not written). Rust: `write_flat_runs`, `src/explore/seen_flat_sweep.rs:271`
(called by `publish_flat`, line 197); `list_runs`, `src/explore/seen_recent.rs:225`, lists them. -/
def sweepRuns : Nat → List Fp → List (Nat × List Fp)
  | 0, _ => []
  | q + 1, t =>
    sweepRuns q t ++
      (if (t.filter (fun x => partOf x == q)).isEmpty then []
       else [(q, t.filter (fun x => partOf x == q))])

theorem sweepRuns_lt (t : List Fp) :
    ∀ (P : Nat), ∀ r ∈ sweepRuns partOf P t, r.1 < P
  | 0, r, hr => by simp [sweepRuns] at hr
  | q + 1, r, hr => by
    simp only [sweepRuns, List.mem_append] at hr
    rcases hr with hr | hr
    · exact Nat.lt_succ_of_lt (sweepRuns_lt t q r hr)
    · split at hr
      · simp at hr
      · simp at hr; subst hr; exact Nat.lt_succ_self _

theorem sweepRuns_part (t : List Fp) :
    ∀ (P : Nat), ∀ r ∈ sweepRuns partOf P t, ∀ x ∈ r.2, partOf x = r.1
  | 0, r, hr => by simp [sweepRuns] at hr
  | q + 1, r, hr => by
    simp only [sweepRuns, List.mem_append] at hr
    rcases hr with hr | hr
    · exact sweepRuns_part t q r hr
    · split at hr
      · simp at hr
      · simp at hr; subst hr
        intro x hx
        simp at hx
        exact hx.2

/-- The runs of a sweep hold exactly the table members whose partition is below `P`. -/
theorem mem_sweepRuns (t : List Fp) :
    ∀ (P : Nat) (x : Fp), x ∈ runsU (sweepRuns partOf P t) ↔ x ∈ t ∧ partOf x < P
  | 0, x => by simp [runsU, sweepRuns]
  | q + 1, x => by
    have ih := mem_sweepRuns t q x
    rw [sweepRuns, runsU_append, List.mem_append, ih]
    split
    · rename_i he
      have hnil : t.filter (fun x => partOf x == q) = [] := by simpa using he
      have hx : ¬ (x ∈ t ∧ partOf x = q) := by
        rintro ⟨h1, h2⟩
        have : x ∈ t.filter (fun x => partOf x == q) := by simp [h1, h2]
        rw [hnil] at this; simp at this
      simp only [runsU, List.flatMap_nil, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      · rintro ⟨h1, h2⟩
        have : partOf x < q ∨ partOf x = q := by omega
        rcases this with h | h
        · exact ⟨h1, h⟩
        · exact absurd ⟨h1, h⟩ hx
    · simp only [runsU, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_filter,
        beq_iff_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, Nat.lt_succ_of_lt h2⟩
        · exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        have : partOf x < q ∨ partOf x = q := by omega
        rcases this with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, h⟩

theorem nodup_sweepRuns (t : List Fp) (ht : t.Nodup) :
    ∀ (P : Nat), (runsU (sweepRuns partOf P t)).Nodup
  | 0 => by simp [runsU, sweepRuns]
  | q + 1 => by
    rw [sweepRuns, runsU_append]
    have ih := nodup_sweepRuns t ht q
    split
    · simpa [runsU] using ih
    · simp only [runsU, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.nodup_append]
      refine ⟨by simpa [runsU] using ih, ht.filter _, ?_⟩
      intro a ha b hb hab
      subst hab
      have h1 := (mem_sweepRuns partOf t q a).1 ha
      simp [List.mem_filter] at hb
      omega


variable (P : Nat)

/-- R holds the state: pinned or cached. Rust: `recent_holds`, `src/explore/seen_disk.rs:494`
(`flat_recent_holds`; in exact mode `recent_holds_key`). -/
def held (d : Disk Fp) (x : Fp) : Bool := decide (x ∈ d.pinned) || decide (x ∈ d.cached)

/-- The stored states after the move: the entries of the runs and the pinned entries of R. This is
the set that count 5 compares with the number of stored states: `check_stored`,
`src/explore/seen_disk.rs:469`. -/
def stored (d : Disk Fp) (x : Fp) : Bool := decide (x ∈ d.pinned) || inRuns partOf d.runs x

/-- The lookup after the move: R first, then the confirm against the runs. A `true` answer is "seen"
(a hit in R, or a candidate that the confirm pass finds in a run). Rust: the worker lookup
(`recent_holds`, `seen_disk.rs:494`) and `decide` (`seen_confirm_decide.rs:264`). -/
def check (d : Disk Fp) (x : Fp) : Bool := held d x || inRuns partOf d.runs x

/-- The confirm pass for a batch of candidates: the candidates that R does not hold are written
(`join_candidates`, `src/explore/seen_candidates.rs:170`), and the pass keeps the ones that no run
holds, one for each fingerprint (`decide`, `seen_confirm_decide.rs:264`; the late states,
`phase_b`, `src/explore/seen_late.rs:96`). The result is the list of the late states in order. -/
def late (d : Disk Fp) (batch : List Fp) : List Fp :=
  newOf (inRuns partOf d.runs) (batch.filter (fun c => !held d c))

/-- Phase B stores the late states: R takes each pinned (`recent_insert`, `seen_disk.rs:503`;
`store_late`, `src/explore/seen_late.rs:331`). -/
def admit (d : Disk Fp) (batch : List Fp) : Disk Fp :=
  { d with pinned := d.pinned ++ late partOf d batch }

/-- The sweep of R into runs, with R keeping the entries that `keep` selects among its entries
(the retained half; `keep` = the age ranking and the cap, here arbitrary). `keep := fun _ => false`
is the release of an uncached sweep. Rust: `publish_sweep`/`publish_flat`,
`src/explore/seen_recent.rs:185`, `seen_flat_sweep.rs:197`; `sweep_if_full`,
`seen_recent.rs:339`. -/
def sweep (keep : Fp → Bool) (d : Disk Fp) : Disk Fp :=
  { runs := d.runs ++ sweepRuns partOf P d.pinned
    pinned := []
    cached := (d.pinned ++ d.cached).filter keep }

/-- The move: the whole RAM table is swept into runs and R is released (empty).
Rust: `move_seen_with`, `src/explore/seen_disk.rs:301`; the flat sweep with `Phase::Move`
(`publish_flat`, `seen_flat_sweep.rs:197`, count 5 at line 226 requires that every state of the
table is a pin). -/
def move (table : List Fp) : Disk Fp :=
  { runs := sweepRuns partOf P table, pinned := [], cached := [] }

/-- The safety invariant of the seen set on disk.
* `part_ok`: a run holds only fingerprints of its partition (`runs_are_sorted_and_partitioned` in
  `move.tal`, without the sort);
* `cached_in_runs`: a cached entry is in a run (`no_lost_rows`: `cached - stored_in(listed) == {}`);
* `pinned_nodup`, `pinned_new`: a pinned entry is in R once and in no run;
* `runs_nodup`: no fingerprint is in the runs twice (`stored_once` in `move.tal`).
Together with the last two, `(runsU runs ++ pinned)` has no repetition: the fact that count 5
checks. -/
structure Inv (d : Disk Fp) : Prop where
  part_ok : ∀ r ∈ d.runs, ∀ x ∈ r.2, partOf x = r.1
  cached_in_runs : ∀ x ∈ d.cached, inRuns partOf d.runs x = true
  pinned_nodup : d.pinned.Nodup
  pinned_new : ∀ x ∈ d.pinned, inRuns partOf d.runs x = false
  runs_nodup : (runsU d.runs).Nodup

variable {partOf P}

theorem inv_stored_once {d : Disk Fp} (h : Inv partOf d) : (runsU d.runs ++ d.pinned).Nodup := by
  rw [List.nodup_append]
  refine ⟨h.runs_nodup, h.pinned_nodup, ?_⟩
  intro a ha b hb hab
  subst hab
  have h1 := (inRuns_iff_mem partOf d.runs h.part_ok a).2 ha
  rw [h.pinned_new a hb] at h1
  cases h1

/-- Under the invariant, R's lookup followed by the confirm gives the same answer as membership in
the stored set. -/
theorem check_eq_stored {d : Disk Fp} (h : Inv partOf d) (x : Fp) :
    check partOf d x = stored partOf d x := by
  have hc := h.cached_in_runs x
  cases hp : decide (x ∈ d.pinned) <;> cases hq : decide (x ∈ d.cached) <;>
    cases hr : inRuns partOf d.runs x <;>
    simp_all [check, stored, held]

/-! ### Statement 1: the move keeps the set -/

/-- The move changes nothing about which fingerprints are stored: the union of the runs and R after
the move holds exactly the fingerprints of the table before the move, none lost and none
invented. (`hP`: every partition number is below `P`, the 256 partitions, `PARTITIONS`, `seen_disk.rs:60`.) -/
theorem move_union (hP : ∀ x, partOf x < P) (table : List Fp) (x : Fp) :
    x ∈ runsU (move partOf P table).runs ∨ x ∈ (move partOf P table).pinned ↔ x ∈ table := by
  simp [move, mem_sweepRuns, hP]

theorem move_stored (hP : ∀ x, partOf x < P) (table : List Fp) (x : Fp) :
    stored partOf (move partOf P table) x = true ↔ x ∈ table := by
  have h := inRuns_iff_mem partOf (sweepRuns partOf P table) (sweepRuns_part partOf table P) x
  simp [stored, move, h, mem_sweepRuns, hP]

theorem move_inv {table : List Fp} (ht : table.Nodup) :
    Inv partOf (move partOf P table) where
  part_ok := sweepRuns_part partOf table P
  cached_in_runs := by simp [move]
  pinned_nodup := List.nodup_nil
  pinned_new := by simp [move]
  runs_nodup := nodup_sweepRuns partOf table ht P

/-! ### Statement 3: the confirm pass stores each new fingerprint once -/

theorem held_stored {d : Disk Fp} (h : Inv partOf d) (c : Fp) (hc : held d c = true) :
    stored partOf d c = true := by
  rw [← check_eq_stored h]
  simp [check, hc]

/-- The late states are the batch members that are not stored. -/
theorem late_eq {d : Disk Fp} (h : Inv partOf d) (batch : List Fp) :
    late partOf d batch = newOf (stored partOf d) batch := by
  unfold late
  rw [← newOf_filter (stored partOf d) (fun c => !held d c)
    (fun c hc => held_stored h c (by simpa using hc)) batch]
  refine newOf_congr_on _ (fun c hc => ?_)
  have hh : held d c = false := by simpa using (List.mem_filter.1 hc).2
  have : decide (c ∈ d.pinned) = false := by
    cases hq : decide (c ∈ d.pinned)
    · rfl
    · simp_all [held]
  simp [stored, this]

theorem mem_late {d : Disk Fp} (h : Inv partOf d) (batch : List Fp) (x : Fp) :
    x ∈ late partOf d batch ↔ x ∈ batch ∧ stored partOf d x = false := by
  rw [late_eq h, mem_newOf]

/-- Each late state is stored once, even when the batch holds it many times. -/
theorem nodup_late (d : Disk Fp) (batch : List Fp) : (late partOf d batch).Nodup :=
  nodup_newOf _ _

theorem admit_inv {d : Disk Fp} (h : Inv partOf d) (batch : List Fp) :
    Inv partOf (admit partOf d batch) where
  part_ok := h.part_ok
  cached_in_runs := h.cached_in_runs
  pinned_nodup := by
    show (d.pinned ++ late partOf d batch).Nodup
    rw [List.nodup_append]
    refine ⟨h.pinned_nodup, nodup_late d batch, ?_⟩
    intro a ha b hb hab
    subst hab
    have := ((mem_late h batch a).1 hb).2
    simp [stored, ha] at this
  pinned_new := by
    intro x hx
    have hx' : x ∈ d.pinned ∨ x ∈ late partOf d batch := List.mem_append.1 hx
    rcases hx' with hx' | hx'
    · exact h.pinned_new x hx'
    · have := ((mem_late h batch x).1 hx').2
      show inRuns partOf d.runs x = false
      simp [stored] at this
      exact this.2
  runs_nodup := h.runs_nodup

/-- The confirm pass: the stored set after a batch is the old set with the batch, and the states that
were stored are those of the batch that were not stored before, each once (`nodup_late`,
`mem_late`, and the invariant `pinned_nodup`/`pinned_new` of the result). -/
theorem admit_stored {d : Disk Fp} (h : Inv partOf d) (batch : List Fp) (x : Fp) :
    stored partOf (admit partOf d batch) x = true ↔ stored partOf d x = true ∨ x ∈ batch := by
  have hm : x ∈ late partOf d batch ↔
      x ∈ batch ∧ ¬(x ∈ d.pinned ∨ inRuns partOf d.runs x = true) := by
    rw [mem_late h]; simp [stored]
  have e : stored partOf (admit partOf d batch) x = true ↔
      (x ∈ d.pinned ∨ x ∈ late partOf d batch) ∨ inRuns partOf d.runs x = true := by
    simp [stored, admit]
  have e2 : stored partOf d x = true ↔ x ∈ d.pinned ∨ inRuns partOf d.runs x = true := by
    simp [stored]
  rw [e, e2, hm]
  by_cases hA : x ∈ d.pinned <;> by_cases hB : inRuns partOf d.runs x = true <;>
    by_cases hC : x ∈ batch <;> simp [hA, hB, hC]


/-! ### Statement 4: the sweep of R keeps the set and every answer -/

theorem sweep_inv (hP : ∀ x, partOf x < P) (keep : Fp → Bool) {d : Disk Fp} (h : Inv partOf d) :
    Inv partOf (sweep partOf P keep d) := by
  have hnew : ∀ x, x ∈ runsU (sweepRuns partOf P d.pinned) ↔ x ∈ d.pinned := by
    intro x; rw [mem_sweepRuns]; simp [hP]
  have hpart : ∀ r ∈ d.runs ++ sweepRuns partOf P d.pinned, ∀ x ∈ r.2, partOf x = r.1 := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h.part_ok r hr
    · exact sweepRuns_part partOf d.pinned P r hr
  have hmem : ∀ x, inRuns partOf (d.runs ++ sweepRuns partOf P d.pinned) x = true ↔
      inRuns partOf d.runs x = true ∨ x ∈ d.pinned := by
    intro x
    rw [inRuns_iff_mem partOf _ hpart, runsU_append, List.mem_append, hnew,
      ← inRuns_iff_mem partOf _ h.part_ok]
  refine ⟨hpart, ?_, List.nodup_nil, by simp [sweep], ?_⟩
  · intro x hx
    have hx' := (List.mem_filter.1 hx).1
    show inRuns partOf (d.runs ++ sweepRuns partOf P d.pinned) x = true
    rw [hmem]
    rcases List.mem_append.1 hx' with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (h.cached_in_runs x h1)
  · show (runsU (d.runs ++ sweepRuns partOf P d.pinned)).Nodup
    rw [runsU_append, List.nodup_append]
    refine ⟨h.runs_nodup, nodup_sweepRuns partOf d.pinned h.pinned_nodup P, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := (inRuns_iff_mem partOf d.runs h.part_ok a).2 ha
    rw [h.pinned_new a ((hnew a).1 hb)] at h1
    cases h1

/-- The sweep of R does not change the set of the stored states (the union of the runs and R). -/
theorem sweep_stored (hP : ∀ x, partOf x < P) (keep : Fp → Bool) {d : Disk Fp} (h : Inv partOf d)
    (x : Fp) : stored partOf (sweep partOf P keep d) x = stored partOf d x := by
  have hnew : ∀ x, x ∈ runsU (sweepRuns partOf P d.pinned) ↔ x ∈ d.pinned := by
    intro x; rw [mem_sweepRuns]; simp [hP]
  have hpart : ∀ r ∈ d.runs ++ sweepRuns partOf P d.pinned, ∀ x ∈ r.2, partOf x = r.1 := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h.part_ok r hr
    · exact sweepRuns_part partOf d.pinned P r hr
  have hmem : inRuns partOf (d.runs ++ sweepRuns partOf P d.pinned) x = true ↔
      inRuns partOf d.runs x = true ∨ x ∈ d.pinned := by
    rw [inRuns_iff_mem partOf _ hpart, runsU_append, List.mem_append, hnew,
      ← inRuns_iff_mem partOf _ h.part_ok]
  apply Bool.eq_iff_iff.2
  simp only [stored, sweep, Bool.or_eq_true, decide_eq_true_iff, List.not_mem_nil, false_or, hmem]
  exact Or.comm

/-- The lookup answer of R and the runs together is the same before and after the sweep: R forgets
entries, and the runs hold them. -/
theorem sweep_check (hP : ∀ x, partOf x < P) (keep : Fp → Bool) {d : Disk Fp} (h : Inv partOf d)
    (x : Fp) : check partOf (sweep partOf P keep d) x = check partOf d x := by
  rw [check_eq_stored (sweep_inv hP keep h), check_eq_stored h, sweep_stored hP keep h]

/-! ### Statement 2: the lookup after the move is exact -/

/-- An event after the move: a batch of candidates goes through R and the confirm pass
(`join_candidates`, `seen_level_end`, `phase_b`), or R is swept (`sweep_if_full`). -/
inductive Op (Fp : Type) where
  | batch (batch : List Fp)
  | sweepR (keep : Fp → Bool)

/-- Rust: `seen_join` (`src/explore/seen_disk.rs:382`) and `seen_level_end` (`:425`). -/
def Op.apply (P : Nat) (partOf : Fp → Nat) : Op Fp → Disk Fp → Disk Fp
  | .batch b, d => admit partOf d b
  | .sweepR keep, d => sweep partOf P keep d

def applyOps (P : Nat) (partOf : Fp → Nat) (ops : List (Op Fp)) (d : Disk Fp) : Disk Fp :=
  ops.foldl (fun d o => o.apply P partOf d) d

/-- The fingerprints that the events offer to the seen set. -/
def Op.added : Op Fp → List Fp
  | .batch b => b
  | .sweepR _ => []

def addedOps (ops : List (Op Fp)) : List Fp := ops.flatMap Op.added

theorem applyOps_inv_stored (hP : ∀ x, partOf x < P) :
    ∀ (ops : List (Op Fp)) (d : Disk Fp), Inv partOf d →
      Inv partOf (applyOps P partOf ops d) ∧
      ∀ x, stored partOf (applyOps P partOf ops d) x = true ↔
        stored partOf d x = true ∨ x ∈ addedOps ops
  | [], d, h => by simp [applyOps, addedOps]; exact h
  | o :: ops, d, h => by
    have key : Inv partOf (o.apply P partOf d) ∧
        ∀ x, stored partOf (o.apply P partOf d) x = true ↔
          stored partOf d x = true ∨ x ∈ o.added := by
      cases o with
      | batch b => exact ⟨admit_inv h b, fun x => by simpa [Op.apply, Op.added] using admit_stored h b x⟩
      | sweepR k =>
        refine ⟨sweep_inv hP k h, fun x => ?_⟩
        simp [Op.apply, Op.added, sweep_stored hP k h x]
    obtain ⟨i2, s2⟩ := applyOps_inv_stored hP ops _ key.1
    have e : applyOps P partOf (o :: ops) d = applyOps P partOf ops (o.apply P partOf d) := rfl
    rw [e]
    refine ⟨i2, fun x => ?_⟩
    rw [s2 x, key.2 x]
    simp only [addedOps, List.flatMap_cons, List.mem_append]
    exact or_assoc

theorem inv_applyOps (hP : ∀ x, partOf x < P) (ops : List (Op Fp)) {d : Disk Fp} (h : Inv partOf d) :
    Inv partOf (applyOps P partOf ops d) := (applyOps_inv_stored hP ops d h).1

theorem stored_applyOps (hP : ∀ x, partOf x < P) (ops : List (Op Fp)) {d : Disk Fp}
    (h : Inv partOf d) (x : Fp) :
    stored partOf (applyOps P partOf ops d) x = true ↔ stored partOf d x = true ∨ x ∈ addedOps ops :=
  (applyOps_inv_stored hP ops d h).2 x

/-- After the move, after any events: the lookup (R, then the confirm against the runs) says "seen"
exactly when the fingerprint was in the table before the move or was offered to the seen set
since. -/
theorem check_after_move (hP : ∀ x, partOf x < P) {table : List Fp} (ht : table.Nodup)
    (ops : List (Op Fp)) (x : Fp) :
    check partOf (applyOps P partOf ops (move partOf P table)) x = true ↔
      x ∈ table ∨ x ∈ addedOps ops := by
  have hi := inv_applyOps hP ops (move_inv (partOf := partOf) (P := P) ht)
  rw [check_eq_stored hi, stored_applyOps hP ops (move_inv ht), move_stored hP]

/-- Stored once: after the move and any events, no fingerprint is in the runs and R twice
(the property that count 5 checks). -/
theorem stored_once_after_move (hP : ∀ x, partOf x < P) {table : List Fp} (ht : table.Nodup)
    (ops : List (Op Fp)) :
    (runsU (applyOps P partOf ops (move partOf P table)).runs ++
      (applyOps P partOf ops (move partOf P table)).pinned).Nodup :=
  inv_stored_once (inv_applyOps hP ops (move_inv ht))

/-! ### Statement 5: the result does not depend on when the move happens -/

/-- The seen set of the search: in RAM, or after the move. -/
inductive Store (Fp : Type) where
  | ram (table : List Fp)
  | disk (d : Disk Fp)

variable (partOf P)

namespace Store

/-- Is the fingerprint stored? In RAM: in the table (`flat.rs`); after the move: `stored`. -/
def storedB : Store Fp → Fp → Bool
  | .ram t, x => decide (x ∈ t)
  | .disk d, x => stored partOf d x

/-- The new states of a batch, in order, each once: the RAM insert of each successor in turn
(`flat.rs`), or the confirm pass and phase B (`late`). -/
def news : Store Fp → List Fp → List Fp
  | .ram t, b => newOf (fun x => decide (x ∈ t)) b
  | .disk d, b => late partOf d b

/-- The store after the batch: the table takes the new states; the disk path stores the late
states (`admit`). -/
def admitB : Store Fp → List Fp → Store Fp
  | .ram t, b => .ram (t ++ newOf (fun x => decide (x ∈ t)) b)
  | .disk d, b => .disk (admit partOf d b)

/-- The move at a join: a table moves; a store on disk stays (`enter_candidate_mode`,
`seen_disk.rs:290`, does nothing when the seen set has moved). -/
def moved : Store Fp → Store Fp
  | .ram t => .disk (move partOf P t)
  | .disk d => .disk d

/-- The invariant of each side: a table has no repetition (a fingerprint is stored once). -/
def Valid : Store Fp → Prop
  | .ram t => t.Nodup
  | .disk d => Inv partOf d

variable {partOf P}

theorem moved_valid {s : Store Fp} (h : Valid partOf s) :
    Valid partOf (moved partOf P s) := by
  cases s with
  | ram t => exact move_inv h
  | disk d => exact h

theorem moved_stored (hP : ∀ x, partOf x < P) (s : Store Fp) (x : Fp) :
    storedB partOf (moved partOf P s) x = storedB partOf s x := by
  cases s with
  | ram t =>
    apply Bool.eq_iff_iff.2
    simp [moved, storedB, move_stored hP]
  | disk d => rfl

theorem news_eq {s : Store Fp} (h : Valid partOf s) (b : List Fp) :
    news partOf s b = newOf (storedB partOf s) b := by
  cases s with
  | ram t => rfl
  | disk d => exact late_eq h b

theorem admitB_valid {s : Store Fp} (h : Valid partOf s) (b : List Fp) :
    Valid partOf (admitB partOf s b) := by
  cases s with
  | ram t =>
    show (t ++ newOf (fun x => decide (x ∈ t)) b).Nodup
    rw [List.nodup_append]
    refine ⟨h, nodup_newOf _ _, ?_⟩
    intro a ha c hc hac
    subst hac
    have := ((mem_newOf _ b a).1 hc).2
    simp_all
  | disk d => exact admit_inv h b

theorem admitB_stored {s : Store Fp} (h : Valid partOf s) (b : List Fp) (x : Fp) :
    storedB partOf (admitB partOf s b) x = true ↔ storedB partOf s x = true ∨ x ∈ b := by
  cases s with
  | ram t =>
    simp only [admitB, storedB, decide_eq_true_iff, List.mem_append, mem_newOf]
    by_cases hx : x ∈ t <;> by_cases hb : x ∈ b <;> simp [hx, hb]
  | disk d => exact admit_stored h b x

end Store

/-- One level of the search: every successor of the frontier is a candidate (in frontier order);
the new states form the next frontier and are stored. -/
def level (succ : Fp → List Fp) (s : Store Fp) (front : List Fp) : Store Fp × List Fp :=
  let batch := front.flatMap succ
  (s.admitB partOf batch, s.news partOf batch)

/-- The search of `k` levels from the level number `i`. `mv i` says that the seen set moves to disk
before level `i` (the rule `move_rule` is not modeled: any choice is allowed, so the theorem covers
every rule). -/
def search (succ : Fp → List Fp) (mv : Nat → Bool) : Nat → Nat → Store Fp → List Fp →
    Store Fp × List Fp
  | _, 0, s, f => (s, f)
  | i, k + 1, s, f =>
    let s0 := if mv i then s.moved partOf P else s
    let r := level partOf succ s0 f
    search succ mv (i + 1) k r.1 r.2

variable {partOf P}

/-- The search result does not depend on when the move happens (or whether it happens): with the
move at any set of levels `mv`, or at none, from two seen sets that store the same fingerprints, the
frontier of every level is the same list and the seen set after `k` levels holds the same
fingerprints. -/
theorem search_indep (hP : ∀ x, partOf x < P) (succ : Fp → List Fp) (mv mv' : Nat → Bool) :
    ∀ (k i : Nat) (s s' : Store Fp) (f : List Fp),
      Store.Valid partOf s → Store.Valid partOf s' →
      (∀ x, s.storedB partOf x = s'.storedB partOf x) →
      (search partOf P succ mv i k s f).2 = (search partOf P succ mv' i k s' f).2 ∧
      (∀ x, (search partOf P succ mv i k s f).1.storedB partOf x =
            (search partOf P succ mv' i k s' f).1.storedB partOf x) ∧
      Store.Valid partOf (search partOf P succ mv i k s f).1 ∧
      Store.Valid partOf (search partOf P succ mv' i k s' f).1
  | 0, i, s, s', f, hv, hv', he => ⟨rfl, he, hv, hv'⟩
  | k + 1, i, s, s', f, hv, hv', he => by
    obtain ⟨s0, hs0⟩ : ∃ s0, s0 = (if mv i then s.moved partOf P else s) := ⟨_, rfl⟩
    obtain ⟨s0', hs0'⟩ : ∃ s0', s0' = (if mv' i then s'.moved partOf P else s') := ⟨_, rfl⟩
    have v0 : Store.Valid partOf s0 := by
      rw [hs0]; split
      · exact Store.moved_valid hv
      · exact hv
    have v0' : Store.Valid partOf s0' := by
      rw [hs0']; split
      · exact Store.moved_valid hv'
      · exact hv'
    have e0 : ∀ x, s0.storedB partOf x = s0'.storedB partOf x := by
      intro x
      have a : s0.storedB partOf x = s.storedB partOf x := by
        rw [hs0]; split
        · exact Store.moved_stored hP s x
        · rfl
      have b : s0'.storedB partOf x = s'.storedB partOf x := by
        rw [hs0']; split
        · exact Store.moved_stored hP s' x
        · rfl
      rw [a, b, he x]
    have hn : s0.news partOf (f.flatMap succ) = s0'.news partOf (f.flatMap succ) := by
      rw [Store.news_eq v0, Store.news_eq v0']
      exact newOf_congr e0 _
    have e1 : ∀ x, (s0.admitB partOf (f.flatMap succ)).storedB partOf x =
        (s0'.admitB partOf (f.flatMap succ)).storedB partOf x := by
      intro x
      apply Bool.eq_iff_iff.2
      rw [Store.admitB_stored v0, Store.admitB_stored v0', e0 x]
    have := search_indep hP succ mv mv' k (i + 1) (s0.admitB partOf (f.flatMap succ))
      (s0'.admitB partOf (f.flatMap succ)) (s0.news partOf (f.flatMap succ))
      (Store.admitB_valid v0 _) (Store.admitB_valid v0' _) e1
    have unf : search partOf P succ mv i (k + 1) s f =
        search partOf P succ mv (i + 1) k (level partOf succ s0 f).1 (level partOf succ s0 f).2 := by
      rw [hs0]; rfl
    have unf' : search partOf P succ mv' i (k + 1) s' f =
        search partOf P succ mv' (i + 1) k (level partOf succ s0' f).1
          (level partOf succ s0' f).2 := by
      rw [hs0']; rfl
    rw [unf, unf']
    have hl : (level partOf succ s0' f).2 = (level partOf succ s0 f).2 := hn.symm
    rw [hl]
    exact this

/-- The search with no move at all, and the search with the move at level `j` give the same
frontiers and the same seen set, from a table. -/
theorem move_at_level_indep (hP : ∀ x, partOf x < P) (succ : Fp → List Fp) (j k : Nat)
    {table : List Fp} (ht : table.Nodup) (f : List Fp) :
    (search partOf P succ (fun i => decide (i = j)) 0 k (.ram table) f).2 =
      (search partOf P succ (fun _ => false) 0 k (.ram table) f).2 ∧
    ∀ x, (search partOf P succ (fun i => decide (i = j)) 0 k (.ram table) f).1.storedB partOf x =
      (search partOf P succ (fun _ => false) 0 k (.ram table) f).1.storedB partOf x := by
  have := search_indep hP succ (fun i => decide (i = j)) (fun _ => false) k 0 (.ram table)
    (.ram table) f ht ht (fun _ => rfl)
  exact ⟨this.1, this.2.1⟩

end DiskDefs

/-! ## Item A: the filter F

The filter is modeled as in `proofs/Talia/Search/SlotBloom.lean` (`Filter`, `setBit`, `insert`,
`query`, `no_false_no`; the definitions are restated here, over `Nat` positions): `insert` sets
every position of `bits x` in block `blk x`, and `query` is "maybe" when every position is set.
`bits` and `blk` are arbitrary functions (`Hasher`), so a bad hash changes only the false "maybe"
rate, never an answer. -/

section Filter
variable {Fp : Type} [DecidableEq Fp]

/-- The two hash functions of the filter: the block of a fingerprint and its bit positions
(`seen_filter.rs`: `slot`, `Block::insert`, `Block::maybe_contains`). -/
structure Hasher (Fp : Type) where
  blk : Fp → Nat
  bits : Fp → List Nat

/-- A filter: block number and position to a flag. -/
abbrev Filter := Nat → Nat → Bool

def setBit (f : Filter) (j p : Nat) : Filter :=
  fun a b => if a = j ∧ b = p then true else f a b

/-- `Block::insert` (`src/explore/seen_filter.rs`, used at :380 `insert_run`). -/
def finsert (hs : Hasher Fp) (f : Filter) (x : Fp) : Filter :=
  (hs.bits x).foldl (fun g p => setBit g (hs.blk x) p) f

/-- `Block::maybe_contains`: "maybe" (true) when every position is set. Used in
`Covered::query` (`seen_filter.rs:130`) and `ChunkFilter::excludes` (`seen_filter.rs:164`). -/
def fquery (hs : Hasher Fp) (f : Filter) (x : Fp) : Bool :=
  (hs.bits x).all (fun p => f (hs.blk x) p)

def finsertAll (hs : Hasher Fp) (f : Filter) (L : List Fp) : Filter := L.foldl (finsert hs) f

theorem foldl_setBit_mono (j a b : Nat) :
    ∀ (ps : List Nat) (f : Filter), f a b = true →
      (ps.foldl (fun g p => setBit g j p) f) a b = true
  | [], f, h => h
  | q :: ps, f, h => by
    apply foldl_setBit_mono j a b ps
    simp [setBit, h]

theorem foldl_setBit_set (j p : Nat) :
    ∀ (ps : List Nat) (f : Filter), p ∈ ps →
      (ps.foldl (fun g p => setBit g j p) f) j p = true
  | [], f, h => by simp at h
  | q :: ps, f, h => by
    simp only [List.foldl_cons]
    by_cases hq : p = q
    · subst hq
      exact foldl_setBit_mono j j p ps _ (by simp [setBit])
    · exact foldl_setBit_set j p ps _ (by simpa [hq] using h)

theorem finsert_mono (hs : Hasher Fp) (f : Filter) (x y : Fp) (h : fquery hs f y = true) :
    fquery hs (finsert hs f x) y = true := by
  simp only [fquery, List.all_eq_true] at h ⊢
  intro p hp
  exact foldl_setBit_mono _ _ _ _ _ (h p hp)

theorem fquery_finsert_self (hs : Hasher Fp) (f : Filter) (x : Fp) :
    fquery hs (finsert hs f x) x = true := by
  simp only [fquery, List.all_eq_true]
  intro p hp
  exact foldl_setBit_set _ _ _ _ hp

theorem finsertAll_mono (hs : Hasher Fp) (y : Fp) :
    ∀ (L : List Fp) (f : Filter), fquery hs f y = true → fquery hs (finsertAll hs f L) y = true
  | [], _, h => h
  | c :: L, f, h => finsertAll_mono hs y L _ (finsert_mono hs f c y h)

/-- No false "no" (SlotBloom `no_false_no`): after any sequence of inserts, the query answers
"maybe" for every inserted fingerprint, whatever the earlier contents. -/
theorem no_false_no (hs : Hasher Fp) (x : Fp) :
    ∀ (L : List Fp) (f : Filter), x ∈ L → fquery hs (finsertAll hs f L) x = true
  | [], f, h => by simp at h
  | c :: L, f, h => by
    by_cases hc : x = c
    · subst hc
      exact finsertAll_mono hs x L _ (fquery_finsert_self hs f x)
    · exact no_false_no hs x L _ (by simpa [hc] using h)

end Filter

section FilterDisk
variable {Fp : Type} [DecidableEq Fp] (partOf : Fp → Nat) (P : Nat) (hs : Hasher Fp)

/-- The seen set on disk together with its filter: the filter's bits `f` and the sealed catalog
`seals` (the runs that the filter has seen, `Catalog.seals`, `seen_filter.rs:100-110`). -/
structure FDisk (Fp : Type) where
  d : Disk Fp
  f : Filter
  seals : List (Nat × List Fp)

/-- The runs of one partition, in order. -/
def partRuns (rs : List (Nat × List Fp)) (q : Nat) : List (Nat × List Fp) :=
  rs.filter (fun r => r.1 == q)

/-- A partition is covered when the sealed runs of that partition are the runs now listed
(`SeenFilter::cover`, `src/explore/seen_filter.rs:257`: same count, each seal `covers` its run;
`ChunkFilter::new`, `seen_filter.rs:152`, fills `covered` for each partition). -/
def covered (st : FDisk Fp) (q : Nat) : Bool :=
  decide (partRuns st.seals q = partRuns st.d.runs q)

/-- The filter's "No": the partition is covered and the query says "not there"
(`ChunkFilter::excludes`, `src/explore/seen_filter.rs:164`). -/
def excl (st : FDisk Fp) (x : Fp) : Bool :=
  covered st (partOf x) && !fquery hs st.f x

/-- The invariant of the filter: every fingerprint of every sealed run was inserted. -/
structure FOk (st : FDisk Fp) : Prop where
  sealed : ∀ r ∈ st.seals, ∀ x ∈ r.2, fquery hs st.f x = true

/-- A "No" is exact where it is given: a covered partition's runs were all inserted, so the
fingerprint is in no run. -/
theorem excl_not_in_runs {st : FDisk Fp} (h : FOk hs st) {x : Fp}
    (hx : excl partOf hs st x = true) : inRuns partOf st.d.runs x = false := by
  cases hr : inRuns partOf st.d.runs x
  · rfl
  · exfalso
    obtain ⟨r, hr1, hr2, hr3⟩ := (inRuns_iff partOf _ _).1 hr
    simp only [excl, covered, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx
    obtain ⟨hc, hq⟩ := hx
    have hm : r ∈ partRuns st.d.runs (partOf x) := by
      simp [partRuns, hr1, hr2]
    rw [← hc] at hm
    have hm' : r ∈ st.seals := (List.mem_filter.1 hm).1
    have := h.sealed r hm' x hr3
    rw [hq] at this
    cases this

/-- The refresh of the filter before a confirmation: the runs that the catalog does not hold are
inserted, and the catalog becomes the current runs (`SeenFilter::advance`, `seen_filter.rs:225`,
`extend` :316-350, `insert_run` :354). The first build (`build`, :185) is `advance` from an empty
filter and catalog. Old bits stay ("Old bits can only add Maybes"). -/
def advance (st : FDisk Fp) : FDisk Fp :=
  { st with
    f := finsertAll hs st.f (runsU (st.d.runs.filter (fun r => !decide (r ∈ st.seals))))
    seals := st.d.runs }

theorem advance_ok {st : FDisk Fp} (h : FOk hs st) : FOk hs (advance hs st) := by
  refine ⟨fun r hr x hx => ?_⟩
  by_cases hm : r ∈ st.seals
  · exact finsertAll_mono hs x _ _ (h.sealed r hm x hx)
  · apply no_false_no
    rw [mem_runsU]
    exact ⟨r, List.mem_filter.2 ⟨hr, by simp [hm]⟩, hx⟩

/-- The three outcomes of a lookup after the move: R holds it (seen); R does not and the filter says
"No" (a new state, no run is read); or a candidate (the confirm pass reads the runs).
Rust: `disk_claim`, `src/explore/worker_successor.rs:279-296` (`Claim::GuessNo`, `Claim::Seen`,
`Claim::Guess`). -/
inductive Verdict | seen | newNo | cand
  deriving DecidableEq

def verdict (st : FDisk Fp) (x : Fp) : Verdict :=
  if held st.d x = true then .seen else if excl partOf hs st x = true then .newNo else .cand

/-- The answer of the real lookup: R, then F, and only on "maybe" the runs. -/
def answerSeen (st : FDisk Fp) (x : Fp) : Bool :=
  match verdict partOf hs st x with
  | .seen => true
  | .newNo => false
  | .cand => inRuns partOf st.d.runs x

/-- The real lookup (R, then F, then the runs) answers as the plain lookup `check`. -/
theorem answerSeen_eq_check {st : FDisk Fp} (h : FOk hs st) (x : Fp) :
    answerSeen partOf hs st x = check partOf st.d x := by
  unfold answerSeen verdict check
  by_cases h1 : held st.d x = true
  · simp [h1]
  · by_cases h2 : excl partOf hs st x = true
    · have := excl_not_in_runs partOf hs h h2
      simp [h1, h2, this]
    · simp [h1, h2]

/-- The confirm pass with the filter: the candidates that R does not hold; for each, F's "No" decides
"new" without reading the runs, otherwise the runs decide (`decide`, `seen_confirm_decide.rs:264`,
`Covered::query` `seen_filter.rs:130`, counters `filter_no`/`filter_maybe`). -/
def lateF (st : FDisk Fp) (batch : List Fp) : List Fp :=
  newOf (fun c => if excl partOf hs st c = true then false else inRuns partOf st.d.runs c)
    (batch.filter (fun c => !held st.d c))

/-- With the filter the confirm pass picks the same late states, as the same list. -/
theorem lateF_eq {st : FDisk Fp} (h : FOk hs st) (batch : List Fp) :
    lateF partOf hs st batch = late partOf st.d batch := by
  unfold lateF late
  apply newOf_congr (fun c => ?_)
  by_cases hc : excl partOf hs st c = true
  · simp [hc, excl_not_in_runs partOf hs h hc]
  · simp [hc]

def admitF (st : FDisk Fp) (batch : List Fp) : FDisk Fp :=
  { st with d := { st.d with pinned := st.d.pinned ++ lateF partOf hs st batch } }

theorem admitF_d {st : FDisk Fp} (h : FOk hs st) (batch : List Fp) :
    (admitF partOf hs st batch).d = admit partOf st.d batch := by
  simp [admitF, admit, lateF_eq partOf hs h]

/-! ### `--seen-filter-direct`: a "No" from F and a miss in R admits the state at once -/

/-- One worker lookup in direct mode, in batch order. `ds` holds the states admitted at once
(pinned in R by `claim_filter_no`, `worker_expand.rs:83-103`: "a direct reservation has no decision
ticket"), `cs` the candidates (`worker_expand.rs:104-150`). A state that R holds, or that an earlier
direct admission put in R, is a duplicate. -/
def dstep (st : FDisk Fp) : List Fp × List Fp → Fp → List Fp × List Fp
  | (ds, cs), c =>
    if held st.d c = true ∨ c ∈ ds then (ds, cs)
    else if excl partOf hs st c = true then (ds ++ [c], cs)
    else (ds, cs ++ [c])

def directPass (st : FDisk Fp) (batch : List Fp) : List Fp × List Fp :=
  batch.foldl (dstep partOf hs st) ([], [])

theorem dpass_gen (st : FDisk Fp) (batch : List Fp) :
    ∀ (ds cs : List Fp), (∀ x ∈ ds, excl partOf hs st x = true) →
      (batch.foldl (dstep partOf hs st) (ds, cs)).1 =
        batch.foldl (newStep (fun c => held st.d c || !excl partOf hs st c)) ds ∧
      (batch.foldl (dstep partOf hs st) (ds, cs)).2 =
        cs ++ batch.filter (fun c => !held st.d c && !excl partOf hs st c) := by
  induction batch with
  | nil => intro ds cs _; simp
  | cons c rest ih =>
    intro ds cs hds
    by_cases hA : held st.d c = true ∨ c ∈ ds
    · have e1 : dstep partOf hs st (ds, cs) c = (ds, cs) := by simp [dstep, hA]
      have e2 : newStep (fun c => held st.d c || !excl partOf hs st c) ds c = ds := by
        rcases hA with hA | hA <;> simp [newStep, hA]
      have e3 : (!held st.d c && !excl partOf hs st c) = false := by
        rcases hA with hA | hA
        · simp [hA]
        · simp [hds c hA]
      simp only [List.foldl_cons, e1, e2, List.filter_cons, e3]
      simpa using ih ds cs hds
    · have hA' : ¬ held st.d c = true ∧ c ∉ ds := not_or.1 hA
      by_cases hB : excl partOf hs st c = true
      · have e1 : dstep partOf hs st (ds, cs) c = (ds ++ [c], cs) := by simp [dstep, hA, hB]
        have e2 : newStep (fun c => held st.d c || !excl partOf hs st c) ds c = ds ++ [c] := by
          simp [newStep, hA'.1, hA'.2, hB]
        have e3 : (!held st.d c && !excl partOf hs st c) = false := by simp [hB]
        have hds' : ∀ x ∈ ds ++ [c], excl partOf hs st x = true := by
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hds x hx
          · simp at hx; subst hx; exact hB
        simp only [List.foldl_cons, e1, e2, List.filter_cons, e3]
        simpa using ih (ds ++ [c]) cs hds'
      · have e1 : dstep partOf hs st (ds, cs) c = (ds, cs ++ [c]) := by simp [dstep, hA, hB]
        have e2 : newStep (fun c => held st.d c || !excl partOf hs st c) ds c = ds := by
          simp [newStep, hB]
        have e3 : (!held st.d c && !excl partOf hs st c) = true := by simp [hA'.1, hB]
        simp only [List.foldl_cons, e1, e2, List.filter_cons, e3]
        obtain ⟨i1, i2⟩ := ih ds (cs ++ [c]) hds
        refine ⟨by simpa using i1, ?_⟩
        simpa [List.append_assoc] using i2

/-- Direct mode: the states admitted at once are stored (pinned) first, then the late states of the
candidates, decided by the confirm pass. Nothing waits for the end of the level for a state that
F excludes. -/
def admitDirect (st : FDisk Fp) (batch : List Fp) : FDisk Fp :=
  let r := directPass partOf hs st batch
  { st with d := { st.d with
      pinned := st.d.pinned ++ r.1 ++ newOf (inRuns partOf st.d.runs) r.2 } }


theorem held_false_iff {d : Disk Fp} {x : Fp} : held d x = false ↔ x ∉ d.pinned ∧ x ∉ d.cached := by
  simp [held]

theorem direct_facts {st : FDisk Fp} (batch : List Fp) :
    (∀ x, x ∈ (directPass partOf hs st batch).1 ↔
        x ∈ batch ∧ held st.d x = false ∧ excl partOf hs st x = true) ∧
    (directPass partOf hs st batch).1.Nodup ∧
    (∀ x, x ∈ (directPass partOf hs st batch).2 ↔
        x ∈ batch ∧ held st.d x = false ∧ excl partOf hs st x = false) := by
  obtain ⟨e1, e2⟩ := dpass_gen partOf hs st batch [] [] (by simp)
  have h1 : (directPass partOf hs st batch).1 =
      newOf (fun c => held st.d c || !excl partOf hs st c) batch := e1
  have h2 : (directPass partOf hs st batch).2 =
      batch.filter (fun c => !held st.d c && !excl partOf hs st c) := by
    rw [show (directPass partOf hs st batch).2 = _ from e2]; simp
  refine ⟨fun x => ?_, ?_, fun x => ?_⟩
  · rw [h1, mem_newOf]; simp
  · rw [h1]; exact nodup_newOf _ _
  · rw [h2]; simp [List.mem_filter]

/-- Direct mode keeps the invariant: a state admitted at once is in no run (F's "No" is exact where
the catalog covers the runs) and in R once. -/
theorem admitDirect_inv {st : FDisk Fp} (hf : FOk hs st) (hi : Inv partOf st.d)
    (batch : List Fp) : Inv partOf (admitDirect partOf hs st batch).d := by
  obtain ⟨fm, fn, cm⟩ := direct_facts partOf hs (st := st) batch
  have lm : ∀ x, x ∈ newOf (inRuns partOf st.d.runs) (directPass partOf hs st batch).2 ↔
      x ∈ (directPass partOf hs st batch).2 ∧ inRuns partOf st.d.runs x = false :=
    fun x => mem_newOf _ _ x
  have npin : ∀ x, held st.d x = false → x ∉ st.d.pinned := fun x h =>
    (held_false_iff.1 h).1
  refine ⟨hi.part_ok, hi.cached_in_runs, ?_, ?_, hi.runs_nodup⟩
  · show ((st.d.pinned ++ (directPass partOf hs st batch).1) ++
      newOf (inRuns partOf st.d.runs) (directPass partOf hs st batch).2).Nodup
    rw [List.nodup_append]
    refine ⟨?_, nodup_newOf _ _, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hi.pinned_nodup, fn, ?_⟩
      intro a ha b hb hab
      subst hab
      exact npin a ((fm a).1 hb).2.1 ha
    · intro a ha b hb hab
      subst hab
      have hb' := (cm a).1 ((lm a).1 hb).1
      rcases List.mem_append.1 ha with ha | ha
      · exact npin a hb'.2.1 ha
      · have := ((fm a).1 ha).2.2
        rw [this] at hb'; exact absurd hb'.2.2 (by simp)
  · intro x hx
    have hx' : x ∈ st.d.pinned ∨ x ∈ (directPass partOf hs st batch).1 ∨
        x ∈ newOf (inRuns partOf st.d.runs) (directPass partOf hs st batch).2 := by
      simpa [admitDirect, List.mem_append] using hx
    show inRuns partOf st.d.runs x = false
    rcases hx' with hx' | hx' | hx'
    · exact hi.pinned_new x hx'
    · exact excl_not_in_runs partOf hs hf ((fm x).1 hx').2.2
    · exact ((lm x).1 hx').2

/-- Direct mode keeps the set: the stored states after a batch are the old ones and the batch. -/
theorem admitDirect_stored {st : FDisk Fp} (_hf : FOk hs st) (hi : Inv partOf st.d)
    (batch : List Fp) (x : Fp) :
    stored partOf (admitDirect partOf hs st batch).d x = true ↔
      stored partOf st.d x = true ∨ x ∈ batch := by
  obtain ⟨fm, fn, cm⟩ := direct_facts partOf hs (st := st) batch
  have lm : ∀ x, x ∈ newOf (inRuns partOf st.d.runs) (directPass partOf hs st batch).2 ↔
      x ∈ (directPass partOf hs st batch).2 ∧ inRuns partOf st.d.runs x = false :=
    fun x => mem_newOf _ _ x
  have e : stored partOf (admitDirect partOf hs st batch).d x = true ↔
      (x ∈ st.d.pinned ∨ x ∈ (directPass partOf hs st batch).1 ∨
        x ∈ newOf (inRuns partOf st.d.runs) (directPass partOf hs st batch).2) ∨
        inRuns partOf st.d.runs x = true := by
    simp [stored, admitDirect, List.mem_append]
  have e2 : stored partOf st.d x = true ↔ x ∈ st.d.pinned ∨ inRuns partOf st.d.runs x = true := by
    simp [stored]
  rw [e, e2]
  constructor
  · rintro ((h | h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ((fm x).1 h).1
    · exact Or.inr ((cm x).1 ((lm x).1 h).1).1
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · by_cases hp : x ∈ st.d.pinned
      · exact Or.inl (Or.inl hp)
      · by_cases hr : inRuns partOf st.d.runs x = true
        · exact Or.inr hr
        · have hr' : inRuns partOf st.d.runs x = false := by simpa using hr
          have hc : x ∉ st.d.cached := fun hc => hr (hi.cached_in_runs x hc)
          have hh : held st.d x = false := held_false_iff.2 ⟨hp, hc⟩
          by_cases hx : excl partOf hs st x = true
          · exact Or.inl (Or.inr (Or.inl ((fm x).2 ⟨h, hh, hx⟩)))
          · have hx' : excl partOf hs st x = false := by simpa using hx
            exact Or.inl (Or.inr (Or.inr ((lm x).2 ⟨(cm x).2 ⟨h, hh, hx'⟩, hr'⟩)))

/-! ### Operations with the filter, and the lookup after the move with F -/

/-- Events after the move, with the filter: a batch through the confirm pass, a batch in direct
mode, a sweep of R, and the refresh of the filter before a confirmation. -/
inductive FOp (Fp : Type) where
  | batch (b : List Fp)
  | direct (b : List Fp)
  | sweepR (keep : Fp → Bool)
  | refresh

def FOp.apply (hs : Hasher Fp) : FOp Fp → FDisk Fp → FDisk Fp
  | .batch b, st => admitF partOf hs st b
  | .direct b, st => admitDirect partOf hs st b
  | .sweepR keep, st => { st with d := sweep partOf P keep st.d }
  | .refresh, st => advance hs st

def FOp.added : FOp Fp → List Fp
  | .batch b => b
  | .direct b => b
  | .sweepR _ => []
  | .refresh => []

def applyF (hs : Hasher Fp) (ops : List (FOp Fp)) (st : FDisk Fp) : FDisk Fp :=
  ops.foldl (fun s o => o.apply partOf P hs s) st

def addedF (ops : List (FOp Fp)) : List Fp := ops.flatMap FOp.added

/-- The state after the move: the runs of the table, R empty, and no filter bits and no seals
(the filter is first built at the first confirmation: `SeenFilter::build`, `seen_filter.rs:185`). -/
def moveF (table : List Fp) : FDisk Fp :=
  { d := move partOf P table, f := fun _ _ => false, seals := [] }

variable {partOf P hs}

theorem FOp_step (hP : ∀ x, partOf x < P) (o : FOp Fp) {st : FDisk Fp} (hf : FOk hs st)
    (hi : Inv partOf st.d) :
    FOk hs (o.apply partOf P hs st) ∧ Inv partOf (o.apply partOf P hs st).d ∧
      ∀ x, stored partOf (o.apply partOf P hs st).d x = true ↔
        stored partOf st.d x = true ∨ x ∈ o.added := by
  cases o with
  | batch b =>
    have e := admitF_d partOf hs hf b
    have e' : (admitF partOf hs st b).d = admit partOf st.d b := e
    refine ⟨⟨fun r hr x hx => hf.sealed r hr x hx⟩, ?_, ?_⟩
    · show Inv partOf (admitF partOf hs st b).d
      rw [e']; exact admit_inv hi b
    · intro x
      show stored partOf (admitF partOf hs st b).d x = true ↔ _
      rw [e']; exact admit_stored hi b x
  | direct b =>
    exact ⟨⟨fun r hr x hx => hf.sealed r hr x hx⟩, admitDirect_inv partOf hs hf hi b,
      admitDirect_stored partOf hs hf hi b⟩
  | sweepR keep =>
    refine ⟨⟨fun r hr x hx => hf.sealed r hr x hx⟩, sweep_inv hP keep hi, fun x => ?_⟩
    simp [FOp.apply, FOp.added, sweep_stored hP keep hi x]
  | refresh =>
    exact ⟨advance_ok hs hf, hi, fun x => by simp [FOp.apply, FOp.added, advance]⟩

theorem applyF_all (hP : ∀ x, partOf x < P) :
    ∀ (ops : List (FOp Fp)) (st : FDisk Fp), FOk hs st → Inv partOf st.d →
      FOk hs (applyF partOf P hs ops st) ∧ Inv partOf (applyF partOf P hs ops st).d ∧
      ∀ x, stored partOf (applyF partOf P hs ops st).d x = true ↔
        stored partOf st.d x = true ∨ x ∈ addedF ops
  | [], st, hf, hi => ⟨hf, hi, by simp [applyF, addedF]⟩
  | o :: ops, st, hf, hi => by
    obtain ⟨f1, i1, s1⟩ := FOp_step hP o hf hi
    obtain ⟨f2, i2, s2⟩ := applyF_all hP ops _ f1 i1
    have e : applyF partOf P hs (o :: ops) st = applyF partOf P hs ops (o.apply partOf P hs st) := rfl
    rw [e]
    refine ⟨f2, i2, fun x => ?_⟩
    rw [s2 x, s1 x]
    simp only [addedF, List.flatMap_cons, List.mem_append]
    exact or_assoc

/-- Statement 2 with the real lookup: after the move and any events (batches through the confirm
pass, batches in direct mode, sweeps of R, refreshes of the filter), the lookup R, then F, then the
runs on "maybe" says seen exactly when the fingerprint was in the table or offered since. -/
theorem lookup_after_move (hP : ∀ x, partOf x < P) {table : List Fp} (ht : table.Nodup)
    (ops : List (FOp Fp)) (x : Fp) :
    answerSeen partOf hs (applyF partOf P hs ops (moveF partOf P table)) x = true ↔
      x ∈ table ∨ x ∈ addedF ops := by
  have h0 : FOk hs (moveF partOf P table) := ⟨fun r hr => by simp [moveF] at hr⟩
  have i0 : Inv partOf (moveF partOf P table).d := move_inv ht
  obtain ⟨f1, i1, s1⟩ := applyF_all hP ops _ h0 i0
  rw [answerSeen_eq_check partOf hs f1, check_eq_stored i1, s1 x]
  exact or_congr (move_stored hP table x) Iff.rfl

/-- Stored once, with the filter and direct mode: after the move and any events, no fingerprint is
in the runs and R twice. -/
theorem stored_once_filter (hP : ∀ x, partOf x < P) {table : List Fp} (ht : table.Nodup)
    (ops : List (FOp Fp)) :
    (runsU (applyF partOf P hs ops (moveF partOf P table)).d.runs ++
      (applyF partOf P hs ops (moveF partOf P table)).d.pinned).Nodup := by
  have h0 : FOk hs (moveF partOf P table) := ⟨fun r hr => by simp [moveF] at hr⟩
  exact inv_stored_once (applyF_all hP ops _ h0 (move_inv ht)).2.1

end FilterDisk

/-! ## Item B: the move between chunks

A level is processed in chunks of parent positions (`worker_disk_chunks.rs`); the seen set can move
at any chunk join (`seen_join`, `src/explore/seen_disk.rs:382`, which calls `move_seen` /
`enter_candidate_mode` when the rule says so). The batch of the level is the concatenation of the
batches of its chunks, in chunk order. -/

section Chunks
variable {Fp : Type} [DecidableEq Fp]

theorem foldl_append_shift (p : Fp → Bool) (N : List Fp) :
    ∀ (b acc : List Fp),
      b.foldl (newStep p) (N ++ acc) =
        N ++ b.foldl (newStep (fun x => p x || decide (x ∈ N))) acc
  | [], acc => by simp
  | c :: b, acc => by
    have : newStep p (N ++ acc) c = N ++ newStep (fun x => p x || decide (x ∈ N)) acc c := by
      by_cases h1 : p c = true <;> by_cases h2 : c ∈ N <;> by_cases h3 : c ∈ acc <;>
        simp [newStep, h1, h2, h3]
    rw [List.foldl_cons, List.foldl_cons, this]
    exact foldl_append_shift p N b _

/-- Deciding a batch in two parts: the second part is decided against the first's new states too. -/
theorem newOf_append (p : Fp → Bool) (a b : List Fp) :
    newOf p (a ++ b) = newOf p a ++ newOf (fun x => p x || decide (x ∈ newOf p a)) b := by
  unfold newOf
  rw [List.foldl_append]
  have := foldl_append_shift p (a.foldl (newStep p) []) b []
  simpa using this

variable (partOf : Fp → Nat) (P : Nat)

theorem Store.news_admit {s : Store Fp} (hv : Store.Valid partOf s) (a b : List Fp) :
    (s.admitB partOf a).news partOf b = newOf (fun x => s.storedB partOf x || decide (x ∈ a)) b := by
  rw [Store.news_eq (Store.admitB_valid hv a)]
  apply newOf_congr
  intro x
  apply Bool.eq_iff_iff.2
  have := Store.admitB_stored hv a x
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact this

/-- A batch in two parts gives the new states of the first, then those of the second against the
store after the first. -/
theorem Store.news_append {s : Store Fp} (hv : Store.Valid partOf s) (a b : List Fp) :
    s.news partOf (a ++ b) = s.news partOf a ++ (s.admitB partOf a).news partOf b := by
  rw [Store.news_eq hv, Store.news_eq hv, Store.news_admit partOf hv, newOf_append]
  congr 1
  apply newOf_congr
  intro x
  cases hp : s.storedB partOf x
  · have := mem_newOf (s.storedB partOf) a x
    simp only [Bool.false_or]
    apply Bool.eq_iff_iff.2
    simp [this, hp]
  · simp

/-- One level in chunks: chunk `j` has its parents' successors as its batch; the seen set moves at
the join before chunk `j` when `mvc j`; the new states of the chunks are appended in chunk order. -/
def chunkRun (succ : Fp → List Fp) (mvc : Nat → Bool) :
    Nat → List (List Fp) → Store Fp → List Fp → Store Fp × List Fp
  | _, [], s, acc => (s, acc)
  | j, c :: cs, s, acc =>
    let s0 := if mvc j then s.moved partOf P else s
    chunkRun succ mvc (j + 1) cs (s0.admitB partOf (c.flatMap succ)) (acc ++ s0.news partOf (c.flatMap succ))

/-- The new states and the store after a level in chunks do not depend on the chunking or on the
chunk joins at which the seen set moves: they are those of the whole level's batch decided
at once on the store as it was. -/
theorem Store.news_nil (s : Store Fp) : s.news partOf [] = [] := by
  cases s <;> rfl

theorem Store.news_congr {s s' : Store Fp} (hv : Store.Valid partOf s) (hv' : Store.Valid partOf s')
    (h : ∀ x, s.storedB partOf x = s'.storedB partOf x) (b : List Fp) :
    s.news partOf b = s'.news partOf b := by
  rw [Store.news_eq hv, Store.news_eq hv']
  exact newOf_congr h b

theorem chunkRun_eq (hP : ∀ x, partOf x < P) (succ : Fp → List Fp) (mvc : Nat → Bool) :
    ∀ (chunks : List (List Fp)) (j : Nat) (s : Store Fp) (acc : List Fp),
      Store.Valid partOf s →
      (chunkRun partOf P succ mvc j chunks s acc).2 =
        acc ++ s.news partOf (chunks.flatMap (fun c => c.flatMap succ)) ∧
      (∀ x, (chunkRun partOf P succ mvc j chunks s acc).1.storedB partOf x = true ↔
        s.storedB partOf x = true ∨ x ∈ chunks.flatMap (fun c => c.flatMap succ)) ∧
      Store.Valid partOf (chunkRun partOf P succ mvc j chunks s acc).1
  | [], j, s, acc, hv => by
    refine ⟨?_, fun x => ?_, hv⟩
    · simp [chunkRun, Store.news_nil]
    · simp [chunkRun]
  | c :: cs, j, s, acc, hv => by
    obtain ⟨s0, hs0⟩ : ∃ s0, s0 = (if mvc j then s.moved partOf P else s) := ⟨_, rfl⟩
    have v0 : Store.Valid partOf s0 := by
      rw [hs0]; split
      · exact Store.moved_valid hv
      · exact hv
    have e0 : ∀ x, s0.storedB partOf x = s.storedB partOf x := by
      intro x; rw [hs0]; split
      · exact Store.moved_stored hP s x
      · rfl
    have unf : chunkRun partOf P succ mvc j (c :: cs) s acc =
        chunkRun partOf P succ mvc (j + 1) cs (s0.admitB partOf (c.flatMap succ))
          (acc ++ s0.news partOf (c.flatMap succ)) := by
      rw [hs0]; rfl
    obtain ⟨r1, r2, r3⟩ := chunkRun_eq hP succ mvc cs (j + 1) (s0.admitB partOf (c.flatMap succ))
      (acc ++ s0.news partOf (c.flatMap succ)) (Store.admitB_valid v0 _)
    rw [unf]
    refine ⟨?_, fun x => ?_, r3⟩
    · rw [r1, List.flatMap_cons,
        Store.news_congr partOf hv v0 (fun x => (e0 x).symm) (c.flatMap succ ++ _),
        Store.news_append partOf v0, List.append_assoc]
    · rw [r2, Store.admitB_stored v0, e0 x, List.flatMap_cons, List.mem_append]
      exact or_assoc

end Chunks


section ChunkSearch
variable {Fp : Type} [DecidableEq Fp] (partOf : Fp → Nat) (P : Nat)

theorem flatMap_chunks (succ : Fp → List Fp) :
    ∀ (chunks : List (List Fp)),
      chunks.flatMap (fun c => c.flatMap succ) = chunks.flatten.flatMap succ
  | [] => by simp
  | c :: cs => by simp [List.flatMap_append, flatMap_chunks succ cs]

/-- The search of `k` levels in chunks: level `i` splits its frontier by `split` into chunks, and the
seen set moves at the join before chunk `j` of level `i` when `mv i j`. -/
def searchC (succ : Fp → List Fp) (split : List Fp → List (List Fp)) (mv : Nat → Nat → Bool) :
    Nat → Nat → Store Fp → List Fp → Store Fp × List Fp
  | _, 0, s, f => (s, f)
  | i, k + 1, s, f =>
    let r := chunkRun partOf P succ (mv i) 0 (split f) s []
    searchC succ split mv (i + 1) k r.1 r.2

variable {partOf P}

/-- Statement 5 with the move at any chunk join: for every way of splitting each level into chunks
and every choice of the chunk joins at which the seen set moves, the frontiers and the seen set are
those of the search with no move and no chunks. -/
theorem searchC_indep (hP : ∀ x, partOf x < P) (succ : Fp → List Fp)
    (split : List Fp → List (List Fp)) (hsplit : ∀ f, (split f).flatten = f)
    (mv : Nat → Nat → Bool) :
    ∀ (k i : Nat) (s s' : Store Fp) (f : List Fp),
      Store.Valid partOf s → Store.Valid partOf s' →
      (∀ x, s.storedB partOf x = s'.storedB partOf x) →
      (searchC partOf P succ split mv i k s f).2 =
        (search partOf P succ (fun _ => false) i k s' f).2 ∧
      (∀ x, (searchC partOf P succ split mv i k s f).1.storedB partOf x =
        (search partOf P succ (fun _ => false) i k s' f).1.storedB partOf x) ∧
      Store.Valid partOf (searchC partOf P succ split mv i k s f).1 ∧
      Store.Valid partOf (search partOf P succ (fun _ => false) i k s' f).1
  | 0, i, s, s', f, hv, hv', he => ⟨rfl, he, hv, hv'⟩
  | k + 1, i, s, s', f, hv, hv', he => by
    obtain ⟨r1, r2, r3⟩ := chunkRun_eq partOf P hP succ (mv i) (split f) 0 s [] hv
    rw [flatMap_chunks, hsplit] at r1 r2
    have hn : s.news partOf (f.flatMap succ) = s'.news partOf (f.flatMap succ) :=
      Store.news_congr partOf hv hv' he _
    have e1 : ∀ x, (chunkRun partOf P succ (mv i) 0 (split f) s []).1.storedB partOf x =
        (s'.admitB partOf (f.flatMap succ)).storedB partOf x := by
      intro x
      apply Bool.eq_iff_iff.2
      rw [r2 x, Store.admitB_stored hv' _ x, he x]
    have := searchC_indep hP succ split hsplit mv k (i + 1)
      (chunkRun partOf P succ (mv i) 0 (split f) s []).1 (s'.admitB partOf (f.flatMap succ))
      (chunkRun partOf P succ (mv i) 0 (split f) s []).2 r3 (Store.admitB_valid hv' _) e1
    have unf : searchC partOf P succ split mv i (k + 1) s f =
        searchC partOf P succ split mv (i + 1) k
          (chunkRun partOf P succ (mv i) 0 (split f) s []).1
          (chunkRun partOf P succ (mv i) 0 (split f) s []).2 := rfl
    have unf' : search partOf P succ (fun _ => false) i (k + 1) s' f =
        search partOf P succ (fun _ => false) (i + 1) k (s'.admitB partOf (f.flatMap succ))
          (s'.news partOf (f.flatMap succ)) := rfl
    rw [unf, unf']
    have hf : (chunkRun partOf P succ (mv i) 0 (split f) s []).2 =
        s'.news partOf (f.flatMap succ) := by rw [r1, hn]; simp
    rw [hf] at this ⊢
    exact this

end ChunkSearch

/-! ## Item C: sorted runs and the merge

Fingerprints here are numbers (`Nat`, in Rust `u128`); the run order is `<`. A run is a strictly
increasing list. The confirm pass sorts its candidates and merges them against the runs
(`decide`, `src/explore/seen_confirm_decide.rs:264-330`: `heap` over the candidate segments, `readers`
over the runs of the partition, `current`). -/

section SortSec
variable {α : Type} [DecidableEq α] (lt : α → α → Bool)

/-- `lt` is a strict total order. -/
structure StrictTotal : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  total : ∀ a b, a ≠ b → lt a b = true ∨ lt b a = true

def Sorted (l : List α) : Prop := l.Pairwise (fun a b => lt a b = true)

/-- Insert into a sorted list; an equal element is kept once. -/
def ins (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else if x = y then y :: ys else y :: ins x ys

/-- The sort of a list: a strictly increasing list of its members. -/
def isort (l : List α) : List α := l.foldr (ins lt) []

variable {lt}

theorem mem_ins (x z : α) : ∀ (l : List α), z ∈ ins lt x l ↔ z = x ∨ z ∈ l
  | [] => by simp [ins]
  | y :: ys => by
    unfold ins
    by_cases h1 : lt x y = true
    · simp [h1]
    · by_cases h2 : x = y
      · subst h2; simp [h1]
      · simp [h1, h2, mem_ins x z ys]; exact or_left_comm

theorem sorted_ins (h : StrictTotal lt) (x : α) :
    ∀ (l : List α), Sorted lt l → Sorted lt (ins lt x l)
  | [], _ => by simp [ins, Sorted]
  | y :: ys, hs => by
    unfold Sorted at hs
    rw [List.pairwise_cons] at hs
    obtain ⟨h1, h2⟩ := hs
    by_cases hx : lt x y = true
    · have e : ins lt x (y :: ys) = x :: y :: ys := by simp [ins, hx]
      rw [e]
      unfold Sorted
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, h1, h2⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hx
      · exact h.trans _ _ _ hx (h1 b hb)
    · have hx' : lt x y = false := by simpa using hx
      by_cases hxy : x = y
      · have e : ins lt x (y :: ys) = y :: ys := by simp [ins, hx']; intro hh; exact absurd hxy hh

        rw [e]
        unfold Sorted
        rw [List.pairwise_cons]
        exact ⟨h1, h2⟩
      · have e : ins lt x (y :: ys) = y :: ins lt x ys := by simp [ins, hx', hxy]
        rw [e]
        have ih := sorted_ins h x ys h2
        unfold Sorted at ih ⊢
        rw [List.pairwise_cons]
        refine ⟨?_, ih⟩
        intro b hb
        rcases (mem_ins x b ys).1 hb with rfl | hb
        · rcases h.total y b (fun e => hxy e.symm) with h3 | h3
          · exact h3
          · rw [hx'] at h3; cases h3
        · exact h1 b hb

theorem sorted_isort (h : StrictTotal lt) (l : List α) : Sorted lt (isort lt l) := by
  induction l with
  | nil => simp [isort, Sorted]
  | cons a l ih => exact sorted_ins h a _ ih

theorem mem_isort (z : α) (l : List α) : z ∈ isort lt l ↔ z ∈ l := by
  induction l with
  | nil => simp [isort]
  | cons a l ih =>
    show z ∈ ins lt a (isort lt l) ↔ _
    rw [mem_ins, ih]; simp

/-- Two strictly increasing lists with the same members are equal. -/
theorem sorted_ext (h : StrictTotal lt) :
    ∀ (l l' : List α), Sorted lt l → Sorted lt l' → (∀ z, z ∈ l ↔ z ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, he => by have := (he b).2 (by simp); simp at this
  | a :: as, [], _, _, he => by have := (he a).1 (by simp); simp at this
  | a :: as, b :: bs, hs, hs', he => by
    unfold Sorted at hs hs'
    rw [List.pairwise_cons] at hs hs'
    obtain ⟨ha, has⟩ := hs
    obtain ⟨hb, hbs⟩ := hs'
    have hab : a = b := by
      apply Classical.byContradiction
      intro hne
      have h1 : a ∈ b :: bs := (he a).1 (by simp)
      have h2 : b ∈ a :: as := (he b).2 (by simp)
      rcases List.mem_cons.1 h1 with h1 | h1
      · exact hne h1
      rcases List.mem_cons.1 h2 with h2 | h2
      · exact hne h2.symm
      have l1 := hb a h1
      have l2 := ha b h2
      have := h.trans _ _ _ l1 l2
      rw [h.irrefl] at this; cases this
    subst hab
    have hna : a ∉ as := fun hm => by
      have := ha a hm; rw [h.irrefl] at this; cases this
    have hnb : a ∉ bs := fun hm => by
      have := hb a hm; rw [h.irrefl] at this; cases this
    have : as = bs := sorted_ext h as bs has hbs (fun z => by
      constructor
      · intro hz
        have := (he z).1 (List.mem_cons_of_mem _ hz)
        rcases List.mem_cons.1 this with rfl | hh
        · exact absurd hz hna
        · exact hh
      · intro hz
        have := (he z).2 (List.mem_cons_of_mem _ hz)
        rcases List.mem_cons.1 this with rfl | hh
        · exact absurd hz hnb
        · exact hh)
    rw [this]

/-- The sort does not depend on the order of its input. -/
theorem isort_perm (h : StrictTotal lt) {l l' : List α} (hp : l.Perm l') :
    isort lt l = isort lt l' :=
  sorted_ext h _ _ (sorted_isort h l) (sorted_isort h l')
    (fun z => by rw [mem_isort, mem_isort]; exact hp.mem_iff)

end SortSec

/-- The order of fingerprints. -/
def ltN (a b : Nat) : Bool := decide (a < b)

theorem strictN : StrictTotal ltN where
  irrefl a := by simp [ltN]
  trans a b c h1 h2 := by simp [ltN] at *; omega
  total a b hne := by simp [ltN]; omega

/-- The sweep of R writes sorted runs: each run of the sweep is the sorted list of its members.
Rust: `write_flat_runs`, `src/explore/seen_flat_sweep.rs:271` (scans ranges in order and writes the
leaves sorted); `scan_range` in `move.tal`; invariant `runs_are_sorted_and_partitioned`. -/
def sortRuns (rs : List (Nat × List Nat)) : List (Nat × List Nat) :=
  rs.map (fun r => (r.1, isort ltN r.2))

theorem sortRuns_sorted (rs : List (Nat × List Nat)) :
    ∀ r ∈ sortRuns rs, Sorted ltN r.2 := by
  intro r hr
  obtain ⟨r0, _, rfl⟩ := List.mem_map.1 hr
  exact sorted_isort strictN _

/-- Sorting the runs changes no lookup: the set-level theorems about `inRuns` apply to sorted runs. -/
theorem inRuns_sortRuns (partOf : Nat → Nat) (rs : List (Nat × List Nat)) (x : Nat) :
    inRuns partOf (sortRuns rs) x = inRuns partOf rs x := by
  apply Bool.eq_iff_iff.2
  rw [inRuns_iff, inRuns_iff]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact ⟨r0, hr0, h1, (mem_isort _ _).1 h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨(r.1, isort ltN r.2), List.mem_map.2 ⟨r, hr, rfl⟩, h1, (mem_isort _ _).2 h2⟩

/-- The sweep of a table, with sorted runs. -/
def sweepSorted (partOf : Nat → Nat) (P : Nat) (t : List Nat) : List (Nat × List Nat) :=
  sortRuns (sweepRuns partOf P t)

theorem sweepSorted_sorted (partOf : Nat → Nat) (P : Nat) (t : List Nat) :
    ∀ r ∈ sweepSorted partOf P t, Sorted ltN r.2 :=
  sortRuns_sorted _

theorem sweepSorted_part (partOf : Nat → Nat) (P : Nat) (t : List Nat) :
    ∀ r ∈ sweepSorted partOf P t, ∀ x ∈ r.2, partOf x = r.1 := by
  intro r hr x hx
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
  exact sweepRuns_part partOf t P r0 hr0 x ((mem_isort _ _).1 hx)

theorem sweepSorted_members (partOf : Nat → Nat) (P : Nat) (t : List Nat) (x : Nat) :
    x ∈ runsU (sweepSorted partOf P t) ↔ x ∈ runsU (sweepRuns partOf P t) := by
  rw [mem_runsU, mem_runsU]
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact ⟨r0, hr0, (mem_isort _ _).1 hx⟩
  · rintro ⟨r, hr, hx⟩
    exact ⟨(r.1, isort ltN r.2), List.mem_map.2 ⟨r, hr, rfl⟩, (mem_isort _ _).2 hx⟩

/-- The merge: the candidates `cs` in increasing order are decided against the runs `tails` of one
partition. For each candidate every run is advanced past the smaller fingerprints, and the candidate
is found when some run's head equals it. Rust: the loop of `decide`, `seen_confirm_decide.rs:264-420`
(`readers`, `current`, the heap pop in fingerprint order). -/
def mergeD : List (List Nat) → List Nat → List Bool
  | _, [] => []
  | tails, c :: cs =>
    let t' := tails.map (fun t => t.dropWhile (fun y => decide (y < c)))
    (t'.any (fun t => t.head? == some c)) :: mergeD t' cs

theorem head_dropWhile_iff (c : Nat) :
    ∀ (t : List Nat), Sorted ltN t →
      ((t.dropWhile (fun y => decide (y < c))).head? == some c) = decide (c ∈ t)
  | [], _ => by simp
  | y :: ys, hs => by
    unfold Sorted at hs
    rw [List.pairwise_cons] at hs
    obtain ⟨h1, h2⟩ := hs
    by_cases hy : y < c
    · have := head_dropWhile_iff c ys h2
      simp only [List.dropWhile_cons, hy, decide_true, if_true]
      rw [this]
      have : c ≠ y := by omega
      simp [this]
    · simp only [List.dropWhile_cons, hy, decide_false]
      simp only [Bool.false_eq_true, if_false, List.head?_cons, List.mem_cons]
      by_cases hc : y = c
      · simp [hc]
      · have : c ∉ ys := fun hm => by
          have := h1 c hm; simp [ltN] at this; omega
        simp [hc, this, Ne.symm hc]

theorem sorted_dropWhile (p : Nat → Bool) :
    ∀ (t : List Nat), Sorted ltN t → Sorted ltN (t.dropWhile p)
  | [], h => h
  | y :: ys, h => by
    unfold Sorted at h
    rw [List.pairwise_cons] at h
    by_cases hp : p y = true
    · simp only [List.dropWhile_cons, hp, if_true]
      exact sorted_dropWhile p ys h.2
    · have : p y = false := by simpa using hp
      simp only [List.dropWhile_cons, this, Bool.false_eq_true, if_false]
      unfold Sorted
      rw [List.pairwise_cons]
      exact h

theorem mem_dropWhile_of_ge (c c' : Nat) (hc : c ≤ c') :
    ∀ (t : List Nat), c' ∈ t.dropWhile (fun y => decide (y < c)) ↔ c' ∈ t
  | [] => by simp
  | y :: ys => by
    by_cases hy : y < c
    · simp only [List.dropWhile_cons, hy, decide_true, if_true]
      rw [mem_dropWhile_of_ge c c' hc ys]
      have : c' ≠ y := by omega
      simp [this]
    · simp [hy]

theorem mergeD_eq :
    ∀ (cs : List Nat) (tails : List (List Nat)),
      cs.Pairwise (fun a b => a ≤ b) → (∀ t ∈ tails, Sorted ltN t) →
      mergeD tails cs = cs.map (fun c => tails.any (fun t => decide (c ∈ t)))
  | [], tails, _, _ => by simp [mergeD]
  | c :: cs, tails, hcs, hts => by
    rw [List.pairwise_cons] at hcs
    obtain ⟨hc, hcs'⟩ := hcs
    have hts' : ∀ t ∈ tails.map (fun t => t.dropWhile (fun y => decide (y < c))), Sorted ltN t := by
      intro t ht
      obtain ⟨t0, h0, rfl⟩ := List.mem_map.1 ht
      exact sorted_dropWhile _ t0 (hts t0 h0)
    have ih := mergeD_eq cs _ hcs' hts'
    have e : ∀ t ∈ tails, ((t.dropWhile (fun y => decide (y < c))).head? == some c) =
        decide (c ∈ t) := fun t ht => head_dropWhile_iff c t (hts t ht)
    have h1 : (tails.map (fun t => t.dropWhile (fun y => decide (y < c)))).any
        (fun t => t.head? == some c) = tails.any (fun t => decide (c ∈ t)) := by
      apply Bool.eq_iff_iff.2
      simp only [List.any_eq_true, List.mem_map]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
        exact ⟨t, ht, by rw [← e t ht]; exact h⟩
      · rintro ⟨t, ht, h⟩
        exact ⟨_, ⟨t, ht, rfl⟩, by rw [e t ht]; exact h⟩
    have h2 : ∀ c' ∈ cs, (tails.map (fun t => t.dropWhile (fun y => decide (y < c)))).any
        (fun t => decide (c' ∈ t)) = tails.any (fun t => decide (c' ∈ t)) := by
      intro c' hm
      apply Bool.eq_iff_iff.2
      simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
        exact ⟨t, ht, (mem_dropWhile_of_ge c c' (hc c' hm) t).1 h⟩
      · rintro ⟨t, ht, h⟩
        exact ⟨_, ⟨t, ht, rfl⟩, (mem_dropWhile_of_ge c c' (hc c' hm) t).2 h⟩
    simp only [mergeD, List.map_cons]
    rw [ih, h1, List.map_congr_left h2]

/-- The merge answers by membership: for sorted candidates of one partition `q`, the merge against
the sorted runs of that partition gives, for each candidate, the same answer as the set-level
lookup `inRuns`. So the set-level theorems (`late_eq`, `admit_stored`, ...) apply to the merge. -/
theorem mergeD_inRuns (partOf : Nat → Nat) (rs : List (Nat × List Nat)) (q : Nat)
    (cs : List Nat) (hcs : cs.Pairwise (fun a b => a ≤ b))
    (hrs : ∀ r ∈ rs, Sorted ltN r.2) (hq : ∀ c ∈ cs, partOf c = q) :
    mergeD ((partRuns rs q).map (fun r => r.2)) cs = cs.map (inRuns partOf rs) := by
  rw [mergeD_eq cs _ hcs (fun t ht => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    exact hrs r (List.mem_filter.1 hr).1)]
  apply List.map_congr_left
  intro c hc
  apply Bool.eq_iff_iff.2
  rw [inRuns_iff]
  simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq, partRuns, List.mem_filter,
    beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨r, ⟨hr, hrq⟩, rfl⟩, h⟩
    exact ⟨r, hr, by rw [hrq, hq c hc], h⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨_, ⟨r, ⟨hr, by rw [h1, hq c hc]⟩, rfl⟩, h2⟩

/-! ## Item D: the late state of a fingerprint takes the smallest candidate, in position order

A candidate is `(fp, position, t)`: the fingerprint, the position of the parent in the level, and
the index of the transition (`Cand`, `src/explore/seen_candidates.rs`; order `cand_order` :105,
`(fp, position, t)`). Each candidate is one transition, so `(position, t)` is not repeated.
The confirm pass reads the candidates sorted by `cand_order`; the first of a group with one
fingerprint is the one that is decided (a later equal fingerprint reuses the decision: `decide`,
`seen_confirm_decide.rs:264`); a late one is written to the late file, and phase B reads the late
file in `(position, t)` order (`phase_b`, `src/explore/seen_late.rs:96-131`, the heap keyed
`(position, t, stream)`), and stores in that order (`seen_pending_publish.rs:238`). -/

section Late

abbrev Cand := Nat × Nat × Nat

/-- Lexicographic order of triples. -/
def lt3 (a b : Nat × Nat × Nat) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2))))

theorem strict3 : StrictTotal lt3 where
  irrefl a := by simp [lt3]
  trans a b c h1 h2 := by
    obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b; obtain ⟨c1, c2, c3⟩ := c
    simp [lt3] at *; omega
  total a b hne := by
    obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
    simp [lt3] at *; omega

/-- The first candidate of each fingerprint in a sorted list (`last`: the fingerprint of the
candidate kept last). Later candidates with the same fingerprint take its decision. -/
def firstsAux : Option Nat → List Cand → List Cand
  | _, [] => []
  | last, c :: cs =>
    if last = some c.1 then firstsAux last cs else c :: firstsAux (some c.1) cs

theorem firstsAux_mem :
    ∀ (l : List Cand) (last : Option Nat), Sorted lt3 l →
      (∀ d ∈ l, ∀ y, last = some y → y ≤ d.1) →
      ∀ c, c ∈ firstsAux last l ↔
        c ∈ l ∧ some c.1 ≠ last ∧ ∀ d ∈ l, d.1 = c.1 → d = c ∨ lt3 c d = true
  | [], last, _, _, c => by simp [firstsAux]
  | c0 :: cs, last, hs, hl, c => by
    unfold Sorted at hs
    rw [List.pairwise_cons] at hs
    obtain ⟨h1, h2⟩ := hs
    have h1' : ∀ d ∈ cs, c0.1 ≤ d.1 := by
      intro d hd; have := h1 d hd
      obtain ⟨a1, a2, a3⟩ := c0; obtain ⟨b1, b2, b3⟩ := d
      simp [lt3] at this ⊢; omega
    by_cases hlast : last = some c0.1
    · have e : firstsAux last (c0 :: cs) = firstsAux last cs := by simp [firstsAux, hlast]
      rw [e, firstsAux_mem cs last h2 (fun d hd => hl d (List.mem_cons_of_mem _ hd))]
      subst hlast
      constructor
      · rintro ⟨hc, hne, hmin⟩
        refine ⟨List.mem_cons_of_mem _ hc, hne, fun d hd hdc => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact absurd (by rw [hdc]) hne
        · exact hmin d hd hdc
      · rintro ⟨hc, hne, hmin⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd rfl hne
        · exact ⟨hc, hne, fun d hd hdc => hmin d (List.mem_cons_of_mem _ hd) hdc⟩
    · have e : firstsAux last (c0 :: cs) = c0 :: firstsAux (some c0.1) cs := by
        simp [firstsAux, hlast]
      rw [e, List.mem_cons]
      have ih := firstsAux_mem cs (some c0.1) h2 (fun d hd y hy => by
        simp at hy; subst hy; exact h1' d hd)
      have hlo : ∀ y, last = some y → y ≤ c0.1 := fun y hy => hl c0 (by simp) y hy
      constructor
      · rintro (rfl | hc)
        · refine ⟨by simp, hlast ∘ Eq.symm, fun d hd hdc => ?_⟩
          rcases List.mem_cons.1 hd with rfl | hd
          · exact Or.inl rfl
          · exact Or.inr (h1 d hd)
        · obtain ⟨hc, hne, hmin⟩ := (ih c).1 hc
          have hge := h1' c hc
          refine ⟨List.mem_cons_of_mem _ hc, ?_, fun d hd hdc => ?_⟩
          · intro hh
            have := hlo c.1 hh.symm
            have hne' : c0.1 ≠ c.1 := fun e => hne (by rw [e])
            apply hlast; cases last with
            | none => simp at hh
            | some y => simp at hh; subst hh; simp; omega
          · rcases List.mem_cons.1 hd with rfl | hd
            · exfalso; exact hne (by rw [hdc])
            · exact hmin d hd hdc
      · rintro ⟨hc, hne, hmin⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact Or.inl rfl
        · refine Or.inr ((ih c).2 ⟨hc, ?_, fun d hd hdc => hmin d (List.mem_cons_of_mem _ hd) hdc⟩)
          intro hh
          have := hmin c0 (by simp) (by simp at hh; exact hh.symm)
          rcases this with h | h
          · have hlt := h1 c hc
            rw [h] at hlt; rw [strict3.irrefl] at hlt; cases hlt
          · have := h1 c hc
            have h3 := strict3.trans _ _ _ h this
            rw [strict3.irrefl] at h3; cases h3

theorem exists_group_min :
    ∀ (l : List Cand), Sorted lt3 l → ∀ x, (∃ d ∈ l, d.1 = x) →
      ∃ c ∈ l, c.1 = x ∧ ∀ d ∈ l, d.1 = x → d = c ∨ lt3 c d = true
  | [], _, x, ⟨d, hd, _⟩ => by simp at hd
  | a :: as, hs, x, ⟨d, hd, hdx⟩ => by
    unfold Sorted at hs
    rw [List.pairwise_cons] at hs
    obtain ⟨h1, h2⟩ := hs
    by_cases hax : a.1 = x
    · refine ⟨a, by simp, hax, fun e he _ => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (h1 e he)
    · have hd' : d ∈ as := by
        rcases List.mem_cons.1 hd with rfl | hd
        · exact absurd hdx hax
        · exact hd
      obtain ⟨c, hc, hcx, hmin⟩ := exists_group_min as h2 x ⟨d, hd', hdx⟩
      refine ⟨c, List.mem_cons_of_mem _ hc, hcx, fun e he hex => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd hex hax
      · exact hmin e he hex

/-- The late candidates of a batch: sort by `(fp, position, t)`, keep the first of each fingerprint,
drop those that a run holds (`runs` = the membership test of the runs, `inRuns` or the merge). -/
def lateCands (m : Nat → Bool) (cs : List Cand) : List Cand :=
  (firstsAux none (isort lt3 cs)).filter (fun c => !m c.1)

/-- The late states in the order that phase B stores them: by `(position, t)`; each is
`(position, t, fp)`. -/
def phaseB (m : Nat → Bool) (cs : List Cand) : List Cand :=
  isort lt3 ((lateCands m cs).map (fun c => (c.2.1, c.2.2, c.1)))

/-- What the late state of a fingerprint is: the fingerprint is in no run, and its candidate is the
one with the smallest `(position, t)` among all candidates of that fingerprint. -/
theorem mem_phaseB (m : Nat → Bool) (cs : List Cand) (p t x : Nat) :
    (p, t, x) ∈ phaseB m cs ↔
      m x = false ∧ (x, p, t) ∈ cs ∧
        ∀ d ∈ cs, d.1 = x → d = (x, p, t) ∨ lt3 (x, p, t) d = true := by
  unfold phaseB lateCands
  rw [mem_isort, List.mem_map]
  have key := firstsAux_mem (isort lt3 cs) none (sorted_isort strict3 cs) (by simp)
  constructor
  · rintro ⟨c, hc, he⟩
    obtain ⟨hc, hm⟩ := List.mem_filter.1 hc
    obtain ⟨hc1, _, hc3⟩ := (key c).1 hc
    obtain ⟨c1, c2, c3⟩ := c
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨by simpa using hm, (mem_isort _ _).1 hc1, fun d hd hdx => ?_⟩
    exact hc3 d ((mem_isort _ _).2 hd) hdx
  · rintro ⟨hm, hx, hmin⟩
    refine ⟨(x, p, t), List.mem_filter.2 ⟨(key _).2 ⟨(mem_isort _ _).2 hx, by simp, fun d hd hdx => ?_⟩, by simpa using hm⟩, rfl⟩
    exact hmin d ((mem_isort _ _).1 hd) hdx

/-- The late states are stored in `(position, t)` order. -/
theorem phaseB_sorted (m : Nat → Bool) (cs : List Cand) : Sorted lt3 (phaseB m cs) :=
  sorted_isort strict3 _

/-- The stored order and the chosen parent do not depend on the arrival order of the candidates in
the batch. (Candidates reach the confirm pass from the buffers of the workers in any order,
`join_candidates`, `seen_candidates.rs:170-300`.) -/
theorem phaseB_perm (m : Nat → Bool) {cs cs' : List Cand} (h : cs.Perm cs') :
    phaseB m cs = phaseB m cs' := by
  unfold phaseB lateCands
  rw [isort_perm strict3 h]

/-- The fingerprints of the late states are the batch's fingerprints that are in no run, as the
set-level confirm pass (`newOf`, `mem_late`) says. -/
theorem phaseB_fps (m : Nat → Bool) (cs : List Cand) (x : Nat) :
    (∃ p t, (p, t, x) ∈ phaseB m cs) ↔ x ∈ newOf m (cs.map (fun c => c.1)) := by
  rw [mem_newOf]
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨hm, hx, _⟩ := (mem_phaseB m cs p t x).1 h
    exact ⟨List.mem_map.2 ⟨_, hx, rfl⟩, hm⟩
  · rintro ⟨hx, hm⟩
    obtain ⟨d, hd, hdx⟩ := List.mem_map.1 hx
    obtain ⟨c, hc, hcx, hmin⟩ := exists_group_min (isort lt3 cs) (sorted_isort strict3 cs) x
      ⟨d, (mem_isort _ _).2 hd, hdx⟩
    obtain ⟨c1, c2, c3⟩ := c
    simp only at hcx; subst hcx
    refine ⟨c2, c3, (mem_phaseB m cs c2 c3 c1).2 ⟨hm, (mem_isort _ _).1 hc, fun e he hex => ?_⟩⟩
    exact hmin e ((mem_isort _ _).2 he) hex

/-- A fingerprint has at most one late state: its smallest candidate. -/
theorem phaseB_unique (m : Nat → Bool) (cs : List Cand) {p t p' t' x : Nat}
    (h : (p, t, x) ∈ phaseB m cs) (h' : (p', t', x) ∈ phaseB m cs) : p = p' ∧ t = t' := by
  obtain ⟨_, hx, hmin⟩ := (mem_phaseB m cs p t x).1 h
  obtain ⟨_, hx', hmin'⟩ := (mem_phaseB m cs p' t' x).1 h'
  rcases hmin _ hx' rfl with e | l1
  · simp at e; exact ⟨e.1.symm, e.2.symm⟩
  rcases hmin' _ hx rfl with e | l2
  · simp at e; exact ⟨e.1, e.2⟩
  have := strict3.trans _ _ _ l1 l2
  rw [strict3.irrefl] at this; cases this

end Late

/-! ## Item F: a failed move or sweep

Rust: `move_seen_with` (`src/explore/seen_disk.rs:301`) and `publish_flat` (`seen_flat_sweep.rs:197`).
* A failure of the move (a refused reservation, a stop, a write error before the runs are listed)
  leaves the seen set in RAM: the function returns before `seen_disk.on` is set (:340-345).
* A failure of a sweep before `list_runs` (`seen_recent.rs:225`) discards the private files: the
  state is unchanged (`interrupt` in `move.tal`, "Before listing, discard new private files").
* A failure after listing, in the rebuild of R (`flat_retain_bounded` / `release_recent`,
  `seen_flat_sweep.rs:234-244`, the `sweep-rebuild` fault): the new runs stay listed and their pins
  stay in R. R and the runs then overlap (`failed_rebuild_keeps_listed_batch` in `move.tal`; "overlap
  kept through a failed move" in `confirm_commit.tal`). The search then stops. -/

section Failure
variable {Fp : Type} [DecidableEq Fp] {partOf : Fp → Nat} {P : Nat}

/-- The state after a sweep that failed after listing its runs: the runs are listed, R is as it was. -/
def sweepOverlap (partOf : Fp → Nat) (P : Nat) (d : Disk Fp) : Disk Fp :=
  { d with runs := d.runs ++ sweepRuns partOf P d.pinned }

/-- The invariant that survives the overlap: `Inv` without "a pinned entry is in no run". -/
structure InvW (partOf : Fp → Nat) (d : Disk Fp) : Prop where
  part_ok : ∀ r ∈ d.runs, ∀ x ∈ r.2, partOf x = r.1
  cached_in_runs : ∀ x ∈ d.cached, inRuns partOf d.runs x = true
  pinned_nodup : d.pinned.Nodup
  runs_nodup : (runsU d.runs).Nodup

theorem inRuns_sweepRuns (hP : ∀ x, partOf x < P) (t : List Fp) (x : Fp) :
    inRuns partOf (sweepRuns partOf P t) x = true ↔ x ∈ t := by
  rw [inRuns_iff_mem partOf _ (sweepRuns_part partOf t P), mem_sweepRuns]
  simp [hP]

theorem inRuns_append (a b : List (Nat × List Fp)) (x : Fp) :
    inRuns partOf (a ++ b) x = true ↔ inRuns partOf a x = true ∨ inRuns partOf b x = true := by
  simp [inRuns, List.any_append]

theorem overlap_inv (_hP : ∀ x, partOf x < P) {d : Disk Fp} (h : Inv partOf d) :
    InvW partOf (sweepOverlap partOf P d) := by
  have hpart : ∀ r ∈ d.runs ++ sweepRuns partOf P d.pinned, ∀ x ∈ r.2, partOf x = r.1 := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h.part_ok r hr
    · exact sweepRuns_part partOf d.pinned P r hr
  refine ⟨hpart, ?_, h.pinned_nodup, ?_⟩
  · intro x hx
    show inRuns partOf (d.runs ++ sweepRuns partOf P d.pinned) x = true
    exact (inRuns_append _ _ x).2 (Or.inl (h.cached_in_runs x hx))
  · show (runsU (d.runs ++ sweepRuns partOf P d.pinned)).Nodup
    rw [runsU_append, List.nodup_append]
    refine ⟨h.runs_nodup, nodup_sweepRuns partOf d.pinned h.pinned_nodup P, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := (inRuns_iff_mem partOf d.runs h.part_ok a).2 ha
    have hb' : a ∈ d.pinned := ((mem_sweepRuns partOf d.pinned P a).1 hb).1
    rw [h.pinned_new a hb'] at h1
    cases h1

/-- After a failed rebuild the stored set is the same. -/
theorem overlap_stored (hP : ∀ x, partOf x < P) (d : Disk Fp) (x : Fp) :
    stored partOf (sweepOverlap partOf P d) x = stored partOf d x := by
  apply Bool.eq_iff_iff.2
  simp only [stored, sweepOverlap, Bool.or_eq_true, decide_eq_true_eq, inRuns_append,
    inRuns_sweepRuns hP]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- After a failed rebuild every lookup answers as before. -/
theorem overlap_check (hP : ∀ x, partOf x < P) (d : Disk Fp) (x : Fp) :
    check partOf (sweepOverlap partOf P d) x = check partOf d x := by
  apply Bool.eq_iff_iff.2
  simp only [check, held, sweepOverlap, Bool.or_eq_true, decide_eq_true_eq, inRuns_append,
    inRuns_sweepRuns hP]
  constructor
  · rintro ((h | h) | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- A batch after the failure gives the same late states as without it. -/
theorem overlap_late (hP : ∀ x, partOf x < P) (d : Disk Fp) (batch : List Fp) :
    late partOf (sweepOverlap partOf P d) batch = late partOf d batch := by
  unfold late
  have hh : ∀ c, held (sweepOverlap partOf P d) c = held d c := fun c => rfl
  simp only [hh]
  apply newOf_congr_on
  intro c hc
  have hnh : held d c = false := by simpa using (List.mem_filter.1 hc).2
  apply Bool.eq_iff_iff.2
  simp only [sweepOverlap, inRuns_append, inRuns_sweepRuns hP]
  have : c ∉ d.pinned := (held_false_iff.1 hnh).1
  simp [this]

/-- The failure leaves a state that answers every lookup as before, still has no repeated
fingerprint in the runs and R, and takes a later batch as before. -/
theorem overlap_admit_stored (hP : ∀ x, partOf x < P) {d : Disk Fp} (h : Inv partOf d)
    (batch : List Fp) (x : Fp) :
    stored partOf (admit partOf (sweepOverlap partOf P d) batch) x = true ↔
      stored partOf d x = true ∨ x ∈ batch := by
  rw [← admit_stored h batch x]
  have e : late partOf { d with runs := d.runs ++ sweepRuns partOf P d.pinned } batch =
      late partOf d batch := overlap_late hP d batch
  simp only [stored, admit, sweepOverlap, e, Bool.or_eq_true, decide_eq_true_eq, inRuns_append,
    inRuns_sweepRuns hP, List.mem_append]
  constructor
  · rintro ((h | h) | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)

end Failure

/-! ## Item G: exact mode, with a collision map

In exact mode the seen set holds the states (their key bytes), and two distinct states can have one
fingerprint (`src/explore/visited.rs`, `seen_exact.rs`; `collide` in `confirm_commit.tal`). The
protocol above is generic in the type of the stored items: instantiate it with `St` (states, decidable
equality) and `partOf s := part (fpOf s)`. Runs then hold states and are looked up by state equality;
the partition and the filter use only the fingerprint `fpOf`. Every theorem of this file holds for
the states: in particular the move keeps the set of states, and two states with one fingerprint are
two stored states. -/

section Exact
variable {St : Type} [DecidableEq St] (fpOf : St → Nat) (part : Nat → Nat)

/-- Partition of a state: the partition of its fingerprint. -/
def partSt (s : St) : Nat := part (fpOf s)

/-- The filter of exact mode hashes the fingerprint of the state. -/
def hasherSt (hs : Hasher Nat) : Hasher St := ⟨fun s => hs.blk (fpOf s), fun s => hs.bits (fpOf s)⟩

/-- The move keeps the set of STATES (not only of fingerprints). -/
theorem exact_move_union {P : Nat} (hP : ∀ n, part n < P) (table : List St) (s : St) :
    s ∈ runsU (move (partSt fpOf part) P table).runs ∨ s ∈ (move (partSt fpOf part) P table).pinned ↔
      s ∈ table :=
  move_union (partOf := partSt fpOf part) (fun s => hP (fpOf s)) table s

/-- Two distinct states with one fingerprint, neither stored: both are late states, once each. -/
theorem exact_collision_both_late (d : Disk St) (hi : Inv (partSt fpOf part) d)
    {s s' : St} (hne : s ≠ s') (hfp : fpOf s = fpOf s')
    (hs : stored (partSt fpOf part) d s = false) (hs' : stored (partSt fpOf part) d s' = false) :
    s ∈ late (partSt fpOf part) d [s, s', s] ∧ s' ∈ late (partSt fpOf part) d [s, s', s] ∧
      (late (partSt fpOf part) d [s, s', s]).Nodup := by
  have _ := hne; have _ := hfp
  refine ⟨(mem_late hi _ s).2 ⟨by simp, hs⟩, (mem_late hi _ s').2 ⟨by simp, hs'⟩, nodup_late d _⟩

end Exact

/-! ## Item E: state IDs through the move

The change of the seen files (`src/explore/seen_ids.rs`, `seen_runs.rs`, `seen_flat_sweep.rs`, `seen_disk.rs`;
model `tests/self/seen_files/run_ids.tal`): a state keeps the ID that it was given when it was stored.
R holds `Pinned(id)`; a sweep writes `(fingerprint, ID)` pairs to runs of kind 2 or 4; the move
writes the table's states with their row IDs; merges copy the entries; `SearchIds::lookup`
(`seen_ids.rs:39`) asks R's pinned entries first (`recent_pinned_id`), then the runs of the partition.
A cached entry of R holds no ID. Here an entry is `(fingerprint, ID)`. -/

section Ids
variable {Fp : Type} [DecidableEq Fp] (partOf : Fp → Nat) (P : Nat)

/-- The seen set with IDs: runs and pinned entries hold `(fingerprint, ID)`; `nextId` is the next
ID that phase B gives (`next_id` in `run_ids.tal`). -/
structure IDisk (Fp : Type) where
  runs : List (Nat × List (Fp × Nat))
  pinned : List (Fp × Nat)
  cached : List Fp
  nextId : Nat

/-- The partition of an entry is that of its fingerprint. -/
def pe (e : Fp × Nat) : Nat := partOf e.1

/-- All entries: R's pinned entries and the entries of the runs. -/
def entries (d : IDisk Fp) : List (Fp × Nat) := d.pinned ++ runsU d.runs

/-- The same state without IDs: the model of the rest of this file. -/
def IDisk.plain (d : IDisk Fp) : Disk Fp :=
  ⟨d.runs.map (fun r => (r.1, r.2.map Prod.fst)), d.pinned.map Prod.fst, d.cached⟩

/-- The new states get the next IDs in order (`store_late`, `seen_late.rs:331`; `next_id` in
`run_ids.tal`). -/
def numbered : Nat → List Fp → List (Fp × Nat)
  | _, [] => []
  | n, x :: xs => (x, n) :: numbered (n + 1) xs

/-- Phase B: the late states are numbered and pinned in R. -/
def admitI (d : IDisk Fp) (batch : List Fp) : IDisk Fp :=
  let L := late partOf d.plain batch
  { d with pinned := d.pinned ++ numbered d.nextId L, nextId := d.nextId + L.length }

/-- A sweep copies the pinned entries, with their IDs, to runs; R keeps cache entries without IDs. -/
def sweepI (keep : Fp → Bool) (d : IDisk Fp) : IDisk Fp :=
  { d with runs := d.runs ++ sweepRuns (pe partOf) P d.pinned, pinned := [],
           cached := (d.pinned.map Prod.fst ++ d.cached).filter keep }

/-- The move: the table's states, each with its ID (its row), are the first runs. -/
def moveI (table : List (Fp × Nat)) (next : Nat) : IDisk Fp :=
  { runs := sweepRuns (pe partOf) P table, pinned := [], cached := [], nextId := next }

/-- The lookup of an ID (`SearchIds::lookup`, `seen_ids.rs:39`): R's pinned entries, then the runs of
the partition of the fingerprint. -/
def lookupId (d : IDisk Fp) (x : Fp) : Option Nat :=
  ((d.pinned ++ ((d.runs.filter (fun r => r.1 == partOf x)).flatMap (fun r => r.2))).filterMap
    (fun e => if e.1 = x then some e.2 else none)).head?

theorem numbered_map_fst : ∀ (n : Nat) (L : List Fp), (numbered n L).map Prod.fst = L
  | _, [] => rfl
  | n, x :: xs => by simp [numbered, numbered_map_fst (n + 1) xs]

theorem mem_numbered : ∀ (n : Nat) (L : List Fp) (e : Fp × Nat),
    e ∈ numbered n L → e.1 ∈ L ∧ n ≤ e.2 ∧ e.2 < n + L.length
  | _, [], e, h => by simp [numbered] at h
  | n, x :: xs, e, h => by
    simp only [numbered, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2, h3⟩ := mem_numbered (n + 1) xs e h
      refine ⟨List.mem_cons_of_mem _ h1, by omega, ?_⟩
      simp; omega

theorem numbered_exists : ∀ (n : Nat) (L : List Fp) (x : Fp), x ∈ L → ∃ i, (x, i) ∈ numbered n L
  | _, [], x, h => by simp at h
  | n, y :: ys, x, h => by
    by_cases hxy : x = y
    · subst hxy; exact ⟨n, by simp [numbered]⟩
    · have : x ∈ ys := by simpa [hxy] using h
      obtain ⟨i, hi⟩ := numbered_exists (n + 1) ys x this
      exact ⟨i, by simp [numbered, hi]⟩

theorem numbered_functional : ∀ (n : Nat) (L : List Fp), L.Nodup →
    ∀ e ∈ numbered n L, ∀ e' ∈ numbered n L, e.1 = e'.1 → e.2 = e'.2
  | _, [], _, e, he, _, _, _ => by simp [numbered] at he
  | n, y :: ys, hnd, e, he, e', he', h => by
    rw [List.nodup_cons] at hnd
    simp only [numbered, List.mem_cons] at he he'
    rcases he with rfl | he <;> rcases he' with rfl | he'
    · rfl
    · exfalso; have h1 := (mem_numbered _ _ _ he').1; simp at h; exact hnd.1 (h ▸ h1)
    · exfalso; have h1 := (mem_numbered _ _ _ he).1; simp at h; exact hnd.1 (h ▸ h1)
    · exact numbered_functional (n + 1) ys hnd.2 e (by simp [he]) e' (by simp [he']) h
      |> fun x => x

theorem numbered_injective : ∀ (n : Nat) (L : List Fp), L.Nodup →
    ∀ e ∈ numbered n L, ∀ e' ∈ numbered n L, e.2 = e'.2 → e.1 = e'.1
  | _, [], _, e, he, _, _, _ => by simp [numbered] at he
  | n, y :: ys, hnd, e, he, e', he', h => by
    rw [List.nodup_cons] at hnd
    simp only [numbered, List.mem_cons] at he he'
    rcases he with rfl | he <;> rcases he' with rfl | he'
    · rfl
    · exfalso; have := (mem_numbered _ _ _ he').2.1; simp at h; omega
    · exfalso; have := (mem_numbered _ _ _ he).2.1; simp at h; omega
    · exact numbered_injective (n + 1) ys hnd.2 e (by simp [he]) e' (by simp [he']) h

end Ids


section Ids2
variable {Fp : Type} [DecidableEq Fp] {partOf : Fp → Nat} {P : Nat}

theorem plain_sweepRuns (partOf : Fp → Nat) (t : List (Fp × Nat)) :
    ∀ (P : Nat), (sweepRuns (pe partOf) P t).map (fun r => (r.1, r.2.map Prod.fst)) =
      sweepRuns partOf P (t.map Prod.fst)
  | 0 => by simp [sweepRuns]
  | q + 1 => by
    have ih := plain_sweepRuns partOf t q
    have hf : (t.map Prod.fst).filter (fun x => partOf x == q) =
        (t.filter (fun e => pe partOf e == q)).map Prod.fst := by
      rw [List.filter_map]; rfl
    simp only [sweepRuns, List.map_append, ih, hf]
    split
    · rename_i h
      simp only [List.isEmpty_map, h]
      simp
    · rename_i h
      simp only [List.isEmpty_map, h]
      simp

theorem plain_sweepI (keep : Fp → Bool) (d : IDisk Fp) :
    (sweepI partOf P keep d).plain = sweep partOf P keep d.plain := by
  simp [sweepI, IDisk.plain, sweep, List.map_append, plain_sweepRuns]

theorem plain_admitI (d : IDisk Fp) (batch : List Fp) :
    (admitI partOf d batch).plain = admit partOf d.plain batch := by
  simp [admitI, IDisk.plain, admit, List.map_append, numbered_map_fst]

theorem plain_moveI (table : List (Fp × Nat)) (next : Nat) :
    (moveI partOf P table next).plain = move partOf P (table.map Prod.fst) := by
  simp [moveI, IDisk.plain, move, plain_sweepRuns]

/-- The invariant of the IDs: each fingerprint has one ID, no two fingerprints share one, every ID
is below `nextId`, runs hold entries of their partition, and the plain seen set is sound. -/
structure IdInv (partOf : Fp → Nat) (d : IDisk Fp) : Prop where
  part_ok : ∀ r ∈ d.runs, ∀ e ∈ r.2, partOf e.1 = r.1
  functional : ∀ e ∈ entries d, ∀ e' ∈ entries d, e.1 = e'.1 → e.2 = e'.2
  injective : ∀ e ∈ entries d, ∀ e' ∈ entries d, e.2 = e'.2 → e.1 = e'.1
  bounded : ∀ e ∈ entries d, e.2 < d.nextId
  plain : Inv partOf d.plain

theorem mem_entries (d : IDisk Fp) (e : Fp × Nat) :
    e ∈ entries d ↔ e ∈ d.pinned ∨ ∃ r ∈ d.runs, e ∈ r.2 := by
  simp [entries, mem_runsU]

theorem entries_stored {d : IDisk Fp} (h : IdInv partOf d) {e : Fp × Nat} (he : e ∈ entries d) :
    stored partOf d.plain e.1 = true := by
  rw [mem_entries] at he
  simp only [stored, Bool.or_eq_true, decide_eq_true_eq]
  rcases he with he | ⟨r, hr, he⟩
  · exact Or.inl (List.mem_map.2 ⟨e, he, rfl⟩)
  · right
    rw [inRuns_iff]
    exact ⟨(r.1, r.2.map Prod.fst), List.mem_map.2 ⟨r, hr, rfl⟩, (h.part_ok r hr e he).symm,
      List.mem_map.2 ⟨e, he, rfl⟩⟩

/-- Under the invariant, the lookup finds an ID exactly for the entries that exist. -/
theorem lookupId_iff {d : IDisk Fp} (h : IdInv partOf d) (x : Fp) (i : Nat) :
    lookupId partOf d x = some i ↔ (x, i) ∈ entries d := by
  have hmem : ∀ e : Fp × Nat, e.1 = x →
      (e ∈ d.pinned ++ ((d.runs.filter (fun r => r.1 == partOf x)).flatMap (fun r => r.2)) ↔
        e ∈ entries d) := by
    intro e he
    rw [mem_entries]
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, beq_iff_eq]
    constructor
    · rintro (h1 | ⟨r, ⟨hr, _⟩, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨r, hr, h2⟩
    · rintro (h1 | ⟨r, hr, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨r, ⟨hr, by rw [← h.part_ok r hr e h2, he]⟩, h2⟩
  have hL : ∀ j, j ∈ ((d.pinned ++ ((d.runs.filter (fun r => r.1 == partOf x)).flatMap (fun r => r.2))).filterMap
      (fun e => if e.1 = x then some e.2 else none)) ↔ (x, j) ∈ entries d := by
    intro j
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨e, he, hj⟩
      by_cases hx : e.1 = x
      · simp [hx] at hj
        have : e = (x, j) := Prod.ext hx hj
        subst this
        exact (hmem _ rfl).1 he
      · simp [hx] at hj
    · intro hj
      exact ⟨(x, j), (hmem _ rfl).2 hj, by simp⟩
  unfold lookupId
  constructor
  · intro hs
    exact (hL i).1 (List.mem_of_mem_head? hs)
  · intro he
    have hi := (hL i).2 he
    cases hl : ((d.pinned ++ ((d.runs.filter (fun r => r.1 == partOf x)).flatMap (fun r => r.2))).filterMap
      (fun e => if e.1 = x then some e.2 else none)) with
    | nil => rw [hl] at hi; simp at hi
    | cons a t =>
      rw [hl] at hi
      have ha : a ∈ (a :: t) := by simp
      have := (hL a).1 (hl ▸ ha)
      have := h.functional _ this _ he rfl
      simp at this ⊢; exact this

end Ids2


section Ids3
variable {Fp : Type} [DecidableEq Fp] {partOf : Fp → Nat} {P : Nat}

theorem sweepI_entries (hP : ∀ x, partOf x < P) (keep : Fp → Bool) (d : IDisk Fp)
    (e : Fp × Nat) : e ∈ entries (sweepI partOf P keep d) ↔ e ∈ entries d := by
  have hn : e ∈ runsU (sweepRuns (pe partOf) P d.pinned) ↔ e ∈ d.pinned := by
    rw [mem_sweepRuns]; simp [pe, hP]
  simp only [entries, sweepI, List.nil_append, runsU_append, List.mem_append, hn]
  exact or_comm

theorem sweepI_inv (hP : ∀ x, partOf x < P) (keep : Fp → Bool) {d : IDisk Fp}
    (h : IdInv partOf d) : IdInv partOf (sweepI partOf P keep d) := by
  have hE := sweepI_entries hP keep d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr e he
    rcases List.mem_append.1 hr with hr | hr
    · exact h.part_ok r hr e he
    · exact sweepRuns_part (pe partOf) d.pinned P r hr e he
  · intro e he e' he' hee
    exact h.functional e ((hE e).1 he) e' ((hE e').1 he') hee
  · intro e he e' he' hee
    exact h.injective e ((hE e).1 he) e' ((hE e').1 he') hee
  · intro e he
    exact h.bounded e ((hE e).1 he)
  · rw [plain_sweepI]; exact sweep_inv hP keep h.plain

theorem admitI_entries (d : IDisk Fp) (batch : List Fp) (e : Fp × Nat) :
    e ∈ entries (admitI partOf d batch) ↔
      e ∈ entries d ∨ e ∈ numbered d.nextId (late partOf d.plain batch) := by
  simp only [entries, admitI, List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)

theorem admitI_inv {d : IDisk Fp} (h : IdInv partOf d) (batch : List Fp) :
    IdInv partOf (admitI partOf d batch) := by
  have hE := admitI_entries (partOf := partOf) d batch
  have hnd := nodup_late (partOf := partOf) d.plain batch
  have hun : ∀ x ∈ late partOf d.plain batch, stored partOf d.plain x = false :=
    fun x hx => ((mem_late h.plain batch x).1 hx).2
  have hold : ∀ e ∈ entries d, ∀ e' ∈ numbered d.nextId (late partOf d.plain batch),
      e.1 ≠ e'.1 := by
    intro e he e' he' hee
    have h1 := entries_stored h he
    have h2 := hun e'.1 (mem_numbered _ _ _ he').1
    rw [← hee, h1] at h2
    cases h2
  refine ⟨h.part_ok, ?_, ?_, ?_, ?_⟩
  · intro e he e' he' hee
    rcases (hE e).1 he with a | a <;> rcases (hE e').1 he' with b | b
    · exact h.functional e a e' b hee
    · exact absurd hee (hold e a e' b)
    · exact absurd hee.symm (hold e' b e a)
    · exact numbered_functional _ _ hnd e a e' b hee
  · intro e he e' he' hee
    rcases (hE e).1 he with a | a <;> rcases (hE e').1 he' with b | b
    · exact h.injective e a e' b hee
    · exfalso; have := h.bounded e a; have := (mem_numbered _ _ _ b).2.1; omega
    · exfalso; have := h.bounded e' b; have := (mem_numbered _ _ _ a).2.1; omega
    · exact numbered_injective _ _ hnd e a e' b hee
  · intro e he
    rcases (hE e).1 he with a | a
    · have := h.bounded e a; show e.2 < d.nextId + _; omega
    · have := (mem_numbered _ _ _ a).2.2; exact this
  · rw [plain_admitI]; exact admit_inv h.plain batch

theorem moveI_inv (hP : ∀ x, partOf x < P) (table : List (Fp × Nat)) (next : Nat)
    (hnd : (table.map Prod.fst).Nodup)
    (hf : ∀ e ∈ table, ∀ e' ∈ table, e.1 = e'.1 → e.2 = e'.2)
    (hi : ∀ e ∈ table, ∀ e' ∈ table, e.2 = e'.2 → e.1 = e'.1)
    (hb : ∀ e ∈ table, e.2 < next) : IdInv partOf (moveI partOf P table next) := by
  have hE : ∀ e, e ∈ entries (moveI partOf P table next) ↔ e ∈ table := by
    intro e
    simp only [entries, moveI, List.nil_append]
    rw [mem_sweepRuns]; simp [pe, hP]
  refine ⟨fun r hr e he => sweepRuns_part (pe partOf) table P r hr e he, ?_, ?_, ?_, ?_⟩
  · intro e he e' he' hee; exact hf e ((hE e).1 he) e' ((hE e').1 he') hee
  · intro e he e' he' hee; exact hi e ((hE e).1 he) e' ((hE e').1 he') hee
  · intro e he; exact hb e ((hE e).1 he)
  · rw [plain_moveI]; exact move_inv hnd

/-- A merge copies the entries: whatever rewriting of the runs keeps the entries (as a rearrangement)
and the partitions keeps every ID. (The mutants of `run_ids.tal` number the merged entries by place.) -/
theorem merge_keeps_ids {d : IDisk Fp} (h : IdInv partOf d) (runs' : List (Nat × List (Fp × Nat)))
    (hperm : (runsU runs').Perm (runsU d.runs))
    (hpart : ∀ r ∈ runs', ∀ e ∈ r.2, partOf e.1 = r.1)
    (hcache : ∀ x ∈ d.cached, inRuns partOf (runs'.map (fun r => (r.1, r.2.map Prod.fst))) x = true) :
    IdInv partOf { d with runs := runs' } ∧
      ∀ x i, lookupId partOf { d with runs := runs' } x = some i ↔ lookupId partOf d x = some i := by
  have hE : ∀ e, e ∈ entries { d with runs := runs' } ↔ e ∈ entries d := by
    intro e
    simp only [entries, List.mem_append]
    rw [hperm.mem_iff]
  have hpl : runsU (runs'.map (fun r => (r.1, r.2.map Prod.fst))) = (runsU runs').map Prod.fst := by
    simp [runsU, List.map_flatMap, List.flatMap_map]
  have hpl0 : runsU (d.runs.map (fun r => (r.1, r.2.map Prod.fst))) = (runsU d.runs).map Prod.fst := by
    simp [runsU, List.map_flatMap, List.flatMap_map]
  have hinv : IdInv partOf { d with runs := runs' } := by
    refine ⟨hpart, ?_, ?_, ?_, ?_⟩
    · intro e he e' he' hee; exact h.functional e ((hE e).1 he) e' ((hE e').1 he') hee
    · intro e he e' he' hee; exact h.injective e ((hE e).1 he) e' ((hE e').1 he') hee
    · intro e he; exact h.bounded e ((hE e).1 he)
    · refine ⟨?_, hcache, h.plain.pinned_nodup, ?_, ?_⟩
      · intro r hr x hx
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact hpart r0 hr0 e he
      · intro x hx
        have h0 := h.plain.pinned_new x hx
        show inRuns partOf (runs'.map (fun r => (r.1, r.2.map Prod.fst))) x = false
        cases hh : inRuns partOf (runs'.map (fun r => (r.1, r.2.map Prod.fst))) x
        · rfl
        · exfalso
          rw [inRuns_iff_mem partOf _ (fun r hr y hy => by
            obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
            obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
            exact hpart r0 hr0 e he), hpl] at hh
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hh
          have : inRuns partOf d.plain.runs e.1 = true := by
            rw [inRuns_iff_mem partOf _ h.plain.part_ok]
            show e.1 ∈ runsU (d.runs.map (fun r => (r.1, r.2.map Prod.fst)))
            rw [hpl0]; exact List.mem_map.2 ⟨e, hperm.mem_iff.1 he, rfl⟩
          rw [h0] at this; cases this
      · show (runsU (runs'.map (fun r => (r.1, r.2.map Prod.fst)))).Nodup
        rw [hpl]
        have this : (runsU (d.runs.map (fun r => (r.1, r.2.map Prod.fst)))).Nodup :=
          h.plain.runs_nodup
        rw [hpl0] at this
        exact (hperm.map Prod.fst).nodup_iff.2 this
  refine ⟨hinv, fun x i => ?_⟩
  rw [lookupId_iff hinv, lookupId_iff h, hE]

end Ids3


section Ids4
variable {Fp : Type} [DecidableEq Fp] {partOf : Fp → Nat} {P : Nat}

/-- Events after the move, on the seen set with IDs (the same events as `Op`). -/
def Op.applyI (partOf : Fp → Nat) (P : Nat) : Op Fp → IDisk Fp → IDisk Fp
  | .batch b, d => admitI partOf d b
  | .sweepR k, d => sweepI partOf P k d

def applyOpsI (partOf : Fp → Nat) (P : Nat) (ops : List (Op Fp)) (d : IDisk Fp) : IDisk Fp :=
  ops.foldl (fun d o => o.applyI partOf P d) d

theorem plain_applyI (o : Op Fp) (d : IDisk Fp) :
    (o.applyI partOf P d).plain = o.apply P partOf d.plain := by
  cases o with
  | batch b => exact plain_admitI d b
  | sweepR k => exact plain_sweepI k d

theorem plain_applyOpsI :
    ∀ (ops : List (Op Fp)) (d : IDisk Fp),
      (applyOpsI partOf P ops d).plain = applyOps P partOf ops d.plain
  | [], d => rfl
  | o :: ops, d => by
    show (applyOpsI partOf P ops (o.applyI partOf P d)).plain = applyOps P partOf ops (o.apply P partOf d.plain)
    rw [plain_applyOpsI ops, plain_applyI]

theorem Op_step_ids (hP : ∀ x, partOf x < P) (o : Op Fp) {d : IDisk Fp} (h : IdInv partOf d) :
    IdInv partOf (o.applyI partOf P d) ∧ ∀ e ∈ entries d, e ∈ entries (o.applyI partOf P d) := by
  cases o with
  | batch b =>
    exact ⟨admitI_inv h b, fun e he => (admitI_entries d b e).2 (Or.inl he)⟩
  | sweepR k =>
    exact ⟨sweepI_inv hP k h, fun e he => (sweepI_entries hP k d e).2 he⟩

theorem applyOpsI_ids (hP : ∀ x, partOf x < P) :
    ∀ (ops : List (Op Fp)) (d : IDisk Fp), IdInv partOf d →
      IdInv partOf (applyOpsI partOf P ops d) ∧
      ∀ e ∈ entries d, e ∈ entries (applyOpsI partOf P ops d)
  | [], d, h => ⟨h, fun e he => he⟩
  | o :: ops, d, h => by
    obtain ⟨h1, m1⟩ := Op_step_ids hP o h
    obtain ⟨h2, m2⟩ := applyOpsI_ids hP ops _ h1
    exact ⟨h2, fun e he => m2 e (m1 e he)⟩

/-- A stored fingerprint has an entry, so it has an ID. -/
theorem stored_has_entry {d : IDisk Fp} {x : Fp} (hs : stored partOf d.plain x = true) :
    ∃ i, (x, i) ∈ entries d := by
  simp only [stored, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | hs
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    exact ⟨e.2, (mem_entries d (e.1, e.2)).2 (Or.inl he)⟩
  · obtain ⟨r', hr', _, hx⟩ := (inRuns_iff partOf _ x).1 hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact ⟨e.2, (mem_entries d (e.1, e.2)).2 (Or.inr ⟨r, hr, he⟩)⟩

/-- Statement E: after the move with the IDs of the table's rows, and any sequence of batches and
sweeps of R:
(a) every state of the table has the ID of its row;
(b) every state that a batch offered has an ID (the states stored since got the IDs from `nextId`);
(c) the IDs are never reassigned: no two fingerprints share an ID, and every ID is below `nextId`;
(d) an ID that the lookup returned at any time is returned again after any later events. -/
theorem ids_after_move (hP : ∀ x, partOf x < P) (table : List (Fp × Nat)) (next : Nat)
    (hnd : (table.map Prod.fst).Nodup)
    (hf : ∀ e ∈ table, ∀ e' ∈ table, e.1 = e'.1 → e.2 = e'.2)
    (hi : ∀ e ∈ table, ∀ e' ∈ table, e.2 = e'.2 → e.1 = e'.1)
    (hb : ∀ e ∈ table, e.2 < next) (ops : List (Op Fp)) :
    let d := applyOpsI partOf P ops (moveI partOf P table next)
    IdInv partOf d ∧
    (∀ e ∈ table, lookupId partOf d e.1 = some e.2) ∧
    (∀ x ∈ addedOps ops, ∃ i, lookupId partOf d x = some i) ∧
    (∀ x y i, lookupId partOf d x = some i → lookupId partOf d y = some i → x = y) ∧
    (∀ x i, lookupId partOf d x = some i → i < d.nextId) := by
  intro d
  have h0 := moveI_inv hP table next hnd hf hi hb
  obtain ⟨hd, hmono⟩ := applyOpsI_ids hP ops _ h0
  have hE0 : ∀ e ∈ table, e ∈ entries (moveI partOf P table next) := by
    intro e he
    simp only [entries, moveI, List.nil_append]
    rw [mem_runsU]
    have : e ∈ runsU (sweepRuns (pe partOf) P table) := by
      rw [mem_sweepRuns]; simp [pe, hP, he]
    exact (mem_runsU _ _).1 this
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact (lookupId_iff hd _ _).2 (hmono e (hE0 e he))
  · intro x hx
    have hst := (stored_applyOps hP ops (move_inv (partOf := partOf) (P := P) hnd) x)
    have hpl : (applyOpsI partOf P ops (moveI partOf P table next)).plain =
        applyOps P partOf ops (move partOf P (table.map Prod.fst)) := by
      rw [plain_applyOpsI, plain_moveI]
    have : stored partOf d.plain x = true := by
      show stored partOf (applyOpsI partOf P ops (moveI partOf P table next)).plain x = true
      rw [hpl]
      exact (hst).2 (Or.inr hx)
    obtain ⟨i, hi'⟩ := stored_has_entry this
    exact ⟨i, (lookupId_iff hd _ _).2 hi'⟩
  · intro x y i hx hy
    have a := (lookupId_iff hd _ _).1 hx
    have b := (lookupId_iff hd _ _).1 hy
    exact hd.injective _ a _ b rfl
  · intro x i hx
    exact hd.bounded _ ((lookupId_iff hd _ _).1 hx)

/-- An ID that was returned stays: no event changes it. -/
theorem ids_kept (hP : ∀ x, partOf x < P) (ops : List (Op Fp)) {d : IDisk Fp}
    (h : IdInv partOf d) {x : Fp} {i : Nat} (hx : lookupId partOf d x = some i) :
    lookupId partOf (applyOpsI partOf P ops d) x = some i := by
  obtain ⟨hd, hmono⟩ := applyOpsI_ids hP ops d h
  exact (lookupId_iff hd _ _).2 (hmono _ ((lookupId_iff h _ _).1 hx))

end Ids4

/-! ## Round 3, item A: concurrency

Workers are threads that each process their own parents. The shared state is R (and its table `tab`),
guarded by a shard lock: each claim is ONE atomic step (`FlatSeen::admit_claim`,
`src/explore/visited/flat.rs:~300-400`, the whole body runs under `self.shard(fp).lock()`).
Claims on different fingerprints touch different entries, so the model keeps R as a map from a
fingerprint to its entry. An execution is any list of events; the claims of one chunk are any shuffle
of the workers' own lists (`Shuffle`, copied from `DiscoveryOrder.lean` (the discovery order proof), with a
proof that it is a permutation); the chunk join (every worker parked) is an event between chunks.
The theorems hold for every event list, so they hold for every interleaving.

The entries (`RecentKind`, `flat.rs`): `pinned` (stored, in no run), `cached` (stored, in a run), `wait`
(a candidate was sent for this fingerprint: `Wait { position, t }`), `pend` (`PendingNew`: a candidate
that the filter said is absent from the runs; its key is read at the join). `rec` is a candidate that a
worker sent to the confirm pass (`Cand`, `worker_expand.rs:104-150`). -/

section Conc

inductive Ent where
  | none | pinned | cached | wait (p t : Nat) | pend (p t : Nat) | pendD
  deriving DecidableEq

structure Rec where
  fp : Nat
  p : Nat
  t : Nat
  absent : Bool
  deriving DecidableEq

def keyLe (p t p' t' : Nat) : Prop := p < p' ∨ (p = p' ∧ t ≤ t')
def keyLt (p t p' t' : Nat) : Prop := p < p' ∨ (p = p' ∧ t < t')
instance (p t p' t' : Nat) : Decidable (keyLe p t p' t') := by unfold keyLe; infer_instance
instance (p t p' t' : Nat) : Decidable (keyLt p t p' t') := by unfold keyLt; infer_instance

/-- `Claim::Guess` (maybe: a candidate) and `Claim::GuessNo` (the filter says absent from the runs;
`PendingNew`), `worker_successor.rs:279-296`. Direct admission is modeled apart (`DSys`). -/
inductive Kind where
  | guess | guessNo
  deriving DecidableEq

structure Clm where
  fp : Nat
  p : Nat
  t : Nat
  kind : Kind
  direct : Bool

structure Sys where
  R : Nat → Ent
  tab : Nat → Bool
  runs : Nat → Bool
  out : List Rec
  done : List Clm
  dst : List Nat

def upd {α : Type} (f : Nat → α) (x : Nat) (v : α) : Nat → α := fun y => if y = x then v else f y

theorem upd_same {α : Type} (f : Nat → α) (x : Nat) (v : α) : upd f x v x = v := by simp [upd]
theorem upd_ne {α : Type} (f : Nat → α) (x y : Nat) (v : α) (h : y ≠ x) : upd f x v y = f y := by
  simp [upd, h]

def newEnt (c : Clm) : Ent :=
  match c.kind with
  | .guess => .wait c.p c.t
  | .guessNo => .pend c.p c.t

def recOf (c : Clm) : Rec :=
  ⟨c.fp, c.p, c.t, match c.kind with | .guess => false | .guessNo => true⟩

/-- A smaller key replaces the key of the `PendingNew` entry; the candidate record keeps no key until the
join, where `finish_pending_new` (`flat.rs:~417`) reads the entry's key. Here the record is relabeled at once
(nothing reads it in between). -/
def relabel (x p t : Nat) (out : List Rec) : List Rec :=
  out.map (fun r => if r.fp = x ∧ r.absent = true then { r with p := p, t := t } else r)

/-- One claim, as `admit_claim` (`flat.rs`): pinned or cached: seen; `PendingNew`: a smaller key replaces
the key, a duplicate otherwise; `Wait`: a smaller or equal key already waits: duplicate; a larger one is
replaced (`replacing`), a new candidate is sent; no entry: the table says "seen" (never, by `tabok`),
else a new entry and a candidate. -/
def claimG (s : Sys) (c : Clm) : Sys :=
  match s.R c.fp with
  | .pinned => s
  | .cached => s
  | .pendD => s
  | .pend p t =>
    if keyLt c.p c.t p t then
      { s with R := upd s.R c.fp (.pend c.p c.t), out := relabel c.fp c.p c.t s.out }
    else s
  | .wait p t =>
    if keyLe p t c.p c.t then s
    else { s with R := upd s.R c.fp (newEnt c), out := s.out ++ [recOf c] }
  | .none =>
    if s.tab c.fp = true then s
    else { s with R := upd s.R c.fp (newEnt c), tab := upd s.tab c.fp true,
                  out := s.out ++ [recOf c] }

/-- A direct claim (`worker_expand.rs:83-103`, `claim_filter_no` with token `u64::MAX`): the filter said
"No", so the fingerprint is in no run (`excl_not_in_runs`; a direct claim of a fingerprint in a run does
not occur, and is a no-op here). R has no entry: the state is stored at once (`dst`) and R holds
`PendingNew` with token MAX (`pendD`); any entry makes the claim a duplicate (a `Wait` or a `PendingNew`
key is at most `(MAX, MAX)`). -/
def claimD (s : Sys) (c : Clm) : Sys :=
  if s.runs c.fp = true then s
  else match s.R c.fp with
    | .none =>
      if s.tab c.fp = true then s
      else { s with R := upd s.R c.fp .pendD, tab := upd s.tab c.fp true, dst := s.dst ++ [c.fp] }
    | _ => s

def claim0 (s : Sys) (c : Clm) : Sys :=
  if c.direct = true then claimD s c else claimG s c

def claimS (s : Sys) (c : Clm) : Sys := { claim0 s c with done := s.done ++ [c] }

/-- The chunk join (every worker parked): `finish_pending_new` turns each `PendingNew` into a `Wait`
(`flat.rs:~417-432`, called from `join_candidates`, `seen_candidates.rs:170`). -/
def joinS (s : Sys) : Sys :=
  { s with
    R := fun x => match s.R x with | .pend p t => .wait p t | .pendD => .pinned | e => e
    out := s.out.map (fun r => { r with absent := false }) }

/-- The sweep of R at a join (`sweep_if_full`, `seen_recent.rs:339`; `retain_bounded`,
`visited/flat/retention.rs:26-160`): the pinned entries go to the runs; each entry is kept or dropped
by an arbitrary rule `keep` (a pinned one kept becomes `cached`); the table is rebuilt from the kept
entries only (`shard.table = table; shard.recent = metadata`, `retention.rs:150-155`). -/
def sweepS (keep : Nat → Bool) (s : Sys) : Sys :=
  let R' : Nat → Ent := fun x =>
    match s.R x with
    | .pinned => if keep x then .cached else .none
    | .cached => if keep x then .cached else .none
    | .wait p t => if keep x then .wait p t else .none
    | .pend p t => .pend p t
    | .pendD => .pendD
    | .none => .none
  { s with R := R', tab := fun x => decide (R' x ≠ .none),
           runs := fun x => s.runs x || decide (s.R x = .pinned) }

/-- Pending publication at a chunk join (`publish_pending_chunk`, `seen_pending_publish.rs:132-290`, with
`--seen-filter-entries`): the `PendingNew` entries that `pub` selects (the safe prefix: `extract_prefix`,
`seen_candidates.rs:39-60`) are stored at the join with their candidate record removed from the candidate
buffer (`store_late(.., pending_new = true)`, `commit_pending`: the entry becomes `Pinned`,
`visited/flat/pending.rs:49-65`). Only a fingerprint in no run is published (the filter said "No", so
`excl_not_in_runs`); the other `PendingNew` entries become waits as at an ordinary join. -/
def joinPubS (pub : Nat → Bool) (s : Sys) : Sys :=
  { s with
    R := fun x => match s.R x with
      | .pend p t => if pub x = true ∧ s.runs x = false then .pinned else .wait p t
      | .pendD => .pinned
      | e => e
    out := (s.out.filter (fun r => !(r.absent && pub r.fp && !s.runs r.fp))).map
      (fun r => { r with absent := false })
    dst := s.dst ++ ((s.out.filter (fun r => r.absent)).map (fun r => r.fp)).filter
      (fun x => pub x && !s.runs x) }

inductive Ev where
  | claim (c : Clm)
  | join
  | joinSweep (keep : Nat → Bool)
  | joinPub (pub : Nat → Bool)

def Ev.apply : Ev → Sys → Sys
  | .claim c, s => claimS s c
  | .join, s => joinS s
  | .joinSweep keep, s => sweepS keep (joinS s)
  | .joinPub pub, s => joinPubS pub s

def exec (evs : List Ev) (s : Sys) : Sys := evs.foldl (fun s e => e.apply s) s

/-- The invariant of a level's candidate protocol (`stored0`: the fingerprints stored when the level
began). -/
structure Good (stored0 : Nat → Bool) (s : Sys) : Prop where
  tabok : ∀ x, s.tab x = true ↔ s.R x ≠ .none
  w : ∀ x p t, s.R x = .wait p t → ∃ r ∈ s.out, r.fp = x ∧ r.p = p ∧ r.t = t
  pe : ∀ x p t, s.R x = .pend p t → ∃ r ∈ s.out, r.fp = x ∧ r.absent = true ∧ r.p = p ∧ r.t = t
  ab : ∀ r ∈ s.out, r.absent = true → s.R r.fp = .pend r.p r.t
  src : ∀ r ∈ s.out, ∃ d ∈ s.done, d.direct = false ∧ d.fp = r.fp ∧ d.p = r.p ∧ d.t = r.t
  cov : ∀ d ∈ s.done, stored0 d.fp = false → d.fp ∈ s.dst ∨
    ∃ r ∈ s.out, r.fp = d.fp ∧ (d.direct = false → keyLe r.p r.t d.p d.t)
  st : ∀ x, stored0 x = true → s.R x = .pinned ∨ s.runs x = true
  rn : ∀ x, s.runs x = true → stored0 x = true ∨ x ∈ s.dst
  ca : ∀ x, s.R x = .cached → s.runs x = true
  pn : ∀ x, s.R x = .pinned → stored0 x = true ∨ x ∈ s.dst
  ns : ∀ r ∈ s.out, stored0 r.fp = true → s.runs r.fp = true
  pd : ∀ x, s.R x = .pendD → x ∈ s.dst
  dv : ∀ x, x ∈ s.dst → s.R x = .pendD ∨ s.R x = .pinned ∨ s.runs x = true
  dn : s.dst.Nodup
  ds0 : ∀ x ∈ s.dst, stored0 x = false
  dc : ∀ x ∈ s.dst, ∃ d ∈ s.done, d.fp = x
  au : ((s.out.filter (fun r => r.absent)).map (fun r => r.fp)).Nodup

end Conc


section Conc2
variable {stored0 : Nat → Bool}

theorem keyLe_refl (p t : Nat) : keyLe p t p t := by unfold keyLe; omega
theorem keyLe_trans {a b c d e f : Nat} (h1 : keyLe a b c d) (h2 : keyLe c d e f) : keyLe a b e f := by
  unfold keyLe at *; omega
theorem keyLt_le {a b c d : Nat} (h : keyLt a b c d) : keyLe a b c d := by
  unfold keyLt keyLe at *; omega
theorem keyLe_of_not_lt {a b c d : Nat} (h : ¬ keyLt a b c d) : keyLe c d a b := by
  unfold keyLt keyLe at *; omega

theorem Good.snoc {s : Sys} (h : Good stored0 s) (c : Clm)
    (hc : stored0 c.fp = false → c.fp ∈ s.dst ∨
      ∃ r ∈ s.out, r.fp = c.fp ∧ (c.direct = false → keyLe r.p r.t c.p c.t)) :
    Good stored0 { s with done := s.done ++ [c] } where
  tabok := h.tabok
  w := h.w
  pe := h.pe
  ab := h.ab
  src := fun r hr => by
    obtain ⟨d, hd, e⟩ := h.src r hr
    exact ⟨d, List.mem_append.2 (Or.inl hd), e⟩
  cov := fun d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · exact h.cov d hd
    · have : d = c := by simpa using hd
      subst this; exact hc
  st := h.st
  rn := h.rn
  ca := h.ca
  pn := h.pn
  ns := h.ns
  pd := h.pd
  dv := h.dv
  dn := h.dn
  ds0 := h.ds0
  dc := fun x hx => by
    obtain ⟨d, hd, e⟩ := h.dc x hx
    exact ⟨d, List.mem_append.2 (Or.inl hd), e⟩
  au := h.au

theorem good_joinS {s : Sys} (h : Good stored0 s) : Good stored0 (joinS s) := by
  have hR : ∀ x, (joinS s).R x =
      match s.R x with | .pend p t => .wait p t | .pendD => .pinned | e => e := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show s.tab x = true ↔ (joinS s).R x ≠ .none
    rw [h.tabok, hR]
    cases s.R x <;> simp
  · intro x p t hx
    rw [hR] at hx
    cases hxs : s.R x with
    | none => simp [hxs] at hx
    | pinned => simp [hxs] at hx
    | cached => simp [hxs] at hx
    | pendD => simp [hxs] at hx
    | wait p0 t0 =>
      simp only [hxs, Ent.wait.injEq] at hx
      obtain ⟨r, hr, e1, e2, e3⟩ := h.w x p0 t0 hxs
      exact ⟨{ r with absent := false }, List.mem_map.2 ⟨r, hr, rfl⟩, e1, by simp [e2, hx.1], by simp [e3, hx.2]⟩
    | pend p0 t0 =>
      simp only [hxs, Ent.wait.injEq] at hx
      obtain ⟨r, hr, e1, _, e2, e3⟩ := h.pe x p0 t0 hxs
      exact ⟨{ r with absent := false }, List.mem_map.2 ⟨r, hr, rfl⟩, e1, by simp [e2, hx.1], by simp [e3, hx.2]⟩
  · intro x p t hx
    rw [hR] at hx
    cases hxs : s.R x <;> simp [hxs] at hx
  · intro r hr hab
    obtain ⟨r0, _, rfl⟩ := List.mem_map.1 hr
    simp at hab
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact h.src r0 hr0
  · intro d hd hs
    rcases h.cov d hd hs with h1 | ⟨r, hr, e1, e2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨{ r with absent := false }, List.mem_map.2 ⟨r, hr, rfl⟩, e1, e2⟩
  · intro x hx
    rcases h.st x hx with h1 | h1
    · left; rw [hR, h1]
    · right; exact h1
  · exact h.rn
  · intro x hx
    rw [hR] at hx
    cases hxs : s.R x <;> simp [hxs] at hx
    exact h.ca x hxs
  · intro x hx
    rw [hR] at hx
    cases hxs : s.R x <;> simp [hxs] at hx
    · exact h.pn x hxs
    · exact Or.inr (h.pd x hxs)
  · intro r hr hs
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact h.ns r0 hr0 hs
  · intro x hx
    rw [hR] at hx
    cases hxs : s.R x <;> simp [hxs] at hx
  · intro x hx
    rcases h.dv x hx with h1 | h1 | h1
    · right; left; rw [hR, h1]
    · right; left; rw [hR, h1]
    · right; right; exact h1
  · exact h.dn
  · exact h.ds0
  · exact h.dc
  · show (((joinS s).out.filter (fun r => r.absent)).map (fun r => r.fp)).Nodup
    have : (joinS s).out.filter (fun r => r.absent) = [] :=
      List.filter_eq_nil_iff.2 (fun r hr => by
        obtain ⟨r0, _, rfl⟩ := List.mem_map.1 hr; simp)
    rw [this]; exact List.nodup_nil

theorem good_joinPubS (pub : Nat → Bool) {s : Sys} (h : Good stored0 s) :
    Good stored0 (joinPubS pub s) := by
  have hR : ∀ x, (joinPubS pub s).R x =
      (match s.R x with
      | .pend p t => if pub x = true ∧ s.runs x = false then .pinned else .wait p t
      | .pendD => .pinned
      | e => e) := fun _ => rfl
  have hmemPl : ∀ x, x ∈ ((s.out.filter (fun r => r.absent)).map (fun r => r.fp)).filter
      (fun x => pub x && !s.runs x) ↔
      (∃ r ∈ s.out, r.absent = true ∧ r.fp = x) ∧ pub x = true ∧ s.runs x = false := by
    intro x
    simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨r, ⟨hr1, hr2⟩, e⟩, h1, h2⟩
      exact ⟨⟨r, hr1, hr2, e⟩, h1, h2⟩
    · rintro ⟨⟨r, hr, h1, e⟩, h2, h3⟩
      exact ⟨⟨r, ⟨hr, h1⟩, e⟩, h2, h3⟩
  have hPend : ∀ x, ((∃ r ∈ s.out, r.absent = true ∧ r.fp = x) → ∃ p t, s.R x = .pend p t) := by
    intro x ⟨r, hr, ha, e⟩
    exact ⟨r.p, r.t, by rw [← e]; exact h.ab r hr ha⟩
  have hdstS : ∀ x, x ∈ (joinPubS pub s).dst ↔ x ∈ s.dst ∨ (x ∈ ((s.out.filter (fun r => r.absent)).map
      (fun r => r.fp)).filter (fun x => pub x && !s.runs x)) := fun x => List.mem_append
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show s.tab x = true ↔ (joinPubS pub s).R x ≠ .none
    rw [h.tabok, hR]
    cases s.R x with
    | pend p t => by_cases hp : pub x = true ∧ s.runs x = false <;> simp [hp]
    | _ => simp
  · intro x p0 t0 hx
    rw [hR] at hx
    cases hxs : s.R x with
    | none => simp [hxs] at hx
    | pinned => simp [hxs] at hx
    | cached => simp [hxs] at hx
    | pendD => simp [hxs] at hx
    | wait p1 t1 =>
      simp only [hxs, Ent.wait.injEq] at hx
      obtain ⟨r, hr, e1, e2, e3⟩ := h.w x p1 t1 hxs
      have hna : r.absent = false := by
        cases hh : r.absent
        · rfl
        · have := h.ab r hr hh; rw [e1, hxs] at this; cases this
      refine ⟨{ r with absent := false }, List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, ?_⟩, rfl⟩, e1, by simp [e2, hx.1], by simp [e3, hx.2]⟩
      simp [hna]
    | pend p1 t1 =>
      by_cases hp : pub x = true ∧ s.runs x = false
      · simp [hxs, hp] at hx
      · simp only [hxs, if_neg hp, Ent.wait.injEq] at hx
        obtain ⟨r, hr, e1, ea, e2, e3⟩ := h.pe x p1 t1 hxs
        refine ⟨{ r with absent := false }, List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, ?_⟩, rfl⟩, e1, by simp [e2, hx.1], by simp [e3, hx.2]⟩
        have : ¬ (pub r.fp = true ∧ s.runs r.fp = false) := by rw [e1]; exact hp
        simp only [ea, Bool.true_and, Bool.not_eq_true']
        simpa using this
  · intro x p0 t0 hx
    rw [hR] at hx
    cases hxs : s.R x with
    | pend p1 t1 => by_cases hp : pub x = true ∧ s.runs x = false <;> simp [hxs, hp] at hx
    | _ => simp [hxs] at hx
  · intro r hr hab
    obtain ⟨r0, _, rfl⟩ := List.mem_map.1 hr
    simp at hab
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact h.src r0 (List.mem_filter.1 hr0).1
  · intro d hd hs0
    rcases h.cov d hd hs0 with h1 | ⟨r, hr, e1, e2⟩
    · exact Or.inl ((hdstS _).2 (Or.inl h1))
    · by_cases hrm : (r.absent && pub r.fp && !s.runs r.fp) = true
      · have hrm' : r.absent = true ∧ pub r.fp = true ∧ s.runs r.fp = false := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrm
          exact ⟨hrm.1.1, hrm.1.2, hrm.2⟩
        refine Or.inl ((hdstS _).2 (Or.inr ((hmemPl _).2 ⟨⟨r, hr, hrm'.1, e1⟩, ?_, ?_⟩)))
        · rw [← e1]; exact hrm'.2.1
        · rw [← e1]; exact hrm'.2.2
      · exact Or.inr ⟨{ r with absent := false },
          List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by cases hh : (r.absent && pub r.fp && !s.runs r.fp) <;> simp_all⟩, rfl⟩, e1, e2⟩
  · intro x hx
    rcases h.st x hx with h1 | h1
    · left; rw [hR, h1]
    · right; exact h1
  · intro x hx
    rcases h.rn x hx with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((hdstS _).2 (Or.inl h1))
  · intro x hx
    rw [hR] at hx
    cases hxs : s.R x <;> simp [hxs] at hx
    · exact h.ca x hxs
    · by_cases hp : pub x = true ∧ s.runs x = false <;> simp [hp] at hx
  · intro x hx
    rw [hR] at hx
    cases hxs : s.R x with
    | pinned => rcases h.pn x hxs with h1 | h1; exact Or.inl h1; exact Or.inr ((hdstS _).2 (Or.inl h1))
    | pendD => exact Or.inr ((hdstS _).2 (Or.inl (h.pd x hxs)))
    | pend p1 t1 =>
      by_cases hp : pub x = true ∧ s.runs x = false
      · obtain ⟨r, hr, e1, ea, _⟩ := h.pe x p1 t1 hxs
        exact Or.inr ((hdstS _).2 (Or.inr ((hmemPl _).2 ⟨⟨r, hr, ea, e1⟩, hp.1, hp.2⟩)))
      · simp [hxs, hp] at hx
    | _ => simp [hxs] at hx
  · intro r hr hs0
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact h.ns r0 (List.mem_filter.1 hr0).1 hs0
  · intro x hx
    rw [hR] at hx
    cases hxs : s.R x with
    | pend p1 t1 => by_cases hp : pub x = true ∧ s.runs x = false <;> simp [hxs, hp] at hx
    | _ => simp [hxs] at hx
  · intro x hx
    rcases (hdstS x).1 hx with h1 | h1
    · rcases h.dv x h1 with h2 | h2 | h2
      · right; left; rw [hR, h2]
      · right; left; rw [hR, h2]
      · right; right; exact h2
    · obtain ⟨hr, hp1, hp2⟩ := (hmemPl x).1 h1
      obtain ⟨p1, t1, hp⟩ := hPend x hr
      right; left; rw [hR, hp]; simp [hp1, hp2]
  · show (s.dst ++ _).Nodup
    rw [List.nodup_append]
    refine ⟨h.dn, h.au.filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨hr, _, hp2⟩ := (hmemPl a).1 hb
    obtain ⟨p1, t1, hp⟩ := hPend a hr
    rcases h.dv a ha with h2 | h2 | h2
    · rw [hp] at h2; cases h2
    · rw [hp] at h2; cases h2
    · rw [hp2] at h2; cases h2
  · intro x hx
    rcases (hdstS x).1 hx with h1 | h1
    · exact h.ds0 x h1
    · obtain ⟨hr, _, hp2⟩ := (hmemPl x).1 h1
      cases hh : stored0 x
      · rfl
      · exfalso
        rcases h.st x hh with h3 | h3
        · obtain ⟨p1, t1, hp⟩ := hPend x hr; rw [hp] at h3; cases h3
        · rw [hp2] at h3; cases h3
  · intro x hx
    rcases (hdstS x).1 hx with h1 | h1
    · exact h.dc x h1
    · obtain ⟨⟨r, hr, _, e⟩, _⟩ := (hmemPl x).1 h1
      obtain ⟨d, hd, _, f1, _⟩ := h.src r hr
      exact ⟨d, hd, by rw [f1, e]⟩
  · show ((((joinPubS pub s).out.filter (fun r => r.absent)).map (fun r => r.fp))).Nodup
    have : (joinPubS pub s).out.filter (fun r => r.absent) = [] :=
      List.filter_eq_nil_iff.2 (fun r hr => by
        obtain ⟨r0, _, rfl⟩ := List.mem_map.1 hr; simp)
    rw [this]; exact List.nodup_nil

theorem good_sweepS (keep : Nat → Bool) {s : Sys} (h : Good stored0 s) : Good stored0 (sweepS keep s) := by
  have hR : ∀ x, (sweepS keep s).R x =
      (match s.R x with
      | .pinned => if keep x then .cached else .none
      | .cached => if keep x then .cached else .none
      | .wait p t => if keep x then .wait p t else .none
      | .pend p t => .pend p t
      | .pendD => .pendD
      | .none => .none) := fun _ => rfl
  have hr : ∀ x, (sweepS keep s).runs x = (s.runs x || decide (s.R x = .pinned)) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, h.src, h.cov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.dn, h.ds0, h.dc, h.au⟩
  · intro x
    show decide ((sweepS keep s).R x ≠ .none) = true ↔ (sweepS keep s).R x ≠ .none
    simp
  · intro x p t hx
    rw [hR] at hx
    cases hxs : s.R x with
    | wait p0 t0 =>
      simp only [hxs] at hx
      by_cases hk : keep x = true
      · simp only [hk, if_true, Ent.wait.injEq] at hx
        obtain ⟨r, hr, e1, e2, e3⟩ := h.w x p0 t0 hxs
        exact ⟨r, hr, e1, by rw [e2, hx.1], by rw [e3, hx.2]⟩
      · simp [hk] at hx
    | _ => simp [hxs] at hx; all_goals (split at hx <;> simp at hx)
  · intro x p t hx
    rw [hR] at hx
    cases hxs : s.R x with
    | pend p0 t0 =>
      simp only [hxs, Ent.pend.injEq] at hx
      obtain ⟨r, hr, e1, e0, e2, e3⟩ := h.pe x p0 t0 hxs
      exact ⟨r, hr, e1, e0, by rw [e2, hx.1], by rw [e3, hx.2]⟩
    | _ => simp [hxs] at hx; all_goals (split at hx <;> simp at hx)
  · intro r hr hab
    have := h.ab r hr hab
    rw [hR, this]
  · intro x hx
    rcases h.st x hx with h1 | h1
    · right; rw [hr, h1]; simp
    · right; rw [hr, h1]; simp
  · intro x hx
    rw [hr] at hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | hx
    · exact h.rn x hx
    · exact h.pn x hx
  · intro x hx
    rw [hR] at hx
    rw [hr]
    cases hxs : s.R x with
    | none => simp [hxs] at hx
    | pinned => simp
    | cached => simp [h.ca x hxs]
    | wait p t => simp only [hxs] at hx; split at hx <;> simp at hx
    | pend p t => simp [hxs] at hx
    | pendD => simp [hxs] at hx
  · intro x hx
    rw [hR] at hx
    cases hxs : s.R x <;> simp [hxs] at hx <;> (split at hx <;> simp at hx)
  · intro r hr' hs
    have := h.ns r hr' hs
    rw [hr, this]; simp
  · intro x hx
    rw [hR] at hx
    cases hxs : s.R x with
    | pendD => exact h.pd x hxs
    | pinned => simp only [hxs] at hx; split at hx <;> simp at hx
    | cached => simp only [hxs] at hx; split at hx <;> simp at hx
    | wait p t => simp only [hxs] at hx; split at hx <;> simp at hx
    | pend p t => simp [hxs] at hx
    | none => simp [hxs] at hx
  · intro x hx
    rcases h.dv x hx with h1 | h1 | h1
    · left; rw [hR, h1]
    · right; right; rw [hr, h1]; simp
    · right; right; rw [hr, h1]; simp

end Conc2


section Conc3
variable {stored0 : Nat → Bool}

theorem mem_relabel (x p t : Nat) (out : List Rec) (r' : Rec) :
    r' ∈ relabel x p t out ↔ ∃ r ∈ out,
      r' = (if r.fp = x ∧ r.absent = true then { r with p := p, t := t } else r) := by
  unfold relabel
  rw [List.mem_map]
  constructor
  · rintro ⟨r, hr, e⟩; exact ⟨r, hr, e.symm⟩
  · rintro ⟨r, hr, e⟩; exact ⟨r, hr, e.symm⟩

theorem au_relabel (x p t : Nat) : ∀ out : List Rec,
    ((relabel x p t out).filter (fun r => r.absent)).map (fun r => r.fp) =
      (out.filter (fun r => r.absent)).map (fun r => r.fp)
  | [] => rfl
  | r :: out => by
    have ih := au_relabel x p t out
    unfold relabel at ih ⊢
    rw [List.map_cons]
    by_cases hc : r.fp = x ∧ r.absent = true
    · simp [hc, ih]
    · simp only [if_neg hc]
      simp [List.filter_cons]
      split <;> simp [ih]

theorem au_snoc {s : Sys} (h : Good stored0 s) (c : Clm) (hnp : ∀ p t, s.R c.fp ≠ .pend p t) :
    (((s.out ++ [recOf c]).filter (fun r => r.absent)).map (fun r => r.fp)).Nodup := by
  rw [List.filter_append, List.map_append]
  cases hk : c.kind
  · have hf : [recOf c].filter (fun r => r.absent) = [] := by simp [recOf, hk]
    rw [hf]; simpa using h.au
  · have hf : [recOf c].filter (fun r => r.absent) = [recOf c] := by simp [recOf, hk]
    rw [hf]
    simp only [List.map_cons, List.map_nil]
    refine nodup_snoc h.au (fun hm => ?_)
    obtain ⟨r, hr, e⟩ := List.mem_map.1 hm
    obtain ⟨hr1, hr2⟩ := List.mem_filter.1 hr
    have := h.ab r hr1 (by simpa using hr2)
    have hrc : r.fp = c.fp := e
    rw [hrc] at this
    exact hnp r.p r.t this

theorem good_claim_wait {s : Sys} (h : Good stored0 s) (c : Clm) (hdf : c.direct = false) {p t : Nat}
    (hR : s.R c.fp = .wait p t) (hn : ¬ keyLe p t c.p c.t) :
    Good stored0 { s with R := upd s.R c.fp (newEnt c), out := s.out ++ [recOf c],
                          done := s.done ++ [c] } := by
  have htab : s.tab c.fp = true := (h.tabok _).2 (by simp [hR])
  have hst : stored0 c.fp = true → s.runs c.fp = true := fun hs => by
    rcases h.st _ hs with h1 | h1
    · rw [hR] at h1; cases h1
    · exact h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show s.tab x = true ↔ upd s.R c.fp (newEnt c) x ≠ .none
    by_cases hx : x = c.fp
    · subst hx; rw [upd_same]; cases hk : c.kind <;> simp [newEnt, hk, htab]
    · rw [upd_ne _ _ _ _ hx]; exact h.tabok x
  · intro x p0 t0 hx
    dsimp only at hx
    by_cases hxc : x = c.fp
    · subst hxc; rw [upd_same] at hx
      cases hk : c.kind
      · simp only [newEnt, hk, Ent.wait.injEq] at hx
        refine ⟨recOf c, by simp, rfl, ?_, ?_⟩ <;> simp [recOf, hx.1, hx.2]
      · simp [newEnt, hk] at hx
    · rw [upd_ne _ _ _ _ hxc] at hx
      obtain ⟨r, hr, e⟩ := h.w x p0 t0 hx
      exact ⟨r, List.mem_append.2 (Or.inl hr), e⟩
  · intro x p0 t0 hx
    dsimp only at hx
    by_cases hxc : x = c.fp
    · subst hxc; rw [upd_same] at hx
      cases hk : c.kind
      · simp [newEnt, hk] at hx
      · simp only [newEnt, hk, Ent.pend.injEq] at hx
        refine ⟨recOf c, by simp, rfl, by simp [recOf, hk], ?_, ?_⟩ <;> simp [recOf, hx.1, hx.2]
    · rw [upd_ne _ _ _ _ hxc] at hx
      obtain ⟨r, hr, e⟩ := h.pe x p0 t0 hx
      exact ⟨r, List.mem_append.2 (Or.inl hr), e⟩
  · intro r hr hab
    rcases List.mem_append.1 hr with hr | hr
    · have := h.ab r hr hab
      have hne : r.fp ≠ c.fp := fun e => by rw [e, hR] at this; cases this
      show upd s.R c.fp (newEnt c) r.fp = _
      rw [upd_ne _ _ _ _ hne]; exact this
    · have : r = recOf c := by simpa using hr
      subst this
      show upd s.R c.fp (newEnt c) c.fp = _
      rw [upd_same]
      cases hk : c.kind
      · simp [recOf, hk] at hab
      · simp [newEnt, recOf, hk]
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨d, hd, e⟩ := h.src r hr
      exact ⟨d, List.mem_append.2 (Or.inl hd), e⟩
    · have : r = recOf c := by simpa using hr
      subst this
      exact ⟨c, by simp, hdf, rfl, rfl, rfl⟩
  · intro d hd hs
    rcases List.mem_append.1 hd with hd | hd
    · rcases h.cov d hd hs with h1 | ⟨r, hr, e1, e2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨r, List.mem_append.2 (Or.inl hr), e1, e2⟩
    · have : d = c := by simpa using hd
      subst this
      exact Or.inr ⟨recOf d, by simp, rfl, fun _ => keyLe_refl _ _⟩
  · intro x hx
    rcases h.st x hx with h1 | h1
    · by_cases hxc : x = c.fp
      · subst hxc; rw [hR] at h1; cases h1
      · left; show upd s.R c.fp (newEnt c) x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
    · right; exact h1
  · exact h.rn
  · intro x hx
    by_cases hxc : x = c.fp
    · subst hxc
      have : upd s.R c.fp (newEnt c) c.fp = .cached := hx
      rw [upd_same] at this; cases hk : c.kind <;> simp [newEnt, hk] at this
    · have : upd s.R c.fp (newEnt c) x = .cached := hx
      rw [upd_ne _ _ _ _ hxc] at this; exact h.ca x this
  · intro x hx
    by_cases hxc : x = c.fp
    · subst hxc
      have : upd s.R c.fp (newEnt c) c.fp = .pinned := hx
      rw [upd_same] at this; cases hk : c.kind <;> simp [newEnt, hk] at this
    · have : upd s.R c.fp (newEnt c) x = .pinned := hx
      rw [upd_ne _ _ _ _ hxc] at this; exact h.pn x this
  · intro r hr hs
    rcases List.mem_append.1 hr with hr | hr
    · exact h.ns r hr hs
    · have : r = recOf c := by simpa using hr
      subst this
      exact hst hs
  · intro x hx
    dsimp only at hx
    by_cases hxc : x = c.fp
    · subst hxc; rw [upd_same] at hx; cases hk : c.kind <;> simp [newEnt, hk] at hx
    · rw [upd_ne _ _ _ _ hxc] at hx; exact h.pd x hx
  · intro x hx
    rcases h.dv x hx with h1 | h1 | h1
    · by_cases hxc : x = c.fp
      · subst hxc; rw [hR] at h1; cases h1
      · left; show upd s.R c.fp (newEnt c) x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
    · by_cases hxc : x = c.fp
      · subst hxc; rw [hR] at h1; cases h1
      · right; left; show upd s.R c.fp (newEnt c) x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
    · right; right; exact h1
  · exact h.dn
  · exact h.ds0
  · intro x hx
    obtain ⟨d, hd, e⟩ := h.dc x hx
    exact ⟨d, List.mem_append.2 (Or.inl hd), e⟩
  · exact au_snoc h c (fun p t e => by rw [hR] at e; cases e)

theorem good_claim_none {s : Sys} (h : Good stored0 s) (c : Clm) (hdf : c.direct = false)
    (hR : s.R c.fp = .none) (ht : ¬ s.tab c.fp = true) :
    Good stored0 { s with R := upd s.R c.fp (newEnt c), tab := upd s.tab c.fp true,
                          out := s.out ++ [recOf c], done := s.done ++ [c] } := by
  have hst : stored0 c.fp = true → s.runs c.fp = true := fun hs => by
    rcases h.st _ hs with h1 | h1
    · rw [hR] at h1; cases h1
    · exact h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show upd s.tab c.fp true x = true ↔ upd s.R c.fp (newEnt c) x ≠ .none
    by_cases hx : x = c.fp
    · subst hx; rw [upd_same, upd_same]; cases hk : c.kind <;> simp [newEnt, hk]
    · rw [upd_ne _ _ _ _ hx, upd_ne _ _ _ _ hx]; exact h.tabok x
  · intro x p0 t0 hx
    dsimp only at hx
    by_cases hxc : x = c.fp
    · subst hxc; rw [upd_same] at hx
      cases hk : c.kind
      · simp only [newEnt, hk, Ent.wait.injEq] at hx
        refine ⟨recOf c, by simp, rfl, ?_, ?_⟩ <;> simp [recOf, hx.1, hx.2]
      · simp [newEnt, hk] at hx
    · rw [upd_ne _ _ _ _ hxc] at hx
      obtain ⟨r, hr, e⟩ := h.w x p0 t0 hx
      exact ⟨r, List.mem_append.2 (Or.inl hr), e⟩
  · intro x p0 t0 hx
    dsimp only at hx
    by_cases hxc : x = c.fp
    · subst hxc; rw [upd_same] at hx
      cases hk : c.kind
      · simp [newEnt, hk] at hx
      · simp only [newEnt, hk, Ent.pend.injEq] at hx
        refine ⟨recOf c, by simp, rfl, by simp [recOf, hk], ?_, ?_⟩ <;> simp [recOf, hx.1, hx.2]
    · rw [upd_ne _ _ _ _ hxc] at hx
      obtain ⟨r, hr, e⟩ := h.pe x p0 t0 hx
      exact ⟨r, List.mem_append.2 (Or.inl hr), e⟩
  · intro r hr hab
    rcases List.mem_append.1 hr with hr | hr
    · have := h.ab r hr hab
      have hne : r.fp ≠ c.fp := fun e => by rw [e, hR] at this; cases this
      show upd s.R c.fp (newEnt c) r.fp = _
      rw [upd_ne _ _ _ _ hne]; exact this
    · have : r = recOf c := by simpa using hr
      subst this
      show upd s.R c.fp (newEnt c) c.fp = _
      rw [upd_same]
      cases hk : c.kind
      · simp [recOf, hk] at hab
      · simp [newEnt, recOf, hk]
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨d, hd, e⟩ := h.src r hr
      exact ⟨d, List.mem_append.2 (Or.inl hd), e⟩
    · have : r = recOf c := by simpa using hr
      subst this
      exact ⟨c, by simp, hdf, rfl, rfl, rfl⟩
  · intro d hd hs
    rcases List.mem_append.1 hd with hd | hd
    · rcases h.cov d hd hs with h1 | ⟨r, hr, e1, e2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨r, List.mem_append.2 (Or.inl hr), e1, e2⟩
    · have : d = c := by simpa using hd
      subst this
      exact Or.inr ⟨recOf d, by simp, rfl, fun _ => keyLe_refl _ _⟩
  · intro x hx
    rcases h.st x hx with h1 | h1
    · by_cases hxc : x = c.fp
      · subst hxc; rw [hR] at h1; cases h1
      · left; show upd s.R c.fp (newEnt c) x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
    · right; exact h1
  · exact h.rn
  · intro x hx
    by_cases hxc : x = c.fp
    · subst hxc
      have : upd s.R c.fp (newEnt c) c.fp = .cached := hx
      rw [upd_same] at this; cases hk : c.kind <;> simp [newEnt, hk] at this
    · have : upd s.R c.fp (newEnt c) x = .cached := hx
      rw [upd_ne _ _ _ _ hxc] at this; exact h.ca x this
  · intro x hx
    by_cases hxc : x = c.fp
    · subst hxc
      have : upd s.R c.fp (newEnt c) c.fp = .pinned := hx
      rw [upd_same] at this; cases hk : c.kind <;> simp [newEnt, hk] at this
    · have : upd s.R c.fp (newEnt c) x = .pinned := hx
      rw [upd_ne _ _ _ _ hxc] at this; exact h.pn x this
  · intro r hr hs
    rcases List.mem_append.1 hr with hr | hr
    · exact h.ns r hr hs
    · have : r = recOf c := by simpa using hr
      subst this
      exact hst hs
  · intro x hx
    dsimp only at hx
    by_cases hxc : x = c.fp
    · subst hxc; rw [upd_same] at hx; cases hk : c.kind <;> simp [newEnt, hk] at hx
    · rw [upd_ne _ _ _ _ hxc] at hx; exact h.pd x hx
  · intro x hx
    rcases h.dv x hx with h1 | h1 | h1
    · by_cases hxc : x = c.fp
      · subst hxc; rw [hR] at h1; cases h1
      · left; show upd s.R c.fp (newEnt c) x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
    · by_cases hxc : x = c.fp
      · subst hxc; rw [hR] at h1; cases h1
      · right; left; show upd s.R c.fp (newEnt c) x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
    · right; right; exact h1
  · exact h.dn
  · exact h.ds0
  · intro x hx
    obtain ⟨d, hd, e⟩ := h.dc x hx
    exact ⟨d, List.mem_append.2 (Or.inl hd), e⟩
  · exact au_snoc h c (fun p t e => by rw [hR] at e; cases e)

end Conc3


section Conc4
variable {stored0 : Nat → Bool}

theorem good_claim_pend {s : Sys} (h : Good stored0 s) (c : Clm) (hdf : c.direct = false) {p t : Nat}
    (hR : s.R c.fp = .pend p t) (hl : keyLt c.p c.t p t) :
    Good stored0 { s with R := upd s.R c.fp (.pend c.p c.t),
                          out := relabel c.fp c.p c.t s.out, done := s.done ++ [c] } := by
  obtain ⟨r0, hr0, e1, e2, e3, e4⟩ := h.pe c.fp p t hR
  have hrel0 : ({ r0 with p := c.p, t := c.t } : Rec) ∈ relabel c.fp c.p c.t s.out :=
    (mem_relabel _ _ _ _ _).2 ⟨r0, hr0, by simp [e1, e2]⟩
  -- a relabeled record has the new key, and the old record had the key of the entry
  have hnewkey : ∀ r ∈ s.out, r.fp = c.fp → r.absent = true → r.p = p ∧ r.t = t := by
    intro r hr hf ha
    have := h.ab r hr ha
    rw [hf, hR] at this
    simp only [Ent.pend.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show s.tab x = true ↔ upd s.R c.fp (.pend c.p c.t) x ≠ .none
    by_cases hx : x = c.fp
    · subst hx; rw [upd_same]; simp [h.tabok c.fp, hR]
    · rw [upd_ne _ _ _ _ hx]; exact h.tabok x
  · intro x p0 t0 hx
    dsimp only at hx
    by_cases hxc : x = c.fp
    · subst hxc; rw [upd_same] at hx; simp at hx
    · rw [upd_ne _ _ _ _ hxc] at hx
      obtain ⟨r, hr, e⟩ := h.w x p0 t0 hx
      refine ⟨r, (mem_relabel _ _ _ _ _).2 ⟨r, hr, ?_⟩, e⟩
      have : ¬ (r.fp = c.fp ∧ r.absent = true) := fun hh => hxc (by rw [← e.1]; exact hh.1)
      simp [this]
  · intro x p0 t0 hx
    dsimp only at hx
    by_cases hxc : x = c.fp
    · subst hxc; rw [upd_same] at hx
      simp only [Ent.pend.injEq] at hx
      exact ⟨{ r0 with p := c.p, t := c.t }, hrel0, by simp [e1], by simp [e2], by simp [hx.1], by simp [hx.2]⟩
    · rw [upd_ne _ _ _ _ hxc] at hx
      obtain ⟨r, hr, e⟩ := h.pe x p0 t0 hx
      refine ⟨r, (mem_relabel _ _ _ _ _).2 ⟨r, hr, ?_⟩, e⟩
      have : ¬ (r.fp = c.fp ∧ r.absent = true) := fun hh => hxc (by rw [← e.1]; exact hh.1)
      simp [this]
  · intro r' hr' hab
    obtain ⟨r, hr, e⟩ := (mem_relabel _ _ _ _ _).1 hr'
    by_cases hc : r.fp = c.fp ∧ r.absent = true
    · rw [if_pos hc] at e
      rw [e]
      show upd s.R c.fp (.pend c.p c.t) r.fp = .pend c.p c.t
      rw [hc.1, upd_same]
    · rw [if_neg hc] at e
      rw [e] at hab ⊢
      have hne : r.fp ≠ c.fp := fun hf => hc ⟨hf, hab⟩
      show upd s.R c.fp (.pend c.p c.t) r.fp = .pend r.p r.t
      rw [upd_ne _ _ _ _ hne]; exact h.ab r hr hab
  · intro r' hr'
    obtain ⟨r, hr, e⟩ := (mem_relabel _ _ _ _ _).1 hr'
    by_cases hc : r.fp = c.fp ∧ r.absent = true
    · rw [if_pos hc] at e
      rw [e]
      exact ⟨c, by simp, hdf, by simp [hc.1], rfl, rfl⟩
    · rw [if_neg hc] at e
      rw [e]
      obtain ⟨d, hd, e'⟩ := h.src r hr
      exact ⟨d, List.mem_append.2 (Or.inl hd), e'⟩
  · intro d hd hs
    rcases List.mem_append.1 hd with hd | hd
    · rcases h.cov d hd hs with h1 | ⟨r, hr, f1, f2⟩
      · exact Or.inl h1
      · refine Or.inr ?_
        by_cases hc : r.fp = c.fp ∧ r.absent = true
        · refine ⟨{ r with p := c.p, t := c.t }, (mem_relabel _ _ _ _ _).2 ⟨r, hr, by simp [hc]⟩, f1, fun hk => ?_⟩
          obtain ⟨k1, k2⟩ := hnewkey r hr hc.1 hc.2
          show keyLe c.p c.t d.p d.t
          have f2' := f2 hk
          rw [k1, k2] at f2'
          exact keyLe_trans (keyLt_le hl) f2'
        · exact ⟨r, (mem_relabel _ _ _ _ _).2 ⟨r, hr, by simp [hc]⟩, f1, f2⟩
    · have : d = c := by simpa using hd
      subst this
      exact Or.inr ⟨{ r0 with p := d.p, t := d.t }, hrel0, by simp [e1], fun _ => keyLe_refl _ _⟩
  · intro x hx
    rcases h.st x hx with h1 | h1
    · by_cases hxc : x = c.fp
      · subst hxc; rw [hR] at h1; cases h1
      · left; show upd s.R c.fp (.pend c.p c.t) x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
    · right; exact h1
  · exact h.rn
  · intro x hx
    have : upd s.R c.fp (.pend c.p c.t) x = .cached := hx
    by_cases hxc : x = c.fp
    · subst hxc; rw [upd_same] at this; simp at this
    · rw [upd_ne _ _ _ _ hxc] at this; exact h.ca x this
  · intro x hx
    have : upd s.R c.fp (.pend c.p c.t) x = .pinned := hx
    by_cases hxc : x = c.fp
    · subst hxc; rw [upd_same] at this; simp at this
    · rw [upd_ne _ _ _ _ hxc] at this; exact h.pn x this
  · intro r' hr' hs
    obtain ⟨r, hr, e⟩ := (mem_relabel _ _ _ _ _).1 hr'
    have hfp : r'.fp = r.fp := by
      by_cases hc : r.fp = c.fp ∧ r.absent = true
      · rw [if_pos hc] at e; rw [e]
      · rw [if_neg hc] at e; rw [e]
    rw [hfp] at hs ⊢
    exact h.ns r hr hs
  · intro x hx
    dsimp only at hx
    by_cases hxc : x = c.fp
    · subst hxc; rw [upd_same] at hx; simp at hx
    · rw [upd_ne _ _ _ _ hxc] at hx; exact h.pd x hx
  · intro x hx
    rcases h.dv x hx with h1 | h1 | h1
    · by_cases hxc : x = c.fp
      · subst hxc; rw [hR] at h1; cases h1
      · left; show upd s.R c.fp (.pend c.p c.t) x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
    · by_cases hxc : x = c.fp
      · subst hxc; rw [hR] at h1; cases h1
      · right; left; show upd s.R c.fp (.pend c.p c.t) x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
    · right; right; exact h1
  · exact h.dn
  · exact h.ds0
  · intro x hx
    obtain ⟨d, hd, e⟩ := h.dc x hx
    exact ⟨d, List.mem_append.2 (Or.inl hd), e⟩
  · show (((relabel c.fp c.p c.t s.out).filter (fun r => r.absent)).map (fun r => r.fp)).Nodup
    rw [au_relabel]; exact h.au

theorem good_claimG {s : Sys} (h : Good stored0 s) (c : Clm) (hdf : c.direct = false) :
    Good stored0 { claimG s c with done := s.done ++ [c] } := by
  unfold claimG
  cases hR : s.R c.fp with
  | pinned =>
    exact h.snoc c (fun hs => Or.inl ((h.pn _ hR).resolve_left (by simp [hs])))
  | cached =>
    exact h.snoc c (fun hs => Or.inl ((h.rn _ (h.ca _ hR)).resolve_left (by simp [hs])))
  | pendD => exact h.snoc c (fun _ => Or.inl (h.pd _ hR))
  | pend p t =>
    by_cases hl : keyLt c.p c.t p t
    · simp only [hl, if_true]; exact good_claim_pend h c hdf hR hl
    · simp only [hl, if_false]
      refine h.snoc c (fun _ => Or.inr ?_)
      obtain ⟨r, hr, e1, _, e2, e3⟩ := h.pe c.fp p t hR
      exact ⟨r, hr, e1, fun _ => by rw [e2, e3]; exact keyLe_of_not_lt hl⟩
  | wait p t =>
    by_cases hl : keyLe p t c.p c.t
    · simp only [hl, if_true]
      refine h.snoc c (fun _ => Or.inr ?_)
      obtain ⟨r, hr, e1, e2, e3⟩ := h.w c.fp p t hR
      exact ⟨r, hr, e1, fun _ => by rw [e2, e3]; exact hl⟩
    · simp only [hl, if_false]; exact good_claim_wait h c hdf hR hl
  | none =>
    by_cases ht : s.tab c.fp = true
    · exfalso; have := (h.tabok _).1 ht; exact this hR
    · simp only [ht]; exact good_claim_none h c hdf hR ht

theorem good_claimD {s : Sys} (h : Good stored0 s) (c : Clm) (hdir : c.direct = true) :
    Good stored0 { claimD s c with done := s.done ++ [c] } := by
  unfold claimD
  by_cases hr : s.runs c.fp = true
  · simp only [hr, if_true]
    exact h.snoc c (fun hs => Or.inl ((h.rn _ hr).resolve_left (by simp [hs])))
  · rw [if_neg hr]
    have hnd : c.direct = false → keyLe 0 0 0 0 := fun hd => by rw [hdir] at hd; cases hd
    cases hR : s.R c.fp with
    | none =>
      by_cases ht : s.tab c.fp = true
      · exfalso; exact (h.tabok _).1 ht hR
      · rw [if_neg ht]
        have hs0 : stored0 c.fp = false := by
          cases hh : stored0 c.fp
          · rfl
          · exfalso
            rcases h.st _ hh with h1 | h1
            · rw [hR] at h1; cases h1
            · exact hr h1
        have hnot : c.fp ∉ s.dst := fun hm => by
          rcases h.dv _ hm with h1 | h1 | h1
          · rw [hR] at h1; cases h1
          · rw [hR] at h1; cases h1
          · exact hr h1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x
          show upd s.tab c.fp true x = true ↔ upd s.R c.fp .pendD x ≠ .none
          by_cases hx : x = c.fp
          · subst hx; simp [upd_same]
          · rw [upd_ne _ _ _ _ hx, upd_ne _ _ _ _ hx]; exact h.tabok x
        · intro x p t hx
          dsimp only at hx
          by_cases hxc : x = c.fp
          · subst hxc; rw [upd_same] at hx; simp at hx
          · rw [upd_ne _ _ _ _ hxc] at hx; exact h.w x p t hx
        · intro x p t hx
          dsimp only at hx
          by_cases hxc : x = c.fp
          · subst hxc; rw [upd_same] at hx; simp at hx
          · rw [upd_ne _ _ _ _ hxc] at hx; exact h.pe x p t hx
        · intro r hr' hab
          have := h.ab r hr' hab
          have hne : r.fp ≠ c.fp := fun e => by rw [e, hR] at this; cases this
          show upd s.R c.fp .pendD r.fp = _
          rw [upd_ne _ _ _ _ hne]; exact this
        · intro r hr'
          obtain ⟨d, hd, e⟩ := h.src r hr'
          exact ⟨d, List.mem_append.2 (Or.inl hd), e⟩
        · intro d hd hs
          rcases List.mem_append.1 hd with hd | hd
          · rcases h.cov d hd hs with h1 | h1
            · exact Or.inl (List.mem_append.2 (Or.inl h1))
            · exact Or.inr h1
          · have : d = c := by simpa using hd
            subst this
            exact Or.inl (by show d.fp ∈ s.dst ++ [d.fp]; simp)
        · intro x hx
          by_cases hxc : x = c.fp
          · subst hxc; rw [hs0] at hx; cases hx
          · rcases h.st x hx with h1 | h1
            · left; show upd s.R c.fp .pendD x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
            · right; exact h1
        · intro x hx
          rcases h.rn x hx with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (List.mem_append.2 (Or.inl h1))
        · intro x hx
          have : upd s.R c.fp .pendD x = .cached := hx
          by_cases hxc : x = c.fp
          · subst hxc; rw [upd_same] at this; cases this
          · rw [upd_ne _ _ _ _ hxc] at this; exact h.ca x this
        · intro x hx
          have : upd s.R c.fp .pendD x = .pinned := hx
          by_cases hxc : x = c.fp
          · subst hxc; rw [upd_same] at this; cases this
          · rw [upd_ne _ _ _ _ hxc] at this
            rcases h.pn x this with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (List.mem_append.2 (Or.inl h1))
        · intro r hr' hs
          exact h.ns r hr' hs
        · intro x hx
          have : upd s.R c.fp .pendD x = .pendD := hx
          by_cases hxc : x = c.fp
          · subst hxc; show c.fp ∈ s.dst ++ [c.fp]; simp
          · rw [upd_ne _ _ _ _ hxc] at this
            exact List.mem_append.2 (Or.inl (h.pd x this))
        · intro x hx
          have hx' : x ∈ s.dst ∨ x = c.fp := by
            have : x ∈ s.dst ++ [c.fp] := hx
            simpa using this
          rcases hx' with hx' | hx'
          · have hxc : x ≠ c.fp := fun e => hnot (e ▸ hx')
            rcases h.dv x hx' with h1 | h1 | h1
            · left; show upd s.R c.fp .pendD x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
            · right; left; show upd s.R c.fp .pendD x = _; rw [upd_ne _ _ _ _ hxc]; exact h1
            · right; right; exact h1
          · subst hx'; left; show upd s.R c.fp .pendD c.fp = _; rw [upd_same]
        · exact nodup_snoc h.dn hnot
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h.ds0 x hx
          · simp at hx; subst hx; exact hs0
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · obtain ⟨d, hd, e⟩ := h.dc x hx
            exact ⟨d, List.mem_append.2 (Or.inl hd), e⟩
          · simp at hx; subst hx; exact ⟨c, by simp, rfl⟩
        · exact h.au
    | pinned => exact h.snoc c (fun hs => Or.inl ((h.pn _ hR).resolve_left (by simp [hs])))
    | cached => exact h.snoc c (fun hs => Or.inl ((h.rn _ (h.ca _ hR)).resolve_left (by simp [hs])))
    | pendD => exact h.snoc c (fun _ => Or.inl (h.pd _ hR))
    | pend p t =>
      obtain ⟨r, hr', e1, _⟩ := h.pe c.fp p t hR
      exact h.snoc c (fun _ => Or.inr ⟨r, hr', e1, fun hd => by rw [hdir] at hd; cases hd⟩)
    | wait p t =>
      obtain ⟨r, hr', e1, _⟩ := h.w c.fp p t hR
      exact h.snoc c (fun _ => Or.inr ⟨r, hr', e1, fun hd => by rw [hdir] at hd; cases hd⟩)

/-- Every claim keeps the invariant. -/
theorem good_claimS {s : Sys} (h : Good stored0 s) (c : Clm) : Good stored0 (claimS s c) := by
  unfold claimS claim0
  by_cases hd : c.direct = true
  · simp only [hd, if_true]; exact good_claimD h c hd
  · have hdf : c.direct = false := by simpa using hd
    simp only [hd]; exact good_claimG h c hdf

theorem good_ev (e : Ev) {s : Sys} (h : Good stored0 s) : Good stored0 (e.apply s) := by
  cases e with
  | claim c => exact good_claimS h c
  | join => exact good_joinS h
  | joinSweep keep => exact good_sweepS keep (good_joinS h)
  | joinPub pub => exact good_joinPubS pub h

/-- Every execution of events keeps the invariant. -/
theorem good_exec : ∀ (evs : List Ev) {s : Sys}, Good stored0 s → Good stored0 (exec evs s)
  | [], _, h => h
  | e :: evs, _, h => good_exec evs (good_ev e h)

end Conc4


section Conc5
variable {stored0 : Nat → Bool}

def candTriples (out : List Rec) : List Cand := out.map (fun r => (r.fp, r.p, r.t))

/-- The claims of an event list, in order. -/
def claimsOf : List Ev → List Clm
  | [] => []
  | .claim c :: es => c :: claimsOf es
  | _ :: es => claimsOf es

theorem claimsOf_append : ∀ (a b : List Ev), claimsOf (a ++ b) = claimsOf a ++ claimsOf b
  | [], b => rfl
  | .claim c :: es, b => by simp [claimsOf, claimsOf_append es b]
  | .join :: es, b => by simp [claimsOf, claimsOf_append es b]
  | .joinSweep k :: es, b => by simp [claimsOf, claimsOf_append es b]
  | .joinPub q :: es, b => by simp [claimsOf, claimsOf_append es b]

theorem done_exec : ∀ (evs : List Ev) (s : Sys), (exec evs s).done = s.done ++ claimsOf evs
  | [], s => by simp [exec, claimsOf]
  | .claim c :: evs, s => by
    have ih : (exec evs (claimS s c)).done = (claimS s c).done ++ claimsOf evs := done_exec evs _
    show (exec evs (claimS s c)).done = _
    rw [ih]; simp [claimS, claimsOf, List.append_assoc]
  | .join :: evs, s => by
    have ih : (exec evs (joinS s)).done = (joinS s).done ++ claimsOf evs := done_exec evs _
    show (exec evs (joinS s)).done = _
    rw [ih]; simp [joinS, claimsOf]
  | .joinSweep keep :: evs, s => by
    have ih : (exec evs (sweepS keep (joinS s))).done = (sweepS keep (joinS s)).done ++ claimsOf evs :=
      done_exec evs _
    show (exec evs (sweepS keep (joinS s))).done = _
    rw [ih]; simp [sweepS, joinS, claimsOf]
  | .joinPub q :: evs, s => by
    have ih : (exec evs (joinPubS q s)).done = (joinPubS q s).done ++ claimsOf evs := done_exec evs _
    show (exec evs (joinPubS q s)).done = _
    rw [ih]; simp [joinPubS, claimsOf]

theorem keyLe_cases {a b c d : Nat} (h : keyLe a b c d) : (a = c ∧ b = d) ∨ keyLt a b c d := by
  unfold keyLe keyLt at *; omega
theorem keyLe_antisymm {a b c d : Nat} (h1 : keyLe a b c d) (h2 : keyLe c d a b) : a = c ∧ b = d := by
  unfold keyLe at *; omega
theorem lt3_keyLt (x p t p' t' : Nat) : lt3 (x, p, t) (x, p', t') = true ↔ keyLt p t p' t' := by
  simp [lt3, keyLt]

/-- (1) For every execution (every interleaving, every join and sweep): every claim of a fingerprint
that was not stored at the level's start is covered, either by a direct store of that fingerprint
(`dst`), or by a recorded candidate of it with a key at most its own (for a claim that is not direct);
every recorded candidate has the key of some claim that is not direct; a recorded candidate for a
fingerprint stored at the start exists only when that fingerprint is in a run. -/
theorem exec_cover {s0 : Sys} (h0 : Good stored0 s0) (evs : List Ev) :
    (∀ d ∈ (exec evs s0).done, stored0 d.fp = false → d.fp ∈ (exec evs s0).dst ∨
      ∃ r ∈ (exec evs s0).out, r.fp = d.fp ∧ (d.direct = false → keyLe r.p r.t d.p d.t)) ∧
    (∀ r ∈ (exec evs s0).out, ∃ d ∈ (exec evs s0).done, d.direct = false ∧ d.fp = r.fp ∧
      d.p = r.p ∧ d.t = r.t) ∧
    (∀ r ∈ (exec evs s0).out, stored0 r.fp = true → (exec evs s0).runs r.fp = true) :=
  let g := good_exec evs h0
  ⟨g.cov, g.src, g.ns⟩

/-- (1) The smallest claim of a new fingerprint that no direct claim stored is among the recorded
candidates. -/
theorem exec_min_sent {s0 : Sys} (h0 : Good stored0 s0) (evs : List Ev) {d : Clm}
    (hd : d ∈ (exec evs s0).done) (hdir : d.direct = false) (hs : stored0 d.fp = false)
    (hnd : d.fp ∉ (exec evs s0).dst)
    (hmin : ∀ d' ∈ (exec evs s0).done, d'.direct = false → d'.fp = d.fp →
      keyLe d.p d.t d'.p d'.t) :
    (d.fp, d.p, d.t) ∈ candTriples (exec evs s0).out := by
  obtain ⟨hc, hsrc, _⟩ := exec_cover h0 evs
  obtain ⟨r, hr, e1, e2⟩ := (hc d hd hs).resolve_left hnd
  obtain ⟨d2, hd2, hd2d, f1, f2, f3⟩ := hsrc r hr
  have h3 := hmin d2 hd2 hd2d (by rw [f1, e1])
  have : r.p = d.p ∧ r.t = d.t := by
    rw [f2, f3] at h3
    exact keyLe_antisymm (e2 hdir) h3
  exact List.mem_map.2 ⟨r, hr, by simp [e1, this.1, this.2]⟩

/-- A claim that finds the fingerprint pinned or cached sends nothing (the lookup sees it). -/
theorem claim_seen_sends_nothing (s : Sys) (c : Clm) (h : s.R c.fp = .pinned ∨ s.R c.fp = .cached) :
    (claimS s c).out = s.out := by
  by_cases hd : c.direct = true
  · rcases h with h | h <;> simp [claimS, claim0, claimD, hd, h]
  · rcases h with h | h <;> simp [claimS, claim0, claimG, hd, h]

/-- The guard of the confirm pass in direct mode (`decide`, `seen_confirm_decide.rs:~337`:
`if !exact && self.direct_filter_no() && flat_recent_holds(fp) { decision(seen) }`, before the run
lookup). `flat_recent_holds` (`visited/flat.rs:~137`) is true for a `Pinned` or `Cached` entry (a `Wait` or a
`PendingNew` answers false; no entry: the table, which holds no fingerprint that R does not). -/
def guardSeen (s : Sys) (x : Nat) : Bool := decide (s.R x = .pinned ∨ s.R x = .cached)

/-- The confirm pass's test "seen": the guard first, then the runs (`confirmM`); without the guard it is the
runs only (the mutant that the Rust test removes the guard to build). -/
def confirmM (s : Sys) (x : Nat) : Bool := guardSeen s x || s.runs x

theorem exists_min_claim : ∀ (l : List Clm) (x : Nat), (∃ d ∈ l, d.fp = x) →
    ∃ d ∈ l, d.fp = x ∧ ∀ d' ∈ l, d'.fp = x → keyLe d.p d.t d'.p d'.t
  | [], _, ⟨d, hd, _⟩ => by simp at hd
  | c :: l, x, ⟨d, hd, hx⟩ => by
    by_cases hcx : c.fp = x
    · by_cases hex : ∃ e ∈ l, e.fp = x
      · obtain ⟨m, hm, hmx, hmin⟩ := exists_min_claim l x hex
        by_cases hle : keyLe c.p c.t m.p m.t
        · refine ⟨c, by simp, hcx, fun d' hd' hx' => ?_⟩
          rcases List.mem_cons.1 hd' with rfl | hd'
          · exact keyLe_refl _ _
          · exact keyLe_trans hle (hmin d' hd' hx')
        · refine ⟨m, List.mem_cons_of_mem _ hm, hmx, fun d' hd' hx' => ?_⟩
          rcases List.mem_cons.1 hd' with rfl | hd'
          · unfold keyLe at *; omega
          · exact hmin d' hd' hx'
      · refine ⟨c, by simp, hcx, fun d' hd' hx' => ?_⟩
        rcases List.mem_cons.1 hd' with rfl | hd'
        · exact keyLe_refl _ _
        · exact absurd ⟨d', hd', hx'⟩ hex
    · have : ∃ e ∈ l, e.fp = x := by
        rcases List.mem_cons.1 hd with rfl | hd
        · exact absurd hx hcx
        · exact ⟨d, hd, hx⟩
      obtain ⟨m, hm, hmx, hmin⟩ := exists_min_claim l x this
      refine ⟨m, List.mem_cons_of_mem _ hm, hmx, fun d' hd' hx' => ?_⟩
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact absurd hx' hcx
      · exact hmin d' hd' hx'

theorem joinS_no_pendD (s : Sys) (x : Nat) : (joinS s).R x ≠ .pendD := by
  show (match s.R x with | .pend p t => Ent.wait p t | .pendD => Ent.pinned | e => e) ≠ .pendD
  cases s.R x <;> simp

/-- The level's end state: the last chunk joins (every worker parked, `merge_chunk` commits the direct rows,
`worker_store.rs:~296`), then the confirm pass runs (`seen_level_end`). -/
def endSys (evs : List Ev) (s0 : Sys) : Sys := exec (evs ++ [Ev.join]) s0

theorem endSys_good {s0 : Sys} (h0 : Good stored0 s0) (evs : List Ev) : Good stored0 (endSys evs s0) :=
  good_exec _ h0

theorem endSys_noPendD (evs : List Ev) (s0 : Sys) (x : Nat) : (endSys evs s0).R x ≠ .pendD := by
  unfold endSys
  rw [exec, List.foldl_append]
  exact joinS_no_pendD _ x

theorem endSys_done (evs : List Ev) (s0 : Sys) : (endSys evs s0).done = s0.done ++ claimsOf evs := by
  unfold endSys
  rw [done_exec]
  simp [claimsOf_append, claimsOf]

/-- The late states of the level, from the recorded candidates and the confirm pass with its guard, are
exactly the smallest non-direct claims of the fingerprints that were stored neither at the start nor by
a direct claim, whatever the execution. -/
theorem phaseB_good {s : Sys} (g : Good stored0 s) (hnp : ∀ x, s.R x ≠ .pendD) (p t x : Nat) :
    (p, t, x) ∈ phaseB (confirmM s) (candTriples s.out) ↔
      stored0 x = false ∧ x ∉ s.dst ∧ ∃ d ∈ s.done, d.direct = false ∧
        d.fp = x ∧ d.p = p ∧ d.t = t ∧
        ∀ d' ∈ s.done, d'.direct = false → d'.fp = x → keyLe d.p d.t d'.p d'.t := by
  have hdstm : ∀ y ∈ s.dst, confirmM s y = true := by
    intro y hy
    unfold confirmM guardSeen
    rcases g.dv y hy with h1 | h1 | h1
    · exact absurd h1 (hnp y)
    · simp [h1]
    · simp [h1]
  have hfree : ∀ y, stored0 y = false → y ∉ s.dst → confirmM s y = false := by
    intro y h1 h2
    unfold confirmM guardSeen
    cases hr : s.runs y
    · cases hp : decide (s.R y = Ent.pinned ∨ s.R y = Ent.cached)
      · rfl
      · exfalso
        have hp' : s.R y = .pinned ∨ s.R y = .cached := by simpa using hp
        rcases hp' with hp' | hp'
        · rcases g.pn y hp' with e | e
          · rw [h1] at e; cases e
          · exact h2 e
        · have := g.ca y hp'; rw [hr] at this; cases this
    · exfalso
      rcases g.rn y hr with e | e
      · rw [h1] at e; cases e
      · exact h2 e
  rw [mem_phaseB]
  constructor
  · rintro ⟨hm, hx, hmin⟩
    obtain ⟨r, hr, e⟩ := List.mem_map.1 hx
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    have hm' : s.runs x = false := by
      unfold confirmM at hm; simpa using (Bool.or_eq_false_iff.1 hm).2
    have hs0 : stored0 x = false := by
      cases h : stored0 x
      · rfl
      · exfalso
        have := g.ns r hr (by rw [e1]; exact h)
        rw [e1] at this; rw [hm'] at this; cases this
    have hnd : x ∉ s.dst := fun hh => by
      have := hdstm x hh; rw [hm] at this; cases this
    obtain ⟨d, hd, hdd, f1, f2, f3⟩ := g.src r hr
    refine ⟨hs0, hnd, d, hd, hdd, by rw [f1, e1], by rw [f2, e2], by rw [f3, e3], fun d' hd' hd'd hx' => ?_⟩
    obtain ⟨r', hr', k1, k2⟩ := (g.cov d' hd' (by rw [hx']; exact hs0)).resolve_left (by rw [hx']; exact hnd)
    have hr'm : (r'.fp, r'.p, r'.t) ∈ s.out.map (fun r => (r.fp, r.p, r.t)) :=
      List.mem_map.2 ⟨r', hr', rfl⟩
    have := hmin _ hr'm (by simp [k1, hx'])
    have hle : keyLe p t r'.p r'.t := by
      rcases this with e | e
      · have := congrArg Prod.snd e; simp at this; rw [this.1, this.2]; exact keyLe_refl _ _
      · have : r'.fp = x := by rw [k1, hx']
        rw [this] at e
        exact keyLt_le ((lt3_keyLt x p t r'.p r'.t).1 e)
    have hk := k2 hd'd
    have f2' := f2; have f3' := f3
    rw [← e2, ← e3] at *
    rw [f2', f3']
    exact keyLe_trans hle hk
  · rintro ⟨hs0, hnd, d, hd, hdd, f1, f2, f3, hmin⟩
    obtain ⟨r, hr, k1, k2⟩ := (g.cov d hd (by rw [f1]; exact hs0)).resolve_left (by rw [f1]; exact hnd)
    obtain ⟨d2, hd2, hd2d, j1, j2, j3⟩ := g.src r hr
    have h3 := hmin d2 hd2 hd2d (by rw [j1, k1, f1])
    have : r.p = d.p ∧ r.t = d.t := by
      rw [j2, j3] at h3
      exact keyLe_antisymm (k2 hdd) h3
    have hmem : (x, p, t) ∈ candTriples s.out :=
      List.mem_map.2 ⟨r, hr, by simp [k1, f1, this.1, this.2, f2, f3]⟩
    refine ⟨hfree x hs0 hnd, hmem, fun e he hex => ?_⟩
    obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 he
    have hx2 : r2.fp = x := hex
    obtain ⟨d3, hd3, hd3d, m1, m2, m3⟩ := g.src r2 hr2
    have h4 := hmin d3 hd3 hd3d (by rw [m1, hx2])
    rw [f2, f3, m2, m3] at h4
    rcases keyLe_cases h4 with ⟨a, b⟩ | hlt
    · left; rw [hx2, ← a, ← b]
    · right; rw [hx2]; exact (lt3_keyLt x p t r2.p r2.t).2 hlt

theorem phaseB_exec {s0 : Sys} (h0 : Good stored0 s0) (evs : List Ev) (p t x : Nat) :
    (p, t, x) ∈ phaseB (confirmM (endSys evs s0)) (candTriples (endSys evs s0).out) ↔
      stored0 x = false ∧ x ∉ (endSys evs s0).dst ∧ ∃ d ∈ (endSys evs s0).done, d.direct = false ∧
        d.fp = x ∧ d.p = p ∧ d.t = t ∧
        ∀ d' ∈ (endSys evs s0).done, d'.direct = false → d'.fp = x → keyLe d.p d.t d'.p d'.t :=
  phaseB_good (endSys_good h0 evs) (endSys_noPendD evs s0) p t x

end Conc5


section Conc6
variable {stored0 : Nat → Bool}

/-- `Shuffle`, copied from `Talia/Search/DiscoveryOrder.lean`
(`inductive Shuffle`): `s` is a merge of `l` and `r` that keeps the order inside each. -/
inductive Shuffle {α : Type} : List α → List α → List α → Prop
  | nil : Shuffle [] [] []
  | left {a : α} {l r s : List α} : Shuffle l r s → Shuffle (a :: l) r (a :: s)
  | right {a : α} {l r s : List α} : Shuffle l r s → Shuffle l (a :: r) (a :: s)

theorem Shuffle.perm {α : Type} {l r s : List α} (h : Shuffle l r s) : s.Perm (l ++ r) := by
  induction h with
  | nil => exact List.Perm.refl _
  | left _ ih => exact ih.cons _
  | right _ ih => exact (ih.cons _).trans List.perm_middle.symm

/-- An interleaving of the lists of several workers. -/
inductive Inter {α : Type} : List (List α) → List α → Prop
  | nil : Inter [] []
  | cons {w : List α} {ws : List (List α)} {r s : List α} : Inter ws r → Shuffle w r s → Inter (w :: ws) s

theorem Inter.perm {α : Type} {ws : List (List α)} {s : List α} (h : Inter ws s) :
    s.Perm ws.flatten := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons _ hs ih => exact hs.perm.trans (by simpa using List.Perm.append_left _ ih)

theorem claimsOf_claims : ∀ cs : List Clm, claimsOf (cs.map Ev.claim) = cs
  | [] => rfl
  | c :: cs => by simp [claimsOf, claimsOf_claims cs]

theorem claimG_dst (s : Sys) (c : Clm) : (claimG s c).dst = s.dst := by
  unfold claimG
  cases hR : s.R c.fp with
  | pinned => rfl
  | cached => rfl
  | pendD => rfl
  | pend p t => by_cases hl : keyLt c.p c.t p t <;> simp [hl]
  | wait p t => by_cases hl : keyLe p t c.p c.t <;> simp [hl]
  | none => by_cases hl : s.tab c.fp = true <;> simp [hl]

theorem exec_dst_nodirect : ∀ (evs : List Ev) (s : Sys), (∀ c ∈ claimsOf evs, c.direct = false) →
    (∀ q, Ev.joinPub q ∉ evs) → (exec evs s).dst = s.dst
  | [], _, _, _ => rfl
  | .claim c :: evs, s, h, hp => by
    have hc : c.direct = false := h c (by simp [claimsOf])
    have ih := exec_dst_nodirect evs (claimS s c) (fun d hd => h d (by simp [claimsOf, hd]))
      (fun q hm => hp q (List.mem_cons_of_mem _ hm))
    show (exec evs (claimS s c)).dst = _
    rw [ih]
    simp [claimS, claim0, hc, claimG_dst]
  | .join :: evs, s, h, hp => by
    have ih := exec_dst_nodirect evs (joinS s) (fun d hd => h d (by simpa [claimsOf] using hd))
      (fun q hm => hp q (List.mem_cons_of_mem _ hm))
    show (exec evs (joinS s)).dst = _
    rw [ih]; rfl
  | .joinSweep k :: evs, s, h, hp => by
    have ih := exec_dst_nodirect evs (sweepS k (joinS s)) (fun d hd => h d (by simpa [claimsOf] using hd))
      (fun q hm => hp q (List.mem_cons_of_mem _ hm))
    show (exec evs (sweepS k (joinS s))).dst = _
    rw [ih]; rfl
  | .joinPub q :: evs, s, h, hp => absurd (by simp) (hp q)

/-- (2) for every interleaving of claims that are not direct (the ordered modes: `direct_filter_no`
requires `!deterministic`): two executions whose claims are the same multiset (any shuffle of the workers'
lists, any chunking, any joins and sweeps) record candidates that give the same late states, in the same
order, with the same parents. With one worker (a sequential order) this is the one-worker result. -/
theorem phaseB_indep {s0 : Sys} (h0 : Good stored0 s0) (hd : s0.done = []) (hdst : s0.dst = [])
    (A B : List Ev) (hA : ∀ c ∈ claimsOf A, c.direct = false) (hB : ∀ c ∈ claimsOf B, c.direct = false)
    (pA : ∀ q, Ev.joinPub q ∉ A) (pB : ∀ q, Ev.joinPub q ∉ B)
    (hp : (claimsOf A).Perm (claimsOf B)) :
    phaseB (confirmM (endSys A s0)) (candTriples (endSys A s0).out) =
      phaseB (confirmM (endSys B s0)) (candTriples (endSys B s0).out) := by
  apply sorted_ext strict3 _ _ (phaseB_sorted _ _) (phaseB_sorted _ _)
  rintro ⟨p, t, x⟩
  have hA' : (endSys A s0).dst = [] := by
    unfold endSys
    rw [exec_dst_nodirect _ _ (by simpa [claimsOf_append, claimsOf] using hA)
      (fun q hm => by rcases List.mem_append.1 hm with h | h; exact pA q h; simp at h), hdst]
  have hB' : (endSys B s0).dst = [] := by
    unfold endSys
    rw [exec_dst_nodirect _ _ (by simpa [claimsOf_append, claimsOf] using hB)
      (fun q hm => by rcases List.mem_append.1 hm with h | h; exact pB q h; simp at h), hdst]
  rw [phaseB_exec h0 A, phaseB_exec h0 B, endSys_done, endSys_done, hd, hA', hB']
  simp only [List.nil_append, List.not_mem_nil, not_false_eq_true, true_and]
  constructor
  · rintro ⟨hs, d, hd1, f0, f1, f2, f3, hmin⟩
    exact ⟨hs, d, hp.mem_iff.1 hd1, f0, f1, f2, f3, fun d' hd' hx hy => hmin d' (hp.mem_iff.2 hd') hx hy⟩
  · rintro ⟨hs, d, hd1, f0, f1, f2, f3, hmin⟩
    exact ⟨hs, d, hp.mem_iff.2 hd1, f0, f1, f2, f3, fun d' hd' hx hy => hmin d' (hp.mem_iff.1 hd') hx hy⟩

/-- (3) The late states of the level are exactly the claimed fingerprints that were stored neither at the
start nor by a direct claim. -/
theorem late_fps_exec {s0 : Sys} (h0 : Good stored0 s0) (evs : List Ev) (x : Nat) :
    (∃ p t, (p, t, x) ∈ phaseB (confirmM (endSys evs s0)) (candTriples (endSys evs s0).out)) ↔
      stored0 x = false ∧ x ∉ (endSys evs s0).dst ∧ ∃ d ∈ (endSys evs s0).done, d.fp = x := by
  have g := endSys_good h0 evs
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨hs, hn, d, hd, _, f1, _⟩ := (phaseB_exec h0 evs p t x).1 h
    exact ⟨hs, hn, d, hd, f1⟩
  · rintro ⟨hs, hn, d0, hd0, f0⟩
    have hex : ∃ d ∈ (endSys evs s0).done, d.direct = false ∧ d.fp = x := by
      by_cases hdd : d0.direct = false
      · exact ⟨d0, hd0, hdd, f0⟩
      · obtain ⟨r, hr, e1, _⟩ := (g.cov d0 hd0 (by rw [f0]; exact hs)).resolve_left (by rw [f0]; exact hn)
        obtain ⟨d, hd, hdd', f1, _⟩ := g.src r hr
        exact ⟨d, hd, hdd', by rw [f1, e1, f0]⟩
    obtain ⟨d1, hd1, hd1d, f1⟩ := hex
    obtain ⟨m, hm, hmx, hmin⟩ := exists_min_claim ((endSys evs s0).done.filter (fun d => !d.direct)) x
      ⟨d1, List.mem_filter.2 ⟨hd1, by simp [hd1d]⟩, f1⟩
    have hm' := List.mem_filter.1 hm
    have hmd : m.direct = false := by simpa using hm'.2
    exact ⟨m.p, m.t, (phaseB_exec h0 evs m.p m.t x).2 ⟨hs, hn, m, hm'.1, hmd, hmx, rfl, rfl,
      fun d' hd' hdd hx => hmin d' (List.mem_filter.2 ⟨hd', by simp [hdd]⟩) hx⟩⟩

/-- (3) Stored exactly once: every claimed fingerprint that was not stored at the start is, after the
level, stored by a direct claim XOR by the confirm pass (a late state); never both, never neither. -/
theorem stored_once_level {s0 : Sys} (h0 : Good stored0 s0) (evs : List Ev) (x : Nat)
    (hs : stored0 x = false) (hc : ∃ d ∈ (endSys evs s0).done, d.fp = x) :
    (x ∈ (endSys evs s0).dst ∧
      ¬ ∃ p t, (p, t, x) ∈ phaseB (confirmM (endSys evs s0)) (candTriples (endSys evs s0).out)) ∨
    (x ∉ (endSys evs s0).dst ∧
      ∃ p t, (p, t, x) ∈ phaseB (confirmM (endSys evs s0)) (candTriples (endSys evs s0).out)) := by
  by_cases hd : x ∈ (endSys evs s0).dst
  · left
    refine ⟨hd, fun h => ?_⟩
    have := (late_fps_exec h0 evs x).1 h
    exact this.2.1 hd
  · right
    exact ⟨hd, (late_fps_exec h0 evs x).2 ⟨hs, hd, hc⟩⟩

/-- (3) No fingerprint is stored twice and none is lost: the direct stores have no repeat, the late states
have no repeat (`phaseB_unique`), and the stored set after the level is the old set and the claimed
fingerprints, whatever the execution (it depends on the claims only). -/
theorem stored_after_level {s0 : Sys} (h0 : Good stored0 s0) (evs : List Ev) (x : Nat) :
    (stored0 x = true ∨ x ∈ (endSys evs s0).dst ∨
      ∃ p t, (p, t, x) ∈ phaseB (confirmM (endSys evs s0)) (candTriples (endSys evs s0).out)) ↔
    (stored0 x = true ∨ ∃ d ∈ (endSys evs s0).done, d.fp = x) := by
  have g := endSys_good h0 evs
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (g.dc x h)
    · exact Or.inr ((late_fps_exec h0 evs x).1 h).2.2
  · rintro (h | ⟨d, hd, f⟩)
    · exact Or.inl h
    · by_cases hs : stored0 x = true
      · exact Or.inl hs
      · have hs' : stored0 x = false := by simpa using hs
        rcases stored_once_level h0 evs x hs' ⟨d, hd, f⟩ with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)

theorem dst_nodup {s0 : Sys} (h0 : Good stored0 s0) (evs : List Ev) : (endSys evs s0).dst.Nodup :=
  (endSys_good h0 evs).dn

/-- The direct row stays visible: at every point of the level a direct-stored fingerprint is in R (as
`PendingNew` before the chunk's merge, then `Pinned`) or in a run (a sweep writes the pinned entries to the
runs before the entries leave R, `publish_flat` then `retain_bounded`, `seen_flat_sweep.rs:197-249`). -/
theorem direct_row_visible {s0 : Sys} (h0 : Good stored0 s0) (evs : List Ev) {x : Nat}
    (hx : x ∈ (exec evs s0).dst) :
    (exec evs s0).R x = .pendD ∨ (exec evs s0).R x = .pinned ∨ (exec evs s0).runs x = true :=
  (good_exec evs h0).dv x hx

/-- At the confirm pass the direct row is pinned (case (a): no sweep after the last chunk; the guard
fires) or in a run (case (b): a sweep followed; the run lookup finds it). -/
theorem direct_row_at_confirm {s0 : Sys} (h0 : Good stored0 s0) (evs : List Ev) {x : Nat}
    (hx : x ∈ (endSys evs s0).dst) :
    (endSys evs s0).R x = .pinned ∨ (endSys evs s0).runs x = true := by
  rcases direct_row_visible h0 (evs ++ [Ev.join]) hx with h | h | h
  · exact absurd h (endSys_noPendD evs s0 x)
  · exact Or.inl h
  · exact Or.inr h

/-- Without the guard (the mutant: the confirm pass reads the runs only, `phaseB s.runs`), the same
execution stores the fingerprint twice: see the example `unguarded_double_store` below. -/
def unguardedLate (s : Sys) : List Cand := phaseB s.runs (candTriples s.out)

/-- The lookup of a worker (`recent_holds` / the table probe of `admit_claim`): R's entry says it;
a `Wait` or `PendingNew` entry never answers seen; no entry: the table. -/
def lookupSeen (s : Sys) (x : Nat) : Bool :=
  match s.R x with
  | .pinned => true
  | .cached => true
  | .wait _ _ => false
  | .pend _ _ => false
  | .pendD => false
  | .none => s.tab x

/-- (4) A lookup answers seen only for a fingerprint that is stored (at the start, or by a direct claim):
the table never holds a fingerprint that R does not (`tabok`), so a wait never makes it answer seen. -/
theorem lookupSeen_stored {s : Sys} (h : Good stored0 s) {x : Nat} (hx : lookupSeen s x = true) :
    stored0 x = true ∨ x ∈ s.dst := by
  unfold lookupSeen at hx
  cases hR : s.R x with
  | pinned => exact h.pn x hR
  | cached => exact h.rn x (h.ca x hR)
  | wait p t => simp [hR] at hx
  | pend p t => simp [hR] at hx
  | pendD => simp [hR] at hx
  | none => rw [hR] at hx; exact absurd hR ((h.tabok x).1 hx)

theorem wait_not_seen (s : Sys) (x p t : Nat) (h : s.R x = .wait p t ∨ s.R x = .pend p t) :
    lookupSeen s x = false := by
  rcases h with h | h <;> simp [lookupSeen, h]

/-- (4) Eviction is safe: any sweep rule `keep` between events keeps the invariant, and the covering
of every claim by a recorded candidate (`exec_cover`, `exec_min_sent`) holds for executions with
evictions. A dropped wait only means that a later claim of that fingerprint sends a candidate again. -/
theorem evict_safe {s0 : Sys} (h0 : Good stored0 s0) (before after : List Ev) (keep : Nat → Bool) :
    Good stored0 (exec (before ++ Ev.joinSweep keep :: after) s0) :=
  good_exec _ h0

end Conc6


section Conc7

/-- Before the move the claim is the table insert (`FlatSeen::insert`, `flat.rs:~155-175`): under the
shard lock, the caller wins the fingerprint if it was absent. -/
def ramClaim (st : (Nat → Bool) × List Nat) (x : Nat) : (Nat → Bool) × List Nat :=
  if st.1 x = true then st else (upd st.1 x true, st.2 ++ [x])

def ramRun (xs : List Nat) (st : (Nat → Bool) × List Nat) : (Nat → Bool) × List Nat :=
  xs.foldl ramClaim st

/-- Before the move, for every order of the claims: the table holds the old members and the claimed
fingerprints; each claimed new fingerprint is won exactly once (the winners have no repeat, and are
exactly the claimed ones that were absent). -/
theorem ramRun_spec :
    ∀ (xs : List Nat) (T : Nat → Bool) (w : List Nat), w.Nodup → (∀ x ∈ w, T x = true) →
      (∀ x, (ramRun xs (T, w)).1 x = true ↔ T x = true ∨ x ∈ xs) ∧
      (∀ x, x ∈ (ramRun xs (T, w)).2 ↔ x ∈ w ∨ (x ∈ xs ∧ T x = false)) ∧
      (ramRun xs (T, w)).2.Nodup
  | [], T, w, hn, _ => by simp [ramRun, hn]
  | y :: xs, T, w, hn, hw => by
    by_cases hy : T y = true
    · have e : ramRun (y :: xs) (T, w) = ramRun xs (T, w) := by simp [ramRun, ramClaim, hy]
      rw [e]
      obtain ⟨a, b, c⟩ := ramRun_spec xs T w hn hw
      refine ⟨fun x => ?_, fun x => ?_, c⟩
      · rw [a x]
        by_cases hx : x = y
        · subst hx; simp [hy]
        · simp [hx]
      · rw [b x]
        by_cases hx : x = y
        · subst hx; simp [hy]
        · simp [hx]
    · have hy' : T y = false := by simpa using hy
      have e : ramRun (y :: xs) (T, w) = ramRun xs (upd T y true, w ++ [y]) := by
        simp [ramRun, ramClaim, hy]
      rw [e]
      have hyw : y ∉ w := fun h => hy (hw y h)
      obtain ⟨a, b, c⟩ := ramRun_spec xs (upd T y true) (w ++ [y])
        (nodup_snoc hn hyw) (by
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · by_cases hxy : x = y
            · subst hxy; simp [upd]
            · simp [upd, hxy, hw x hx]
          · simp at hx; subst hx; simp [upd])
      refine ⟨fun x => ?_, fun x => ?_, c⟩
      · rw [a x]
        by_cases hx : x = y
        · subst hx; simp [upd]
        · simp [upd, hx]
      · rw [b x]
        by_cases hx : x = y
        · subst hx; simp [upd, hy']
        · simp [upd, hx]

/-- The state at the move: R and the table empty, the runs hold the whole table (`move_seen_with`:
the sweep with `Phase::Move` writes every table fingerprint, then `release_recent`). -/
def moveSys (T : Nat → Bool) : Sys :=
  { R := fun _ => .none, tab := fun _ => false, runs := T, out := [], done := [], dst := [] }

theorem good_moveSys (T : Nat → Bool) : Good T (moveSys T) where
  tabok := fun x => by simp [moveSys]
  w := fun x p t h => by simp [moveSys] at h
  pe := fun x p t h => by simp [moveSys] at h
  ab := fun r hr => by simp [moveSys] at hr
  src := fun r hr => by simp [moveSys] at hr
  cov := fun d hd => by simp [moveSys] at hd
  st := fun x hx => Or.inr hx
  rn := fun x hx => Or.inl hx
  ca := fun x hx => by simp [moveSys] at hx
  pn := fun x hx => by simp [moveSys] at hx
  ns := fun r hr => by simp [moveSys] at hr
  pd := fun x hx => by simp [moveSys] at hx
  dv := fun x hx => by simp [moveSys] at hx
  dn := List.nodup_nil
  ds0 := fun x hx => by simp [moveSys] at hx
  dc := fun x hx => by simp [moveSys] at hx
  au := by simp [moveSys]

/-- (5) A move at a chunk join. Before it, the claims `xs` (any order, any interleaving) go through
the table; at the join every worker is parked, so the move is a step between two atomic claims; after
it, the executions `evs`. For every choice of the order of `xs` and of the interleaving and joins of
`evs`: the fingerprints that become late states are exactly the later claims that were stored neither at
the start (`T0`) nor by the earlier claims, and their parents and order are those of the canonical
result; the seen set after the level (`T0`, `xs`, late states) is the claimed set. -/
theorem move_at_join (T0 : Nat → Bool) (xs : List Nat) (evs : List Ev) (x : Nat) :
    let T1 : Nat → Bool := fun y => T0 y || decide (y ∈ xs)
    let s := endSys evs (moveSys T1)
    ((∃ p t, (p, t, x) ∈ phaseB (confirmM s) (candTriples s.out)) ↔
        (T0 x = false ∧ x ∉ xs) ∧ x ∉ s.dst ∧ ∃ d ∈ claimsOf evs, d.fp = x) := by
  intro T1 s
  have h := late_fps_exec (good_moveSys T1) evs x
  have hd : s.done = claimsOf evs := by
    show (endSys evs (moveSys T1)).done = _
    rw [endSys_done]; simp [moveSys]
  have hT : T1 x = false ↔ (T0 x = false ∧ x ∉ xs) := by simp [T1]
  rw [← hT]
  show (∃ p t, (p, t, x) ∈ phaseB (confirmM s) (candTriples s.out)) ↔ T1 x = false ∧ x ∉ s.dst ∧ ∃ d ∈ claimsOf evs, d.fp = x
  rw [← hd]
  exact h

/-- (5) The table before the move: the stored set after the pre-move claims and the winners do not
depend on the order of those claims (`ramRun_spec` with the empty winner list). -/
theorem pre_move_order (T0 : Nat → Bool) (xs ys : List Nat) (hp : xs.Perm ys) :
    (∀ x, (ramRun xs (T0, [])).1 x = (ramRun ys (T0, [])).1 x) ∧
    (∀ x, x ∈ (ramRun xs (T0, [])).2 ↔ x ∈ (ramRun ys (T0, [])).2) := by
  obtain ⟨a, b, _⟩ := ramRun_spec xs T0 [] List.nodup_nil (by simp)
  obtain ⟨a', b', _⟩ := ramRun_spec ys T0 [] List.nodup_nil (by simp)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · apply Bool.eq_iff_iff.2
    rw [a x, a' x, hp.mem_iff]
  · rw [b x, b' x, hp.mem_iff]

end Conc7


section Direct

/-- `--seen-filter-direct` (`worker_expand.rs:83-103`, `direct_filter_no`, `worker_expand.rs:4`): a claim
whose filter answer is "No" and that R misses is stored at once (the entry `PendingNew` with token
`u64::MAX`, then `Pinned`); a claim that R holds is a duplicate. The state of one worker-visible shard:
`R`, the states stored at once (`dstored`), and the fingerprints for which a candidate was sent
(`out`, each decided by the confirm pass at the level end). -/
structure DSys where
  R : Nat → Ent
  dstored : List Nat
  out : List Nat

/-- A guess (the filter said maybe, or no filter in this chunk): a candidate and a `Wait`. -/
def dg (s : DSys) (x : Nat) : DSys :=
  match s.R x with
  | .none => { s with R := upd s.R x (.wait 0 0), out := s.out ++ [x] }
  | _ => s

/-- The sweep at a join drops a wait (`retain_bounded`: waits are kept only up to the cap,
`retention.rs:34-100`; the table and the entries are rebuilt from the kept ones). -/
def dev (s : DSys) (x : Nat) : DSys := { s with R := upd s.R x .none }

/-- A direct claim: R misses, so the state is stored at once. -/
def dd (s : DSys) (x : Nat) : DSys :=
  match s.R x with
  | .none => { s with R := upd s.R x .pinned, dstored := s.dstored ++ [x] }
  | _ => s

def dstart : DSys := ⟨fun _ => .none, [], []⟩

/-- THE MODEL WITHOUT THE CONFIRM GUARD (this is the mutant, not the shipped code). The smallest interleaving
that stores a fingerprint twice if the confirm pass reads the runs only: fingerprint 7 is claimed in a chunk
with no filter (a guess: a candidate is written and R holds a `Wait`); the sweep at the join drops the wait;
in the next chunk of the same level the filter exists and excludes 7, so the direct claim stores the state at
once. At the end of the level a confirm pass without the guard finds the candidate in no run and stores the
state again. The shipped code has the guard (`decide`, `seen_confirm_decide.rs:332-341`: `if !exact &&
self.direct_filter_no() && flat_recent_holds(fp) { decision(seen) }` before the run lookup), so it stores
once: the Rust mutant test confirms this model: removing the guard stores twice (exit 1, `confirm stored=1`)
when no sweep follows the last chunk (`tests/it/native/seen_disk/filter_direct.rs`, fixture
`filter_direct_dup.tal`). The guarded model is `confirmM` with the
theorems `stored_once_level` and `stored_after_level` below; the same interleaving on the full model with the
guard is `guarded_single_store`, and without it `unguarded_double_store`. -/
example : let s := dd (dev (dg dstart 7) 7) 7; s.out = [7] ∧ s.dstored = [7] := by decide

/-- With the wait kept (no eviction), the direct claim is a duplicate: no double store. -/
example : let s := dd (dg dstart 7) 7; s.out = [7] ∧ s.dstored = [] := by decide

/-- Among direct claims alone, each fingerprint is stored at once at most once. -/
theorem dd_nodup : ∀ (xs : List Nat) (s : DSys), s.dstored.Nodup → (∀ x ∈ s.dstored, s.R x ≠ .none) →
    (xs.foldl dd s).dstored.Nodup
  | [], s, h, _ => h
  | y :: xs, s, h, hR => by
    by_cases hy : s.R y = .none
    · have e : dd s y = { s with R := upd s.R y .pinned, dstored := s.dstored ++ [y] } := by
        simp [dd, hy]
      show (xs.foldl dd (dd s y)).dstored.Nodup
      rw [e]
      apply dd_nodup xs
      · exact nodup_snoc h (fun hm => hR y hm hy)
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · by_cases hxy : x = y
          · subst hxy; simp [upd]
          · show upd s.R y .pinned x ≠ .none
            rw [upd_ne _ _ _ _ hxy]; exact hR x hx
        · simp at hx; subst hx; show upd s.R x .pinned x ≠ .none; simp [upd]
    · have e : dd s y = s := by
        unfold dd; cases hh : s.R y <;> simp_all
      show (xs.foldl dd (dd s y)).dstored.Nodup
      rw [e]; exact dd_nodup xs s h hR

end Direct

section DirectExamples

def s0e : Sys := ⟨fun _ => .none, fun _ => false, fun _ => false, [], [], []⟩
def gClaim (x : Nat) : Ev := .claim ⟨x, 0, 0, .guess, false⟩
def dClaim (x : Nat) : Ev := .claim ⟨x, 0, 0, .guess, true⟩
def dropAll : Ev := .joinSweep (fun _ => false)

/-- Case (a) of the Rust test: a guess, the wait swept at a join, a direct claim, NO sweep after the last
chunk. At the confirm pass the direct row is pinned in R, so the guard fires; and the candidate is recorded
(without the guard the state would be stored twice). -/
example :
    let s := endSys [gClaim 7, dropAll, dClaim 7] s0e
    s.dst = [7] ∧ s.R 7 = .pinned ∧ s.runs 7 = false ∧ candTriples s.out = [(7, 0, 0)] ∧
      phaseB (confirmM s) (candTriples s.out) = [] := by decide

/-- The same interleaving WITHOUT the guard (the mutant): the confirm pass stores fingerprint 7 a second
time. -/
theorem unguarded_double_store :
    let s := endSys [gClaim 7, dropAll, dClaim 7] s0e
    s.dst = [7] ∧ phaseB s.runs (candTriples s.out) = [(0, 0, 7)] := by decide

/-- With the guard the same interleaving stores 7 once (the direct store only). -/
theorem guarded_single_store :
    let s := endSys [gClaim 7, dropAll, dClaim 7] s0e
    s.dst = [7] ∧ phaseB (confirmM s) (candTriples s.out) = [] := by decide

/-- Case (b): a sweep follows the direct store. The sweep writes the pinned direct row to a run before it
leaves R (`sweepS`: `runs x := runs x || (R x = pinned)`; `publish_flat` writes the runs, then
`retain_bounded` rebuilds R, `seen_flat_sweep.rs:197-249`), so the run lookup finds it: the guard does not
fire (R dropped the row) but the late list is empty also without the guard. -/
example :
    let s := endSys [gClaim 7, dropAll, dClaim 7, dropAll] s0e
    s.dst = [7] ∧ s.R 7 = .none ∧ s.runs 7 = true ∧
      phaseB s.runs (candTriples s.out) = [] ∧ phaseB (confirmM s) (candTriples s.out) = [] := by decide

/-- Pending publication (`publish_pending_chunk`): a `GuessNo` candidate published at the join is stored at
once, pinned, with its candidate removed; the confirm pass then has nothing to decide for it. Every
theorem above (`stored_once_level`, `stored_after_level`, ...) covers executions with `joinPub` events,
because `good_exec` does (`good_joinPubS`). -/
example :
    let s := endSys [.claim ⟨7, 0, 0, .guessNo, false⟩, .joinPub (fun _ => true)] s0e
    s.dst = [7] ∧ s.R 7 = .pinned ∧ s.out = [] ∧ phaseB (confirmM s) (candTriples s.out) = [] := by decide

/-- The same candidate when the safe prefix does not reach it (`pub` false): it stays a candidate, and is a
late state of the level end. -/
example :
    let s := endSys [.claim ⟨7, 0, 0, .guessNo, false⟩, .joinPub (fun _ => false)] s0e
    s.dst = [] ∧ phaseB (confirmM s) (candTriples s.out) = [(0, 0, 7)] := by decide

end DirectExamples


/-! ## Round 3, item B: failures in full

A sweep (`publish_flat`, `src/explore/seen_flat_sweep.rs:197-249`) does, in this order: reserve; write
the private run files; `list_runs` (`seen_recent.rs:225-282`); rebuild R shard by shard
(`retain_bounded` / `release_recent`, `visited/flat/retention.rs:26-240`, each shard under its own lock).
`list_runs` reserves the capacity for every run before the first push (:233-246), so it lists all
the runs or none. The model is stronger: a failure stops the sweep after ANY prefix of the listing
(`listPartial k`), or after the whole listing and ANY set `S` of rebuilt shards (`rebuildPartial`).
A failure in the move (`move_seen_with`, `seen_disk.rs:301-345`) happens before `seen_disk.on` is set
(:340): the table stays and is read. Every error returns to `seen_join`, which calls `stop_seen`
(`worker_disk_chunks.rs:~236`): the search ends with the error, it does not continue. The theorems
show that the state after a failure is nevertheless sound (the same answers), so a stop here loses no
state and continuing would also be correct. -/

section FailFull
variable {Fp : Type} [DecidableEq Fp] {partOf : Fp → Nat} {P : Nat}

theorem check_eq_stored_W {d : Disk Fp} (h : InvW partOf d) (x : Fp) :
    check partOf d x = stored partOf d x := by
  have hc := h.cached_in_runs x
  cases hp : decide (x ∈ d.pinned) <;> cases hq : decide (x ∈ d.cached) <;>
    cases hr : inRuns partOf d.runs x <;>
    simp_all [check, stored, held]

theorem held_stored_W {d : Disk Fp} (h : InvW partOf d) (c : Fp) (hc : held d c = true) :
    stored partOf d c = true := by
  rw [← check_eq_stored_W h]
  simp [check, hc]

theorem late_eq_W {d : Disk Fp} (h : InvW partOf d) (batch : List Fp) :
    late partOf d batch = newOf (stored partOf d) batch := by
  unfold late
  rw [← newOf_filter (stored partOf d) (fun c => !held d c)
    (fun c hc => held_stored_W h c (by simpa using hc)) batch]
  refine newOf_congr_on _ (fun c hc => ?_)
  have hh : held d c = false := by simpa using (List.mem_filter.1 hc).2
  have : decide (c ∈ d.pinned) = false := by
    cases hq : decide (c ∈ d.pinned)
    · rfl
    · simp_all [held]
  simp [stored, this]

theorem InvW_of_Inv {d : Disk Fp} (h : Inv partOf d) : InvW partOf d :=
  ⟨h.part_ok, h.cached_in_runs, h.pinned_nodup, h.runs_nodup⟩

/-- Any answer-preserving state gives the same late states and the same admission. -/
theorem same_stored_same_late {d d' : Disk Fp} (h : Inv partOf d) (h' : InvW partOf d')
    (hs : ∀ x, stored partOf d' x = stored partOf d x) (batch : List Fp) :
    late partOf d' batch = late partOf d batch := by
  rw [late_eq_W h', late_eq h]
  exact newOf_congr hs batch

/-! The listing stops after the first `k` runs. -/

def listPartial (partOf : Fp → Nat) (P : Nat) (k : Nat) (d : Disk Fp) : Disk Fp :=
  { d with runs := d.runs ++ (sweepRuns partOf P d.pinned).take k }

theorem runsU_take_drop (rs : List (Nat × List Fp)) (k : Nat) :
    runsU rs = runsU (rs.take k) ++ runsU (rs.drop k) := by
  rw [← runsU_append, List.take_append_drop]

theorem mem_runsU_take {rs : List (Nat × List Fp)} {k : Nat} {x : Fp} (h : x ∈ runsU (rs.take k)) :
    x ∈ runsU rs := by
  rw [runsU_take_drop rs k, List.mem_append]; exact Or.inl h

theorem listPartial_inv (_hP : ∀ x, partOf x < P) (k : Nat) {d : Disk Fp} (h : Inv partOf d) :
    InvW partOf (listPartial partOf P k d) := by
  have hnew : ∀ x, x ∈ runsU ((sweepRuns partOf P d.pinned).take k) → x ∈ d.pinned := fun x hx =>
    ((mem_sweepRuns partOf d.pinned P x).1 (mem_runsU_take hx)).1
  have hpart : ∀ r ∈ d.runs ++ (sweepRuns partOf P d.pinned).take k, ∀ x ∈ r.2, partOf x = r.1 := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h.part_ok r hr
    · exact sweepRuns_part partOf d.pinned P r (List.mem_of_mem_take hr)
  refine ⟨hpart, ?_, h.pinned_nodup, ?_⟩
  · intro x hx
    show inRuns partOf (d.runs ++ _) x = true
    exact (inRuns_append _ _ x).2 (Or.inl (h.cached_in_runs x hx))
  · show (runsU (d.runs ++ (sweepRuns partOf P d.pinned).take k)).Nodup
    rw [runsU_append, List.nodup_append]
    refine ⟨h.runs_nodup, ?_, ?_⟩
    · have := nodup_sweepRuns partOf d.pinned h.pinned_nodup P
      rw [runsU_take_drop _ k, List.nodup_append] at this
      exact this.1
    · intro a ha b hb hab
      subst hab
      have h1 := (inRuns_iff_mem partOf d.runs h.part_ok a).2 ha
      rw [h.pinned_new a (hnew a hb)] at h1
      cases h1

theorem listPartial_stored (_hP : ∀ x, partOf x < P) (k : Nat) (d : Disk Fp) (x : Fp)
    (_h : Inv partOf d) :
    stored partOf (listPartial partOf P k d) x = stored partOf d x := by
  have hnew : ∀ x, x ∈ runsU ((sweepRuns partOf P d.pinned).take k) → x ∈ d.pinned := fun x hx =>
    ((mem_sweepRuns partOf d.pinned P x).1 (mem_runsU_take hx)).1
  have hpart : ∀ r ∈ (sweepRuns partOf P d.pinned).take k, ∀ x ∈ r.2, partOf x = r.1 := fun r hr =>
    sweepRuns_part partOf d.pinned P r (List.mem_of_mem_take hr)
  apply Bool.eq_iff_iff.2
  have hin : inRuns partOf ((sweepRuns partOf P d.pinned).take k) x = true → x ∈ d.pinned := fun hh =>
    hnew x ((inRuns_iff_mem partOf _ hpart x).1 hh)
  simp only [stored, listPartial, Bool.or_eq_true, decide_eq_true_eq, inRuns_append]
  constructor
  · rintro (h1 | h1 | h1)
    · exact Or.inl h1
    · exact Or.inr h1
    · exact Or.inl (hin h1)
  · rintro (h1 | h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)

/-- A sweep that stops after any prefix of its listing: the state keeps the invariant (without "pinned in
no run"), answers every lookup as before, and takes the next batch as before. -/
theorem listPartial_sound (hP : ∀ x, partOf x < P) (k : Nat) {d : Disk Fp} (h : Inv partOf d) :
    InvW partOf (listPartial partOf P k d) ∧
    (∀ x, check partOf (listPartial partOf P k d) x = check partOf d x) ∧
    (∀ batch, late partOf (listPartial partOf P k d) batch = late partOf d batch) := by
  have hi := listPartial_inv hP k h
  have hs := listPartial_stored hP k d
  refine ⟨hi, fun x => ?_, fun batch => same_stored_same_late h hi (fun x => hs x h) batch⟩
  rw [check_eq_stored_W hi, hs x h, ← check_eq_stored h]

/-! The listing is complete and R is rebuilt on the shards of `S` only. -/

def rebuildPartial (partOf : Fp → Nat) (P : Nat) (S keep : Fp → Bool) (d : Disk Fp) : Disk Fp :=
  { runs := d.runs ++ sweepRuns partOf P d.pinned
    pinned := d.pinned.filter (fun x => !S x)
    cached := ((d.pinned ++ d.cached).filter (fun x => S x && keep x)) ++
      d.cached.filter (fun x => !S x) }

theorem rebuildPartial_inv (hP : ∀ x, partOf x < P) (S keep : Fp → Bool) {d : Disk Fp}
    (h : Inv partOf d) : InvW partOf (rebuildPartial partOf P S keep d) := by
  have hov := overlap_inv hP h
  have hmem : ∀ x, inRuns partOf (d.runs ++ sweepRuns partOf P d.pinned) x = true ↔
      inRuns partOf d.runs x = true ∨ x ∈ d.pinned := fun x => by
    rw [inRuns_append, inRuns_sweepRuns hP]
  refine ⟨hov.part_ok, ?_, ?_, hov.runs_nodup⟩
  · intro x hx
    show inRuns partOf (d.runs ++ sweepRuns partOf P d.pinned) x = true
    rw [hmem]
    have : x ∈ (d.pinned ++ d.cached).filter (fun x => S x && keep x) ∨ x ∈ d.cached.filter (fun x => !S x) :=
      List.mem_append.1 hx
    rcases this with h1 | h1
    · rcases List.mem_append.1 (List.mem_filter.1 h1).1 with h2 | h2
      · exact Or.inr h2
      · exact Or.inl (h.cached_in_runs x h2)
    · exact Or.inl (h.cached_in_runs x (List.mem_filter.1 h1).1)
  · exact h.pinned_nodup.filter _

theorem rebuildPartial_stored (hP : ∀ x, partOf x < P) (S keep : Fp → Bool) (d : Disk Fp)
    (_h : Inv partOf d) (x : Fp) :
    stored partOf (rebuildPartial partOf P S keep d) x = stored partOf d x := by
  apply Bool.eq_iff_iff.2
  simp only [stored, rebuildPartial, Bool.or_eq_true, decide_eq_true_eq, inRuns_append,
    inRuns_sweepRuns hP, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro (⟨h1, _⟩ | h1 | h1)
    · exact Or.inl h1
    · exact Or.inr h1
    · exact Or.inl h1
  · rintro (h1 | h1)
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)

/-- A sweep that stops during the rebuild of R, after the whole listing and on any set `S` of shards:
sound in the same way. -/
theorem rebuildPartial_sound (hP : ∀ x, partOf x < P) (S keep : Fp → Bool) {d : Disk Fp}
    (h : Inv partOf d) :
    InvW partOf (rebuildPartial partOf P S keep d) ∧
    (∀ x, check partOf (rebuildPartial partOf P S keep d) x = check partOf d x) ∧
    (∀ batch, late partOf (rebuildPartial partOf P S keep d) batch = late partOf d batch) := by
  have hi := rebuildPartial_inv hP S keep h
  have hs := rebuildPartial_stored hP S keep d h
  refine ⟨hi, fun x => ?_, fun batch => same_stored_same_late h hi (fun x => hs x) batch⟩
  rw [check_eq_stored_W hi, hs x, ← check_eq_stored h]

/-- A failed move at any point: the seen set is still the RAM table, read as before; any runs listed
so far (`k` of them) are not read, because `seen_disk.on` is not set (`seen_disk.rs:340`). -/
theorem move_fail_reads_table (t : List Fp) (_k : Nat) (x : Fp) :
    Store.storedB partOf (Store.ram t) x = decide (x ∈ t) := rfl

end FailFull


/-! ## Round 3, item C: late states stored at the level end

After the move a chunk's candidates are not stored when the chunk joins: they wait in the candidate file,
their fingerprints are `Wait` entries in R, and the confirm pass at the level end decides and stores them
(`seen_level_end`, `seen_disk.rs:425`; `phase_b`, `seen_late.rs:96`; the `Wait` entries: `flat.rs`
`admit_claim`). In between, a lookup of a pending fingerprint answers "known": a duplicate, no new
candidate. Here `pending` is that list (the candidates that no run holds, once each, in first-claim
order). `chunkP` is a chunk join, `sweepP` a sweep of R at a join, `flushP` the level end. -/

section Pending
variable {Fp : Type} [DecidableEq Fp] {partOf : Fp → Nat} {P : Nat}

structure PDisk (Fp : Type) where
  d : Disk Fp
  pending : List Fp

/-- A fingerprint is known when it is stored or pending. -/
def known (partOf : Fp → Nat) (pd : PDisk Fp) (x : Fp) : Bool :=
  stored partOf pd.d x || decide (x ∈ pd.pending)

def chunkP (partOf : Fp → Nat) (pd : PDisk Fp) (b : List Fp) : PDisk Fp :=
  { pd with pending := pd.pending ++ newOf (known partOf pd) b }

def sweepP (partOf : Fp → Nat) (P : Nat) (keep : Fp → Bool) (pd : PDisk Fp) : PDisk Fp :=
  { pd with d := sweep partOf P keep pd.d }

/-- The level end: the confirm pass stores the pending states. -/
def flushP (partOf : Fp → Nat) (pd : PDisk Fp) : PDisk Fp :=
  ⟨admit partOf pd.d pd.pending, []⟩

inductive EvP (Fp : Type) where
  | chunk (b : List Fp)
  | sweep (keep : Fp → Bool)

def EvP.apply (partOf : Fp → Nat) (P : Nat) : EvP Fp → PDisk Fp → PDisk Fp
  | .chunk b, pd => chunkP partOf pd b
  | .sweep keep, pd => sweepP partOf P keep pd

def runP (partOf : Fp → Nat) (P : Nat) (evs : List (EvP Fp)) (pd : PDisk Fp) : PDisk Fp :=
  evs.foldl (fun pd e => e.apply partOf P pd) pd

def batchesOf : List (EvP Fp) → List Fp
  | [] => []
  | .chunk b :: es => b ++ batchesOf es
  | .sweep _ :: es => batchesOf es

structure PInv (partOf : Fp → Nat) (pd : PDisk Fp) : Prop where
  inv : Inv partOf pd.d
  nodup : pd.pending.Nodup
  unstored : ∀ x ∈ pd.pending, stored partOf pd.d x = false

theorem newOf_self (p : Fp → Bool) : ∀ (L acc : List Fp), (acc ++ L).Nodup →
    (∀ x ∈ L, p x = false) → L.foldl (newStep p) acc = acc ++ L
  | [], acc, _, _ => by simp
  | c :: cs, acc, hn, hp => by
    have hca : c ∉ acc := by
      intro hc
      rw [List.nodup_append] at hn
      exact hn.2.2 c hc c (by simp) rfl
    have hs : newStep p acc c = acc ++ [c] := by simp [newStep, hca, hp c (by simp)]
    rw [List.foldl_cons, hs, newOf_self p cs (acc ++ [c]) (by simpa using hn)
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))]
    simp

theorem chunkP_inv {pd : PDisk Fp} (h : PInv partOf pd) (b : List Fp) :
    PInv partOf (chunkP partOf pd b) := by
  have hm : ∀ x, x ∈ newOf (known partOf pd) b ↔ x ∈ b ∧ known partOf pd x = false :=
    fun x => mem_newOf _ _ x
  refine ⟨h.inv, ?_, ?_⟩
  · show (pd.pending ++ newOf (known partOf pd) b).Nodup
    rw [List.nodup_append]
    refine ⟨h.nodup, nodup_newOf _ _, ?_⟩
    intro a ha c hc hac
    subst hac
    have := ((hm a).1 hc).2
    simp [known, ha] at this
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.unstored x hx
    · have := ((hm x).1 hx).2
      simp only [known, Bool.or_eq_false_iff] at this
      exact this.1

theorem sweepP_inv (hP : ∀ x, partOf x < P) (keep : Fp → Bool) {pd : PDisk Fp} (h : PInv partOf pd) :
    PInv partOf (sweepP partOf P keep pd) := by
  refine ⟨sweep_inv hP keep h.inv, h.nodup, fun x hx => ?_⟩
  show stored partOf (sweep partOf P keep pd.d) x = false
  rw [sweep_stored hP keep h.inv x]
  exact h.unstored x hx

/-- In between, a pending fingerprint is known (a lookup finds a duplicate, sends nothing); after a chunk,
exactly the old known set and the chunk's batch is known. -/
theorem known_chunkP (pd : PDisk Fp) (b : List Fp) (x : Fp) :
    known partOf (chunkP partOf pd b) x = true ↔ known partOf pd x = true ∨ x ∈ b := by
  have hm : x ∈ newOf (known partOf pd) b ↔ x ∈ b ∧ known partOf pd x = false := mem_newOf _ _ x
  simp only [known, chunkP, Bool.or_eq_true, decide_eq_true_eq, List.mem_append]
  by_cases h1 : stored partOf pd.d x = true
  · simp [h1]
  · have h1' : stored partOf pd.d x = false := by simpa using h1
    by_cases h2 : x ∈ pd.pending
    · simp [h2]
    · have : known partOf pd x = false := by simp [known, h1', h2]
      simp only [this] at hm
      simp [h1, h2]
      simpa using hm

theorem known_sweepP (hP : ∀ x, partOf x < P) (keep : Fp → Bool) {pd : PDisk Fp} (h : PInv partOf pd)
    (x : Fp) : known partOf (sweepP partOf P keep pd) x = known partOf pd x := by
  simp only [known, sweepP]
  rw [sweep_stored hP keep h.inv x]

theorem runP_inv (hP : ∀ x, partOf x < P) :
    ∀ (evs : List (EvP Fp)) (pd : PDisk Fp), PInv partOf pd → PInv partOf (runP partOf P evs pd)
  | [], _, h => h
  | .chunk b :: evs, _, h => runP_inv hP evs _ (chunkP_inv h b)
  | .sweep k :: evs, _, h => runP_inv hP evs _ (sweepP_inv hP k h)

/-- The pending list after any chunks and sweeps: the old pending states and the new states of the whole
batch, decided against what was known before, once each, in first-claim order. -/
theorem runP_pending (hP : ∀ x, partOf x < P) :
    ∀ (evs : List (EvP Fp)) (pd : PDisk Fp), PInv partOf pd →
      (runP partOf P evs pd).pending = pd.pending ++ newOf (known partOf pd) (batchesOf evs)
  | [], pd, _ => by simp [runP, batchesOf, newOf]
  | .chunk b :: evs, pd, h => by
    have ih := runP_pending hP evs (chunkP partOf pd b) (chunkP_inv h b)
    have e : runP partOf P (.chunk b :: evs) pd = runP partOf P evs (chunkP partOf pd b) := rfl
    rw [e, ih]
    have hk : ∀ x, known partOf (chunkP partOf pd b) x =
        (known partOf pd x || decide (x ∈ newOf (known partOf pd) b)) := by
      intro x
      simp only [known, chunkP, List.mem_append]
      cases stored partOf pd.d x <;> cases hx : decide (x ∈ pd.pending) <;>
        cases hy : decide (x ∈ newOf (known partOf pd) b) <;> simp_all
    simp only [batchesOf]
    rw [newOf_append, newOf_congr hk]
    simp [chunkP, List.append_assoc]
  | .sweep k :: evs, pd, h => by
    have ih := runP_pending hP evs (sweepP partOf P k pd) (sweepP_inv hP k h)
    have e : runP partOf P (.sweep k :: evs) pd = runP partOf P evs (sweepP partOf P k pd) := rfl
    rw [e, ih]
    simp only [batchesOf]
    have hk : ∀ x, known partOf (sweepP partOf P k pd) x = known partOf pd x := known_sweepP hP k h
    rw [newOf_congr hk]
    rfl

theorem runP_stored (hP : ∀ x, partOf x < P) :
    ∀ (evs : List (EvP Fp)) (pd : PDisk Fp), PInv partOf pd → ∀ x,
      stored partOf (runP partOf P evs pd).d x = stored partOf pd.d x
  | [], _, _, _ => rfl
  | .chunk b :: evs, pd, h, x => runP_stored hP evs _ (chunkP_inv h b) x
  | .sweep k :: evs, pd, h, x => by
    have := runP_stored hP evs _ (sweepP_inv hP k h) x
    rw [show runP partOf P (.sweep k :: evs) pd = runP partOf P evs (sweepP partOf P k pd) from rfl,
      this]
    exact sweep_stored hP k h.inv x

/-- The level end after any chunks and sweeps: the stored set is the old one and the batches, the
invariant holds, and no pending state is left. -/
theorem flush_after (hP : ∀ x, partOf x < P) (evs : List (EvP Fp)) {pd : PDisk Fp}
    (h : PInv partOf pd) (hpd : pd.pending = []) :
    Inv partOf (flushP partOf (runP partOf P evs pd)).d ∧
    (flushP partOf (runP partOf P evs pd)).pending = [] ∧
    ∀ x, stored partOf (flushP partOf (runP partOf P evs pd)).d x = true ↔
      stored partOf pd.d x = true ∨ x ∈ batchesOf evs := by
  have hr := runP_inv hP evs pd h
  refine ⟨admit_inv hr.inv _, rfl, fun x => ?_⟩
  show stored partOf (admit partOf (runP partOf P evs pd).d (runP partOf P evs pd).pending) x = true ↔ _
  rw [admit_stored hr.inv, runP_stored hP evs pd h x]
  have hp := runP_pending hP evs pd h
  rw [hpd] at hp
  have hmem : x ∈ (runP partOf P evs pd).pending ↔ x ∈ batchesOf evs ∧ known partOf pd x = false := by
    rw [hp]; simp [mem_newOf]
  have hk : known partOf pd x = stored partOf pd.d x := by simp [known, hpd]
  rw [hmem, hk]
  by_cases hs : stored partOf pd.d x = true
  · simp [hs]
  · have : stored partOf pd.d x = false := by simpa using hs
    simp [this]

/-- Without sweeps, the pending list and the level end give exactly the state of the model that stores
each chunk's new states at once (`admit` of the whole batch). -/
theorem pending_equals_immediate (hP : ∀ x, partOf x < P) (bs : List (List Fp)) {d : Disk Fp}
    (h : Inv partOf d) :
    flushP partOf (runP partOf P (bs.map EvP.chunk) ⟨d, []⟩) = ⟨admit partOf d bs.flatten, []⟩ := by
  have hb : batchesOf (bs.map EvP.chunk) = bs.flatten := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [batchesOf, ih]
  have hpi : PInv partOf (⟨d, []⟩ : PDisk Fp) := ⟨h, List.nodup_nil, by simp⟩
  have hr := runP_inv hP (bs.map EvP.chunk) _ hpi
  have hp := runP_pending hP (bs.map EvP.chunk) _ hpi
  have hdd : ∀ (bs : List (List Fp)) (pd : PDisk Fp),
      (runP partOf P (bs.map EvP.chunk) pd).d = pd.d := by
    intro bs
    induction bs with
    | nil => intro pd; rfl
    | cons b bs ih => intro pd; exact ih _
  rw [hb] at hp
  simp only [List.nil_append] at hp
  have hk : known partOf (⟨d, []⟩ : PDisk Fp) = stored partOf d := by
    funext x; simp [known]
  rw [hk] at hp
  have hl : late partOf d (runP partOf P (bs.map EvP.chunk) ⟨d, []⟩).pending =
      (runP partOf P (bs.map EvP.chunk) ⟨d, []⟩).pending := by
    rw [late_eq h, hp]
    have := newOf_self (stored partOf d) (newOf (stored partOf d) bs.flatten) []
      (by simpa using nodup_newOf _ _) (fun x hx => ((mem_newOf _ _ x).1 hx).2)
    simpa [newOf] using this
  have hf : flushP partOf (runP partOf P (bs.map EvP.chunk) ⟨d, []⟩) =
      ⟨admit partOf d (runP partOf P (bs.map EvP.chunk) ⟨d, []⟩).pending, []⟩ := by
    simp only [flushP, hdd]
  rw [hf]
  congr 1
  simp only [admit]
  rw [hl, hp, late_eq h]

end Pending


/-! ## Round 3, item D: exact mode in full

In exact mode the old table holds states, not fingerprints (`visited.rs:~160-370`): a primary slot per
fingerprint and, for the states that share it, a collision vector (`collisions: HashMap<Fingerprint,
Vec<Slot>>`, `visited.rs:180`; the claim `claim_fingerprint_until_collision`, `visited/claims.rs:80-125`
looks in the primary slot, then in the vector, and pushes a new state onto the vector). A bucket `B f`
below is that primary slot (the head) followed by the vector. The seen set on disk then holds states:
runs of kind 3 are ordered by (fingerprint, key) (`seen_exact.rs:1-60`), and the sweep and the move
carry the IDs (`seen_ids.rs`). The generic theorems apply with `Fp := St` and the partition of the
fingerprint (item G of the second version: `exact_move_union`, `exact_collision_both_late`); this section adds the
claim on the table with its collision vector, and the IDs of two colliding states. -/

section ExactFull
variable {St : Type} [DecidableEq St] (fpOf : St → Nat)

/-- A claim on the table of exact mode: found in its bucket (primary slot or vector): not won; else
pushed into the bucket and won. -/
def claimB (st : (Nat → List St) × List St) (s : St) : (Nat → List St) × List St :=
  if s ∈ st.1 (fpOf s) then st
  else (upd st.1 (fpOf s) (st.1 (fpOf s) ++ [s]), st.2 ++ [s])

def runB (xs : List St) (st : (Nat → List St) × List St) : (Nat → List St) × List St :=
  xs.foldl (claimB fpOf) st

/-- The bucket invariant: a bucket has no repeated state and holds only states of its fingerprint. -/
structure BInv (B : Nat → List St) : Prop where
  nodup : ∀ f, (B f).Nodup
  fp : ∀ f s, s ∈ B f → fpOf s = f

/-- For every order of the claims: the table holds the old states and the claimed ones; each new state is
won exactly once (winners without repeat); two distinct states with one fingerprint are both kept. -/
theorem runB_spec :
    ∀ (xs : List St) (B : Nat → List St) (w : List St), BInv fpOf B → w.Nodup →
      (∀ x ∈ w, x ∈ B (fpOf x)) →
      BInv fpOf (runB fpOf xs (B, w)).1 ∧
      (∀ u, u ∈ (runB fpOf xs (B, w)).1 (fpOf u) ↔ u ∈ B (fpOf u) ∨ u ∈ xs) ∧
      (∀ u, u ∈ (runB fpOf xs (B, w)).2 ↔ u ∈ w ∨ (u ∈ xs ∧ u ∉ B (fpOf u))) ∧
      (runB fpOf xs (B, w)).2.Nodup
  | [], B, w, hB, hn, _ => by simp [runB, hB, hn]
  | y :: xs, B, w, hB, hn, hw => by
    by_cases hy : y ∈ B (fpOf y)
    · have e : runB fpOf (y :: xs) (B, w) = runB fpOf xs (B, w) := by simp [runB, claimB, hy]
      rw [e]
      obtain ⟨a, b, c, d⟩ := runB_spec xs B w hB hn hw
      refine ⟨a, fun u => ?_, fun u => ?_, d⟩
      · rw [b u]
        by_cases hu : u = y
        · subst hu; simp [hy]
        · simp [hu]
      · rw [c u]
        by_cases hu : u = y
        · subst hu; simp [hy]
        · simp [hu]
    · have e : runB fpOf (y :: xs) (B, w) =
          runB fpOf xs (upd B (fpOf y) (B (fpOf y) ++ [y]), w ++ [y]) := by
        simp [runB, claimB, hy]
      rw [e]
      have hB' : BInv fpOf (upd B (fpOf y) (B (fpOf y) ++ [y])) := by
        refine ⟨fun f => ?_, fun f s hs => ?_⟩
        · by_cases hf : f = fpOf y
          · subst hf; rw [upd_same]; exact nodup_snoc (hB.nodup _) hy
          · rw [upd_ne _ _ _ _ hf]; exact hB.nodup f
        · by_cases hf : f = fpOf y
          · subst hf; rw [upd_same] at hs
            rcases List.mem_append.1 hs with hs | hs
            · exact hB.fp _ s hs
            · simp at hs; rw [hs]
          · rw [upd_ne _ _ _ _ hf] at hs; exact hB.fp f s hs
      have hwy : y ∉ w := fun h => hy (hw y h)
      obtain ⟨a, b, c, d⟩ := runB_spec xs (upd B (fpOf y) (B (fpOf y) ++ [y])) (w ++ [y]) hB'
        (nodup_snoc hn hwy) (by
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · by_cases hf : fpOf x = fpOf y
            · have hx' := hw x hx
              rw [hf] at hx' ⊢; rw [upd_same]; exact List.mem_append.2 (Or.inl hx')
            · rw [upd_ne _ _ _ _ hf]; exact hw x hx
          · simp at hx; subst hx; rw [upd_same]; simp)
      refine ⟨a, fun u => ?_, fun u => ?_, d⟩
      · rw [b u]
        by_cases hf : fpOf u = fpOf y
        · rw [hf, upd_same]
          by_cases hu : u = y
          · subst hu; simp
          · have : u ∈ B (fpOf y) ++ [y] ↔ u ∈ B (fpOf y) := by simp [hu]
            rw [this, ← hf]; simp [hu]
        · rw [upd_ne _ _ _ _ hf]
          have : u ≠ y := fun h => hf (by rw [h])
          simp [this]
      · rw [c u]
        by_cases hf : fpOf u = fpOf y
        · rw [hf, upd_same]
          by_cases hu : u = y
          · subst hu; simp [hy]
          · simp [hu, ← hf]
        · rw [upd_ne _ _ _ _ hf]
          have : u ≠ y := fun h => hf (by rw [h])
          simp [this]

/-- Two distinct colliding states claimed in either order are both won, once each. -/
theorem collision_both_won {s s' : St} (_hne : s ≠ s') (_hfp : fpOf s = fpOf s')
    (B : Nat → List St) (hB : BInv fpOf B) (h1 : s ∉ B (fpOf s)) (h2 : s' ∉ B (fpOf s')) :
    s ∈ (runB fpOf [s, s'] (B, [])).2 ∧ s' ∈ (runB fpOf [s, s'] (B, [])).2 ∧
    (runB fpOf [s, s'] (B, [])).2.Nodup := by
  obtain ⟨_, _, c, d⟩ := runB_spec fpOf [s, s'] B [] hB List.nodup_nil (by simp)
  refine ⟨(c s).2 (Or.inr ⟨by simp, h1⟩), (c s').2 (Or.inr ⟨by simp, h2⟩), d⟩

variable (part : Nat → Nat)

/-- The IDs in exact mode: two colliding states keep their own IDs, distinct, through any batches and
sweeps (the generic theorem `ids_after_move` with states as the stored items; the lookup compares the
state, the partition reads the fingerprint). -/
theorem exact_two_ids {P : Nat} (hP : ∀ n, part n < P)
    (table : List (St × Nat)) (next : Nat)
    (hnd : (table.map Prod.fst).Nodup)
    (hf : ∀ e ∈ table, ∀ e' ∈ table, e.1 = e'.1 → e.2 = e'.2)
    (hi : ∀ e ∈ table, ∀ e' ∈ table, e.2 = e'.2 → e.1 = e'.1)
    (hb : ∀ e ∈ table, e.2 < next) (ops : List (Op St))
    {s s' : St} {i i' : Nat} (hs : (s, i) ∈ table) (hs' : (s', i') ∈ table) (hne : s ≠ s')
    (_hfp : fpOf s = fpOf s') :
    lookupId (partSt fpOf part) (applyOpsI (partSt fpOf part) P ops (moveI (partSt fpOf part) P table next)) s = some i ∧
    lookupId (partSt fpOf part) (applyOpsI (partSt fpOf part) P ops (moveI (partSt fpOf part) P table next)) s' = some i' ∧
    i ≠ i' := by
  obtain ⟨_, ha, _, _, _⟩ := ids_after_move (partOf := partSt fpOf part) (P := P)
    (fun x => hP (fpOf x)) table next hnd hf hi hb ops
  refine ⟨ha _ hs, ha _ hs', fun h => hne ?_⟩
  exact hi _ hs _ hs' h

end ExactFull

/-! ## A concrete run, as a check that the definitions do what the text says

Fingerprints are numbers, the partition is the remainder by 4. The table `[1, 2, 5]` moves to disk
(three runs: partitions 1 and 2); the batch `[2, 7, 7, 9, 5]` has two duplicates of one new
fingerprint and two old ones; the late states are `7` and `9`, once each. -/

example : (move (fun x : Nat => x % 4) 4 [1, 2, 5]).runs = [(1, [1, 5]), (2, [2])] := by decide

example : late (fun x : Nat => x % 4) (move (fun x : Nat => x % 4) 4 [1, 2, 5]) [2, 7, 7, 9, 5] =
    [7, 9] := by decide

example : check (fun x : Nat => x % 4)
    (applyOps 4 (fun x : Nat => x % 4) [.batch [2, 7, 7, 9, 5], .sweepR (fun _ => false)]
      (move (fun x : Nat => x % 4) 4 [1, 2, 5])) 9 = true := by decide

example : check (fun x : Nat => x % 4)
    (applyOps 4 (fun x : Nat => x % 4) [.batch [2, 7, 7, 9, 5], .sweepR (fun _ => false)]
      (move (fun x : Nat => x % 4) 4 [1, 2, 5])) 3 = false := by decide

/-! ## Axioms of the main theorems -/

#print axioms move_union
#print axioms move_stored
#print axioms move_inv
#print axioms check_eq_stored
#print axioms check_after_move
#print axioms stored_once_after_move
#print axioms mem_late
#print axioms nodup_late
#print axioms admit_inv
#print axioms admit_stored
#print axioms sweep_inv
#print axioms sweep_stored
#print axioms sweep_check
#print axioms search_indep
#print axioms move_at_level_indep

/-! Items A to G: concrete checks and axioms -/

example : mergeD [[1, 3, 5], [2, 3]] [1, 2, 3, 4, 5] = [true, true, true, false, true] := by decide

example : (phaseB (fun x => decide (x = 9)) [(7, 2, 0), (7, 1, 3), (8, 0, 1), (9, 0, 0), (7, 1, 2)]) = [(0, 1, 8), (1, 2, 7)] := by decide

#print axioms no_false_no
#print axioms excl_not_in_runs
#print axioms advance_ok
#print axioms answerSeen_eq_check
#print axioms lateF_eq
#print axioms admitDirect_inv
#print axioms admitDirect_stored
#print axioms lookup_after_move
#print axioms stored_once_filter
#print axioms chunkRun_eq
#print axioms newOf_append
#print axioms searchC_indep
#print axioms isort_perm
#print axioms sorted_ext
#print axioms inRuns_sortRuns
#print axioms sweepSorted_sorted
#print axioms sweepSorted_part
#print axioms sweepSorted_members
#print axioms mergeD_eq
#print axioms mergeD_inRuns
#print axioms firstsAux_mem
#print axioms mem_phaseB
#print axioms phaseB_sorted
#print axioms phaseB_perm
#print axioms phaseB_fps
#print axioms phaseB_unique
#print axioms overlap_inv
#print axioms overlap_stored
#print axioms overlap_check
#print axioms overlap_late
#print axioms overlap_admit_stored
#print axioms exact_move_union
#print axioms exact_collision_both_late
#print axioms lookupId_iff
#print axioms sweepI_inv
#print axioms admitI_inv
#print axioms moveI_inv
#print axioms merge_keeps_ids
#print axioms ids_after_move
#print axioms ids_kept

#print axioms good_exec
#print axioms exec_cover
#print axioms exec_min_sent
#print axioms claim_seen_sends_nothing
#print axioms phaseB_exec
#print axioms phaseB_indep
#print axioms late_fps_exec
#print axioms lookupSeen_stored
#print axioms wait_not_seen
#print axioms evict_safe
#print axioms ramRun_spec
#print axioms move_at_join
#print axioms pre_move_order
#print axioms dd_nodup
#print axioms listPartial_sound
#print axioms rebuildPartial_sound
#print axioms runP_pending
#print axioms flush_after
#print axioms pending_equals_immediate
#print axioms runB_spec
#print axioms collision_both_won
#print axioms exact_two_ids

#print axioms good_claimD
#print axioms good_joinPubS
#print axioms good_claimS
#print axioms phaseB_good
#print axioms phaseB_exec
#print axioms phaseB_indep
#print axioms late_fps_exec
#print axioms stored_once_level
#print axioms stored_after_level
#print axioms dst_nodup
#print axioms direct_row_visible
#print axioms direct_row_at_confirm
#print axioms unguarded_double_store
#print axioms guarded_single_store

end Talia.Search.SeenMove
