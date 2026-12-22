import Talia.Core

/-!
# Discovery-order numbering does not depend on the worker count

Statements about the join step of one level of the breadth-first search, in the modes
`--deterministic` and `--tlc-parity` (the worker loop in discovery order, `src/explore/worker_discovery.rs`), and
about the whole search by induction on the levels.

The model (abstract, not the Rust code):

- A state has any type `σ` with decidable equality. The graph is a function `succ : σ → List σ`;
  the index of a successor in the list is the transition index `t`.
- A level is a `List σ` in numbering order. The position `p` of a parent in it is its index.
- A candidate `Cand` is `(pos, t, st)`: the parent position, the transition index and the
  state reached. `levelCands succ lv` is the list of ALL candidates of a level, in the order of
  one thread. The workers produce exactly this multiset, in any partition and any interleaving:
  the list that arrives at the join is any permutation of it (`arr`).
- `nextLevel seen cs` is the join: drop the candidates whose state is in `seen`; for each new
  state keep the candidate with the smallest `(pos, t)`; order the kept candidates by that pair.
- `seqLevel` is the one-worker run: parents in order, transitions in order, a state is appended
  the first time it is seen.

What is proved (no unfinished proof, no extra assumption, no `native_decide`; see the printed list at the end):

1. `nextLevel_perm`: `nextLevel` gives the same list (states, order, parents) for any two
   permutations of the candidates.
2. `nextLevel_eq_seqLevel`: it equals the one-worker level.
3. `parLevels_eq_seqLevels`, `numbering_eq`: the lists of levels, hence every number and parent,
   are those of the one-worker run, for any choice of arrival order at each level.
4. `nextLevel_parent`, `seqLevels_depth`: the recorded parent of a state is a real parent in the
   previous level; a state in level `n` is reachable in `n` steps and in no fewer.
5. `joinChunks_eq_seqLevel`: joining the chunks of positions one after another (each chunk in
   any arrival order) gives the same level.
A. `nextLevel_drop`, `nextLevel_keepRun`: the worker's early drop (seen, or a wait in R with a
   key at most the new one) does not change the join; the unsafe rule "keep the first" is shown
   wrong by an `example`.
B. `arrivalLevel` and the `example`s after it: the arrival-order numbering of the RAM levels
   depends on the interleaving (two interleavings, different numbers and parents).
C. `initDet_perm`, `initDet_spec`, `initPar_spec`, `numbering_eq_det`, `numbering_eq_par`: the
   initial level (sorted by key and deduplicated, or in generation order and deduplicated) and
   the whole search from it.
D. `parLevelsN_eq_seqLevelsN`, `seqLevelsN_flatten` (`--max-states`), `parRun_eq_seqRun`
   (`--tlc-parity` deadlock stop, with the transition count), and two `example`s.
E. `nextLevel_map`, `parLevelsFp_eq` (fingerprint injective on reachable states),
   `parLevelsFp_arr_indep`, `fp_winner_min` (no injectivity needed).
F. `levels_reorder_invariant`, `reorder_changes_numbers`: the level sets and depths do not
   depend on the order of the successors; the numbers do.
G. `numbering_nodup_par`, `seqRun_transitions`, `transitions_par`: each state is numbered once;
   the transitions counted are the out-degrees of the numbered states; both equal the
   one-worker run.

What the model leaves out (it says nothing about these):

- Fingerprint collisions are only treated by item E: with collisions the run is still
  independent of the arrival order, but it is not the state-level run.
- Files, blocks, partitions, the late file, runs, pending tickets, stops other than item D, the ordered path,
  the reported deadlock state. Run-time errors only as `ErrorStop.lean` states them (`proofs/README.md`).
- The levels that RAM numbers by arrival order before the seen set moves
  (`worker_store.rs:25-39`, `next_level` `:341`). The code path that this file models is the
  one of the discovery modes, which run the candidate protocol from level 0
  (`start_discovery`, `worker_discovery.rs`). The file does not say that the old RAM path
  numbers this way; item B shows that it does not.
- That the Rust code implements `nextLevel`. That is a statement about code, tested by the
  self models `tests/self/parallel_search/search.tal` and `tests/self/seen_files/confirm.tal`.
- That `succ` is a function: expanding a state twice gives the same successors in the same
  order. The code checks this at phase B ("a successor changed between two expansions").
-/

set_option linter.unusedSectionVars false

namespace Talia.Search.DiscoveryOrder

universe u

/-- A candidate: the position of the parent in the previous level, the transition index, and
the state reached. Rust: `Cand` (`seen_candidates.rs`; fields `position`, `t`, `fp`). -/
structure Cand (σ : Type u) where
  pos : Nat
  t : Nat
  st : σ

variable {σ : Type u} [DecidableEq σ]

/-- The order key of a candidate. Rust: `(row.position, row.t)`
(`seen_pending_publish.rs:238`; heap key in `seen_late.rs:118,131`). -/
def Cand.key (c : Cand σ) : Nat × Nat := (c.pos, c.t)

/-- Lexicographic `≤` on keys, as a `Bool`. -/
def keyLe (a b : Nat × Nat) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

/-- Order of candidates by key. Rust: the `(position, t)` order of the late file
(`seen_late.rs` header: "merged by (parent position, t)"). -/
def candLe (a b : Cand σ) : Bool := keyLe a.key b.key

/-- Strict order of candidates by key. -/
def candLt (a b : Cand σ) : Prop := a.pos < b.pos ∨ (a.pos = b.pos ∧ a.t < b.t)

/-- Sort candidates by key. Rust: `batch.sort_unstable_by_key(|row| (row.position, row.t))`
(`seen_pending_publish.rs:238`) and the heap merge of `seen_late.rs`. -/
def sortCands (cs : List (Cand σ)) : List (Cand σ) := List.mergeSort cs candLe

/-- The keys of the candidates are pairwise different. The candidates of a level are such a list
(`levelCands_distinct`): a transition `(p, t)` is one candidate. -/
def Distinct (cs : List (Cand σ)) : Prop := (cs.map Cand.key).Nodup

/-! ### Facts about keys -/

theorem keyLe_trans {a b c : Nat × Nat} (h1 : keyLe a b = true) (h2 : keyLe b c = true) :
    keyLe a c = true := by
  simp only [keyLe, decide_eq_true_eq] at *; omega

theorem keyLe_total (a b : Nat × Nat) : (keyLe a b || keyLe b a) = true := by
  simp only [keyLe, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem keyLe_antisymm {a b : Nat × Nat} (h1 : keyLe a b = true) (h2 : keyLe b a = true) :
    a = b := by
  simp only [keyLe, decide_eq_true_eq] at *
  exact Prod.ext (by omega) (by omega)

theorem keyLe_refl (a : Nat × Nat) : keyLe a a = true := by
  simp [keyLe]

theorem Distinct.tail {c : Cand σ} {cs : List (Cand σ)} (h : Distinct (c :: cs)) : Distinct cs := by
  unfold Distinct at *
  simp only [List.map_cons, List.nodup_cons] at h
  exact h.2

theorem Distinct.sublist {cs ds : List (Cand σ)} (hs : List.Sublist ds cs) (h : Distinct cs) :
    Distinct ds :=
  List.Nodup.sublist (hs.map _) h

theorem Distinct.perm {cs ds : List (Cand σ)} (hp : List.Perm cs ds) (h : Distinct cs) :
    Distinct ds :=
  (hp.map _).nodup_iff.mp h

/-- In a list with distinct keys, a key names one element. -/
theorem Distinct.key_inj : ∀ {cs : List (Cand σ)}, Distinct cs →
    ∀ {x y : Cand σ}, x ∈ cs → y ∈ cs → x.key = y.key → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | c :: cs, h, x, y, hx, hy, hxy => by
    have h' := h.tail
    have hn : c.key ∉ cs.map Cand.key := by
      unfold Distinct at h
      simp only [List.map_cons, List.nodup_cons] at h
      exact h.1
    rcases List.mem_cons.mp hx with hx1 | hx1
    · rcases List.mem_cons.mp hy with hy1 | hy1
      · rw [hx1, hy1]
      · subst hx1
        exact absurd (hxy ▸ List.mem_map_of_mem hy1) hn
    · rcases List.mem_cons.mp hy with hy1 | hy1
      · subst hy1
        exact absurd (hxy ▸ List.mem_map_of_mem hx1) hn
      · exact Distinct.key_inj h' hx1 hy1 hxy

/-- A sorted list with distinct keys is determined by its elements: two sorted permutations
of one list are equal. -/
theorem sorted_perm_unique : ∀ {l1 l2 : List (Cand σ)}, List.Perm l1 l2 → Distinct l1 →
    l1.Pairwise (fun a b => candLe a b = true) → l2.Pairwise (fun a b => candLe a b = true) →
    l1 = l2
  | [], l2, hp, _, _, _ => by
    cases l2 with
    | nil => rfl
    | cons b t2 => exact absurd hp.length_eq (by simp)
  | a :: t1, l2, hp, hd, h1, h2 => by
    cases l2 with
    | nil => exact absurd hp.length_eq (by simp)
    | cons b t2 =>
      have ha : a ∈ b :: t2 := hp.mem_iff.mp (List.mem_cons_self)
      have hb : b ∈ a :: t1 := hp.symm.mem_iff.mp (List.mem_cons_self)
      have hab : a = b := by
        rcases List.mem_cons.mp hb with hb' | hb'
        · exact hb'.symm
        · rcases List.mem_cons.mp ha with ha' | ha'
          · exact ha'
          · have l1 : candLe a b = true := (List.pairwise_cons.mp h1).1 b hb'
            have l2 : candLe b a = true := (List.pairwise_cons.mp h2).1 a ha'
            exact hd.key_inj (List.mem_cons_self) (List.mem_cons_of_mem _ hb')
              (keyLe_antisymm l1 l2)
      subst hab
      have := sorted_perm_unique (List.Perm.cons_inv hp) hd.tail (List.pairwise_cons.mp h1).2
        (List.pairwise_cons.mp h2).2
      rw [this]

theorem pairwise_sortCands (cs : List (Cand σ)) :
    (sortCands cs).Pairwise (fun a b => candLe a b = true) :=
  List.sorted_mergeSort (le := candLe) (fun _ _ _ h1 h2 => keyLe_trans h1 h2)
    (fun a b => keyLe_total a.key b.key) cs

theorem sortCands_perm (cs : List (Cand σ)) : List.Perm (sortCands cs) cs :=
  List.mergeSort_perm cs candLe

theorem sortCands_of_sorted {cs : List (Cand σ)}
    (h : cs.Pairwise (fun a b => candLe a b = true)) : sortCands cs = cs :=
  List.mergeSort_of_sorted h

/-! ### The join -/

/-- The candidate `c` is kept: its state is new, and no candidate for the same state has a
smaller key. Rust: phase A of the confirm pass keeps "the parent and t of its smallest
(position, t)" for each fingerprint not in a run (`seen_confirm.rs` header). -/
def IsWinner (seen : List σ) (cs : List (Cand σ)) (c : Cand σ) : Prop :=
  c.st ∉ seen ∧ ∀ d ∈ cs, d.st = c.st → keyLe c.key d.key = true

instance (seen : List σ) (cs : List (Cand σ)) (c : Cand σ) : Decidable (IsWinner seen cs c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The kept candidates, in the order of the input list. -/
def winners (seen : List σ) (cs : List (Cand σ)) : List (Cand σ) :=
  cs.filter (fun c => decide (IsWinner seen cs c))

/-- The join of one level: the kept candidates, ordered by their key. The result is the next
level, with its parents: the candidate `(pos, t, st)` numbers `st`, and `pos` is its parent.
Rust: phase A + phase B of the confirm pass (`seen_confirm.rs`, `seen_late.rs`), with
`LateOrder::Discovery`. -/
def nextLevel (seen : List σ) (cs : List (Cand σ)) : List (Cand σ) :=
  sortCands (winners seen cs)

theorem winners_sublist (seen : List σ) (cs : List (Cand σ)) :
    List.Sublist (winners seen cs) cs :=
  List.filter_sublist

theorem mem_winners {seen : List σ} {cs : List (Cand σ)} {c : Cand σ} :
    c ∈ winners seen cs ↔ c ∈ cs ∧ IsWinner seen cs c := by
  simp [winners]

theorem winners_perm {seen : List σ} {cs1 cs2 : List (Cand σ)} (h : List.Perm cs1 cs2) :
    List.Perm (winners seen cs1) (winners seen cs2) := by
  have : winners seen cs1 = cs1.filter (fun c => decide (IsWinner seen cs2 c)) := by
    unfold winners
    apply List.filter_congr
    intro c _
    simp only [IsWinner, h.mem_iff]
  rw [this]
  exact h.filter _

/-- **Statement 1.** The join does not depend on the order in which the candidates arrive:
two permutations of the candidates give the same states, in the same order, with the same
parents. -/
theorem nextLevel_perm {seen : List σ} {cs1 cs2 : List (Cand σ)} (h : List.Perm cs1 cs2)
    (hd : Distinct cs1) : nextLevel seen cs1 = nextLevel seen cs2 := by
  have hw : Distinct (winners seen cs1) := hd.sublist (winners_sublist _ _)
  have hp : List.Perm (sortCands (winners seen cs1)) (sortCands (winners seen cs2)) :=
    ((sortCands_perm _).trans (winners_perm h)).trans (sortCands_perm _).symm
  exact sorted_perm_unique hp (hw.perm (sortCands_perm _).symm) (pairwise_sortCands _)
    (pairwise_sortCands _)

/-! ### The candidates of a level -/

/-- The candidates of the successors `ss` of the parent at position `p`; `t` is the index of
the first of them. Rust: the transition loop of a worker that expands one parent and appends a
candidate per successor (`seen_candidates.rs`, `Buffers`; `Search::expand` in `worker_expand.rs`). -/
def transCands (p : Nat) : Nat → List σ → List (Cand σ)
  | _, [] => []
  | t, s :: ss => ⟨p, t, s⟩ :: transCands p (t + 1) ss

/-- The candidates of the parents `xs`, the first at position `p`, in the order of one thread. -/
def parentCands (succ : σ → List σ) : Nat → List σ → List (Cand σ)
  | _, [] => []
  | p, x :: xs => transCands p 0 (succ x) ++ parentCands succ (p + 1) xs

/-- All candidates of the level `lv`: the multiset that the workers produce between them, in
any partition of the parents and any interleaving. Only its order of arrival at the join
varies; the join sees it as a permutation of this list. -/
def levelCands (succ : σ → List σ) (lv : List σ) : List (Cand σ) := parentCands succ 0 lv

theorem transCands_mem {p : Nat} : ∀ {ss : List σ} {t : Nat} {c : Cand σ},
    c ∈ transCands p t ss → c.pos = p ∧ t ≤ c.t ∧ ss[c.t - t]? = some c.st
  | [], _, _, h => by cases h
  | s :: ss, t, c, h => by
    simp only [transCands, List.mem_cons] at h
    rcases h with h | h
    · subst h; simp
    · obtain ⟨h1, h2, h3⟩ := transCands_mem h
      refine ⟨h1, by omega, ?_⟩
      have : c.t - t = (c.t - (t + 1)) + 1 := by omega
      rw [this]; simpa using h3

theorem parentCands_mem (succ : σ → List σ) :
    ∀ {xs : List σ} {p : Nat} {c : Cand σ}, c ∈ parentCands succ p xs →
      p ≤ c.pos ∧ ∃ x, xs[c.pos - p]? = some x ∧ (succ x)[c.t]? = some c.st
  | [], _, _, h => by cases h
  | x :: xs, p, c, h => by
    simp only [parentCands, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, _, h3⟩ := transCands_mem h
      refine ⟨by omega, x, ?_, by simpa using h3⟩
      rw [h1]; simp
    · obtain ⟨h1, y, h2, h3⟩ := parentCands_mem succ h
      refine ⟨by omega, y, ?_, h3⟩
      have : c.pos - p = (c.pos - (p + 1)) + 1 := by omega
      rw [this]; simpa using h2

theorem transCands_sorted (p : Nat) : ∀ (ss : List σ) (t : Nat),
    (transCands p t ss).Pairwise candLt
  | [], _ => by simp [transCands]
  | s :: ss, t => by
    simp only [transCands, List.pairwise_cons]
    refine ⟨?_, transCands_sorted p ss (t + 1)⟩
    intro d hd
    obtain ⟨h1, h2, _⟩ := transCands_mem hd
    right; exact ⟨h1.symm, show t < d.t by omega⟩

theorem parentCands_sorted (succ : σ → List σ) : ∀ (xs : List σ) (p : Nat),
    (parentCands succ p xs).Pairwise candLt
  | [], _ => by simp [parentCands]
  | x :: xs, p => by
    simp only [parentCands, List.pairwise_append]
    refine ⟨transCands_sorted p _ 0, parentCands_sorted succ xs (p + 1), ?_⟩
    intro a ha b hb
    obtain ⟨h1, _, _⟩ := transCands_mem ha
    obtain ⟨h2, _⟩ := parentCands_mem succ hb
    left; omega

theorem levelCands_sorted (succ : σ → List σ) (lv : List σ) :
    (levelCands succ lv).Pairwise (fun a b => candLe a b = true) :=
  (parentCands_sorted succ lv 0).imp (by
    intro a b h
    simp only [candLe, keyLe, Cand.key, decide_eq_true_eq]
    unfold candLt at h; omega)

/-- The candidates of a level have distinct keys: a transition `(p, t)` is one candidate. -/
theorem levelCands_distinct (succ : σ → List σ) (lv : List σ) : Distinct (levelCands succ lv) := by
  unfold Distinct
  rw [List.Nodup, List.pairwise_map]
  exact (parentCands_sorted succ lv 0).imp (by
    intro a b h hk
    unfold candLt at h; simp only [Cand.key, Prod.mk.injEq] at hk; omega)

/-! ### The one-worker run -/

/-- Rust: the transition loop of a single worker over the successors of the parent at position
`p`; `seen` is the seen set and `out` the new states of the level, in the order stored. A
state is appended the first time it is seen. -/
def scanTrans (p : Nat) : Nat → List σ → List σ × List (Cand σ) → List σ × List (Cand σ)
  | _, [], acc => acc
  | t, s :: ss, (seen, out) =>
    if s ∈ seen then scanTrans p (t + 1) ss (seen, out)
    else scanTrans p (t + 1) ss (s :: seen, out ++ [⟨p, t, s⟩])

/-- The parent loop: parents in order of position. -/
def scanParents (succ : σ → List σ) :
    Nat → List σ → List σ × List (Cand σ) → List σ × List (Cand σ)
  | _, [], acc => acc
  | p, x :: xs, acc => scanParents succ (p + 1) xs (scanTrans p 0 (succ x) acc)

/-- **The one-worker level**: scan the parents of `lv` in order, their transitions in order,
and append a state the first time it is seen. Its result is the next level with parents. -/
def seqLevel (succ : σ → List σ) (seen lv : List σ) : List (Cand σ) :=
  (scanParents succ 0 lv (seen, [])).2

/-- The one-worker run over a list of candidates, in the order given: append a candidate's
state the first time it is seen. -/
def firstNew : List σ → List (Cand σ) → List (Cand σ)
  | _, [] => []
  | seen, c :: cs =>
    if c.st ∈ seen then firstNew seen cs else c :: firstNew (c.st :: seen) cs

/-- One step of the scan, on a candidate. -/
def visit (acc : List σ × List (Cand σ)) (c : Cand σ) : List σ × List (Cand σ) :=
  if c.st ∈ acc.1 then acc else (c.st :: acc.1, acc.2 ++ [c])

theorem scanTrans_eq (p : Nat) : ∀ (ss : List σ) (t : Nat) (acc : List σ × List (Cand σ)),
    scanTrans p t ss acc = List.foldl visit acc (transCands p t ss)
  | [], _, _ => by simp [scanTrans, transCands]
  | s :: ss, t, (seen, out) => by
    by_cases h : s ∈ seen
    · simp [scanTrans, transCands, visit, h, scanTrans_eq p ss]
    · simp [scanTrans, transCands, visit, h, scanTrans_eq p ss]

theorem scanParents_eq (succ : σ → List σ) :
    ∀ (xs : List σ) (p : Nat) (acc : List σ × List (Cand σ)),
      scanParents succ p xs acc = List.foldl visit acc (parentCands succ p xs)
  | [], _, _ => by simp [scanParents, parentCands]
  | x :: xs, p, acc => by
    simp [scanParents, parentCands, List.foldl_append, scanTrans_eq, scanParents_eq succ xs]

theorem foldl_visit_snd : ∀ (cs : List (Cand σ)) (seen : List σ) (out : List (Cand σ)),
    (List.foldl visit (seen, out) cs).2 = out ++ firstNew seen cs
  | [], _, _ => by simp [firstNew]
  | c :: cs, seen, out => by
    by_cases h : c.st ∈ seen
    · simp [firstNew, visit, h, foldl_visit_snd cs seen out]
    · simp [firstNew, visit, h, foldl_visit_snd cs (c.st :: seen) (out ++ [c])]

/-- The loops of the one-worker run are `firstNew` over the candidates in order. -/
theorem seqLevel_eq_firstNew (succ : σ → List σ) (seen lv : List σ) :
    seqLevel succ seen lv = firstNew seen (levelCands succ lv) := by
  unfold seqLevel levelCands
  rw [scanParents_eq, foldl_visit_snd]; simp

/-- In a list sorted by key with distinct keys, the first-seen rule keeps exactly the
candidates with the smallest key for a new state. -/
theorem firstNew_eq_winners : ∀ (cs : List (Cand σ)) (seen : List σ),
    cs.Pairwise (fun a b => candLe a b = true) → Distinct cs →
    firstNew seen cs = winners seen cs
  | [], seen, _, _ => by simp [firstNew, winners]
  | c :: cs, seen, hs, hd => by
    have hsc : ∀ d ∈ cs, keyLe c.key d.key = true := (List.pairwise_cons.mp hs).1
    have ih := fun s => firstNew_eq_winners cs s (List.pairwise_cons.mp hs).2 hd.tail
    have hn : c.key ∉ cs.map Cand.key := by
      unfold Distinct at hd
      simp only [List.map_cons, List.nodup_cons] at hd
      exact hd.1
    have hstrict : ∀ d ∈ cs, keyLe d.key c.key = true → False := by
      intro d hdm h
      have := keyLe_antisymm (hsc d hdm) h
      exact hn (by rw [this]; exact List.mem_map_of_mem hdm)
    by_cases hc : c.st ∈ seen
    · simp only [firstNew, if_pos hc]
      rw [ih seen]
      unfold winners
      rw [List.filter_cons]
      have h1 : decide (IsWinner seen (c :: cs) c) = false := by simp [IsWinner, hc]
      rw [h1]
      simp only [Bool.false_eq_true, if_false]
      apply List.filter_congr
      intro d hdm
      apply decide_eq_decide.mpr
      unfold IsWinner
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        intro e he hes
        rcases List.mem_cons.mp he with he1 | he1
        · rw [he1] at hes
          exact (h1 (by rw [← hes]; exact hc)).elim
        · exact h2 e he1 hes
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun e he hes => h2 e (List.mem_cons_of_mem _ he) hes⟩
    · simp only [firstNew, if_neg hc]
      rw [ih (c.st :: seen)]
      unfold winners
      rw [List.filter_cons]
      have h1 : decide (IsWinner seen (c :: cs) c) = true := by
        simp only [decide_eq_true_eq]
        refine ⟨hc, fun e he _ => ?_⟩
        rcases List.mem_cons.mp he with he1 | he1
        · rw [he1]; exact keyLe_refl _
        · exact hsc e he1
      rw [if_pos h1]
      congr 1
      apply List.filter_congr
      intro d hdm
      apply decide_eq_decide.mpr
      unfold IsWinner
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun hm => h1 (List.mem_cons_of_mem _ hm), ?_⟩
        intro e he hes
        rcases List.mem_cons.mp he with he1 | he1
        · rw [he1] at hes
          exact (h1 (by rw [← hes]; exact List.mem_cons_self)).elim
        · exact h2 e he1 hes
      · rintro ⟨h1, h2⟩
        have hne : d.st ≠ c.st := fun heq => hstrict d hdm (h2 c List.mem_cons_self heq.symm)
        refine ⟨?_, fun e he hes => h2 e (List.mem_cons_of_mem _ he) hes⟩
        intro hm
        rcases List.mem_cons.mp hm with h | h
        · exact hne h
        · exact h1 h

/-- **Statement 2.** The join, on the candidates in any arrival order, equals the level
produced by the one-worker run. -/
theorem nextLevel_eq_seqLevel {succ : σ → List σ} {seen lv : List σ} {cs : List (Cand σ)}
    (h : List.Perm (levelCands succ lv) cs) : nextLevel seen cs = seqLevel succ seen lv := by
  rw [← nextLevel_perm h (levelCands_distinct succ lv), seqLevel_eq_firstNew,
    firstNew_eq_winners _ _ (levelCands_sorted succ lv) (levelCands_distinct succ lv)]
  unfold nextLevel
  exact sortCands_of_sorted ((levelCands_sorted succ lv).sublist (winners_sublist _ _))

/-! ### Statement 3: the whole search -/

/-- The parallel search, level by level. `arr n cs` is the order in which the candidates `cs`
of level `n` arrive at the join: any function that returns a permutation (`harr` in the
theorems). `seen` holds every state numbered so far, `lv` the states of the last level, `n` its
index. The search stops at an empty level, or after `fuel` levels (a bound for the proof; a
finite graph ends first). Rust: the level loop of the worker search with the confirm pass at
each level end (`worker_discovery.rs`, `seen_confirm.rs`). -/
def parLevels (succ : σ → List σ) (arr : Nat → List (Cand σ) → List (Cand σ)) :
    Nat → Nat → List σ → List σ → List (List (Cand σ))
  | 0, _, _, _ => []
  | fuel + 1, n, seen, lv =>
    let nxt := nextLevel seen (arr n (levelCands succ lv))
    if nxt.isEmpty then []
    else nxt :: parLevels succ arr fuel (n + 1) (nxt.map Cand.st ++ seen) (nxt.map Cand.st)

/-- The one-worker search, level by level. -/
def seqLevels (succ : σ → List σ) : Nat → List σ → List σ → List (List (Cand σ))
  | 0, _, _ => []
  | fuel + 1, seen, lv =>
    let nxt := seqLevel succ seen lv
    if nxt.isEmpty then []
    else nxt :: seqLevels succ fuel (nxt.map Cand.st ++ seen) (nxt.map Cand.st)

/-- **Statement 3.** For any arrival order at each level, the levels of the parallel search
(states, order, parents) are those of the one-worker search. -/
theorem parLevels_eq_seqLevels (succ : σ → List σ)
    (arr : Nat → List (Cand σ) → List (Cand σ))
    (harr : ∀ n cs, List.Perm cs (arr n cs)) :
    ∀ (fuel n : Nat) (seen lv : List σ),
      parLevels succ arr fuel n seen lv = seqLevels succ fuel seen lv
  | 0, _, _, _ => by simp [parLevels, seqLevels]
  | fuel + 1, n, seen, lv => by
    have h := nextLevel_eq_seqLevel (seen := seen) (succ := succ) (lv := lv)
      (harr n (levelCands succ lv))
    simp only [parLevels, seqLevels, h]
    split
    · rfl
    · rw [parLevels_eq_seqLevels succ arr harr fuel (n + 1)]

/-- The numbering: the initial states first, then the states of each level in order. A state's
number is its index in this list. -/
def numbering (init : List σ) (levels : List (List (Cand σ))) : List σ :=
  init ++ levels.flatMap (fun lv => lv.map Cand.st)

/-- The parent numbers, in the order of `numbering` after the initial states. `start` is the
number of the first state of the previous level, `len` its length: the parent of a candidate
`(pos, t, st)` is the state number `start + pos`. -/
def parentIds : Nat → Nat → List (List (Cand σ)) → List Nat
  | _, _, [] => []
  | start, len, lv :: rest =>
    lv.map (fun c => start + c.pos) ++ parentIds (start + len) lv.length rest

/-- The parallel search from the initial states `init`. -/
def search (succ : σ → List σ) (arr : Nat → List (Cand σ) → List (Cand σ)) (fuel : Nat)
    (init : List σ) : List (List (Cand σ)) :=
  parLevels succ arr fuel 0 init init

/-- The one-worker search from the initial states `init`. -/
def seqSearch (succ : σ → List σ) (fuel : Nat) (init : List σ) : List (List (Cand σ)) :=
  seqLevels succ fuel init init

/-- The levels of any parallel run are those of the one-worker run. -/
theorem search_eq_seqSearch (succ : σ → List σ) (arr : Nat → List (Cand σ) → List (Cand σ))
    (harr : ∀ n cs, List.Perm cs (arr n cs)) (fuel : Nat) (init : List σ) :
    search succ arr fuel init = seqSearch succ fuel init :=
  parLevels_eq_seqLevels succ arr harr fuel 0 init init

/-- Every state number and every parent number of a parallel run is that of the one-worker run,
for any arrival order of the candidates at each level. -/
theorem numbering_eq (succ : σ → List σ) (arr1 arr2 : Nat → List (Cand σ) → List (Cand σ))
    (h1 : ∀ n cs, List.Perm cs (arr1 n cs)) (h2 : ∀ n cs, List.Perm cs (arr2 n cs))
    (fuel : Nat) (init : List σ) :
    numbering init (search succ arr1 fuel init) = numbering init (search succ arr2 fuel init) ∧
    parentIds 0 init.length (search succ arr1 fuel init) =
      parentIds 0 init.length (search succ arr2 fuel init) := by
  rw [search_eq_seqSearch succ arr1 h1, search_eq_seqSearch succ arr2 h2]
  exact ⟨rfl, rfl⟩

/-! ### Statement 4: the parent is in the previous level; depth is the BFS depth -/

theorem transCands_states (p : Nat) : ∀ (ss : List σ) (t : Nat),
    (transCands p t ss).map Cand.st = ss
  | [], _ => rfl
  | s :: ss, t => by simp [transCands, transCands_states p ss]

theorem mem_parentCands_states (succ : σ → List σ) :
    ∀ (xs : List σ) (p : Nat) (s : σ),
      s ∈ (parentCands succ p xs).map Cand.st ↔ ∃ x ∈ xs, s ∈ succ x
  | [], _, _ => by simp [parentCands]
  | x :: xs, p, s => by
    simp only [parentCands, List.map_append, List.mem_append, transCands_states,
      mem_parentCands_states succ xs (p + 1), List.mem_cons]
    constructor
    · rintro (h | ⟨y, hy, h⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨y, Or.inr hy, h⟩
    · rintro ⟨y, hy | hy, h⟩
      · subst hy; exact Or.inl h
      · exact Or.inr ⟨y, hy, h⟩

theorem mem_firstNew_states : ∀ (cs : List (Cand σ)) (seen : List σ) (s : σ),
    s ∈ (firstNew seen cs).map Cand.st ↔ s ∈ cs.map Cand.st ∧ s ∉ seen
  | [], _, _ => by simp [firstNew]
  | c :: cs, seen, s => by
    by_cases hc : c.st ∈ seen
    · simp only [firstNew, if_pos hc, mem_firstNew_states cs seen s, List.map_cons, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · subst h1; exact absurd hc h2
        · exact ⟨h1, h2⟩
    · simp only [firstNew, if_neg hc, mem_firstNew_states cs (c.st :: seen) s, List.map_cons,
        List.mem_cons]
      by_cases hs : s = c.st
      · subst hs; simp [hc]
      · simp [hs]

/-- The states of the next level: the successors of the level that are not in `seen`. -/
theorem seqLevel_states (succ : σ → List σ) (seen lv : List σ) (s : σ) :
    s ∈ (seqLevel succ seen lv).map Cand.st ↔ (∃ x ∈ lv, s ∈ succ x) ∧ s ∉ seen := by
  rw [seqLevel_eq_firstNew, mem_firstNew_states]
  unfold levelCands
  rw [mem_parentCands_states]

/-- **Statement 4a.** The recorded parent of a state of the next level, in any arrival order, is
a real parent in the previous level: `lv[pos]` exists, `t` indexes a successor of it that is the
state, the state is new, and no candidate for the state has a smaller `(pos, t)`. -/
theorem nextLevel_parent {succ : σ → List σ} {seen lv : List σ} {cs : List (Cand σ)}
    (h : List.Perm (levelCands succ lv) cs) {c : Cand σ} (hc : c ∈ nextLevel seen cs) :
    (∃ x, lv[c.pos]? = some x ∧ x ∈ lv ∧ (succ x)[c.t]? = some c.st) ∧ c.st ∉ seen ∧
      ∀ d ∈ levelCands succ lv, d.st = c.st → keyLe c.key d.key = true := by
  have hc' : c ∈ winners seen cs := (sortCands_perm _).mem_iff.mp hc
  obtain ⟨hmem, hnew, hmin⟩ := mem_winners.mp hc'
  have hmem' : c ∈ levelCands succ lv := h.symm.mem_iff.mp hmem
  obtain ⟨_, x, hx, hs⟩ := parentCands_mem succ hmem'
  refine ⟨⟨x, by simpa using hx, ?_, hs⟩, hnew, fun d hd hds => hmin d (h.mem_iff.mp hd) hds⟩
  have : lv[c.pos - 0]? = some x := hx
  simp only [Nat.sub_zero] at this
  exact List.mem_of_getElem? this

/-- Reachability in exactly `k` steps from the initial states. -/
def Reach (succ : σ → List σ) (init : List σ) : Nat → σ → Prop :=
  Talia.Sys.ReachAt (α := σ) ⟨(· ∈ init), fun x s => s ∈ succ x⟩

/-- The invariant of a level: `lv` holds the states at distance exactly `n`, `seen` the states
at distance at most `n`. -/
def Inv (succ : σ → List σ) (init : List σ) (n : Nat) (seen lv : List σ) : Prop :=
  (∀ s, s ∈ lv ↔ Reach succ init n s ∧ ∀ j, j < n → ¬ Reach succ init j s) ∧
  (∀ s, s ∈ seen ↔ ∃ j, j ≤ n ∧ Reach succ init j s)

theorem Inv.step {succ : σ → List σ} {init : List σ} {n : Nat} {seen lv : List σ}
    (hi : Inv succ init n seen lv) :
    Inv succ init (n + 1) ((seqLevel succ seen lv).map Cand.st ++ seen)
      ((seqLevel succ seen lv).map Cand.st) := by
  obtain ⟨hlv, hseen⟩ := hi
  have A : ∀ s, s ∈ (seqLevel succ seen lv).map Cand.st ↔
      Reach succ init (n + 1) s ∧ ∀ j, j < n + 1 → ¬ Reach succ init j s := by
    intro s
    rw [seqLevel_states]
    constructor
    · rintro ⟨⟨x, hx, hs⟩, hns⟩
      refine ⟨⟨x, ((hlv x).mp hx).1, hs⟩, fun j hj hr => hns ((hseen s).mpr ⟨j, by omega, hr⟩)⟩
    · rintro ⟨⟨x, hxr, hs⟩, hn⟩
      refine ⟨⟨x, (hlv x).mpr ⟨hxr, fun j hj hr => hn (j + 1) (by omega) ⟨x, hr, hs⟩⟩, hs⟩, ?_⟩
      intro hm
      obtain ⟨j, hj, hr⟩ := (hseen s).mp hm
      exact hn j (by omega) hr
  refine ⟨A, ?_⟩
  intro s
  rw [List.mem_append, A, hseen]
  constructor
  · rintro (⟨h, _⟩ | ⟨j, hj, hr⟩)
    · exact ⟨n + 1, Nat.le_refl _, h⟩
    · exact ⟨j, by omega, hr⟩
  · rintro ⟨j, hj, hr⟩
    by_cases hn : ∃ j, j ≤ n ∧ Reach succ init j s
    · exact Or.inr hn
    · left
      have hj' : j = n + 1 := by
        by_cases hne : j = n + 1
        · exact hne
        · exact (hn ⟨j, by omega, hr⟩).elim
      subst hj'
      exact ⟨hr, fun j' hj' hr' => hn ⟨j', by omega, hr'⟩⟩

/-- **Statement 4b.** In the one-worker run (hence, by statement 3, in every parallel run), the
state at index `i` of the levels has depth `n + 1 + i`: it is reachable in that many steps and
in no fewer. With statement 4a, the parent is one level up, so a trace by parents has as many
steps as the BFS depth. -/
theorem seqLevels_depth (succ : σ → List σ) (init : List σ) :
    ∀ (fuel n : Nat) (seen lv : List σ), Inv succ init n seen lv →
      ∀ (i : Nat) (L : List (Cand σ)), (seqLevels succ fuel seen lv)[i]? = some L →
        ∀ c ∈ L, Reach succ init (n + 1 + i) c.st ∧ ∀ j, j < n + 1 + i → ¬ Reach succ init j c.st
  | 0, _, _, _, _, i, L, h, _, _ => by simp [seqLevels] at h
  | fuel + 1, n, seen, lv, hi, i, L, h, c, hc => by
    have hs := hi.step
    simp only [seqLevels] at h
    split at h
    · simp at h
    · cases i with
      | zero =>
        simp at h
        subst h
        have := ((hs.1 c.st).mp (List.mem_map_of_mem hc))
        simpa using this
      | succ i =>
        simp only [List.getElem?_cons_succ] at h
        have := seqLevels_depth succ init fuel (n + 1) _ _ hs i L h c hc
        have e : n + 1 + 1 + i = n + 1 + (i + 1) := by omega
        rw [e] at this
        exact this

/-- Statement 4b for a parallel run: the same, for any arrival order. -/
theorem search_depth (succ : σ → List σ) (arr : Nat → List (Cand σ) → List (Cand σ))
    (harr : ∀ n cs, List.Perm cs (arr n cs)) (fuel : Nat) (init : List σ)
    (i : Nat) (L : List (Cand σ)) (hL : (search succ arr fuel init)[i]? = some L) :
    ∀ c ∈ L, Reach succ init (i + 1) c.st ∧ ∀ j, j < i + 1 → ¬ Reach succ init j c.st := by
  rw [search_eq_seqSearch succ arr harr] at hL
  have hi : Inv succ init 0 init init := by
    constructor
    · intro s; simp [Reach, Talia.Sys.ReachAt]
    · intro s; constructor
      · intro h; exact ⟨0, Nat.le_refl _, h⟩
      · rintro ⟨j, hj, hr⟩
        have : j = 0 := by omega
        subst this; exact hr
  intro c hc
  have := seqLevels_depth succ init fuel 0 init init hi i L hL c hc
  have e : 0 + 1 + i = i + 1 := by omega
  rw [e] at this
  exact this

/-! ### Statement 5: chunks of positions joined one after another -/

theorem firstNew_congr_seen : ∀ (cs : List (Cand σ)) {s1 s2 : List σ},
    (∀ x, x ∈ s1 ↔ x ∈ s2) → firstNew s1 cs = firstNew s2 cs
  | [], _, _, _ => rfl
  | c :: cs, s1, s2, h => by
    simp only [firstNew]
    by_cases hc : c.st ∈ s1
    · have hc2 : c.st ∈ s2 := (h _).mp hc
      rw [if_pos hc, if_pos hc2]
      exact firstNew_congr_seen cs h
    · have hc2 : c.st ∉ s2 := fun x => hc ((h _).mpr x)
      rw [if_neg hc, if_neg hc2]
      congr 1
      exact firstNew_congr_seen cs (by intro x; simp only [List.mem_cons, h x])

/-- The one-worker run over `A ++ B` is the run over `A`, then the run over `B` with the states
of `A` added. -/
theorem firstNew_append : ∀ (A B : List (Cand σ)) (seen : List σ),
    firstNew seen (A ++ B) =
      firstNew seen A ++ firstNew ((firstNew seen A).map Cand.st ++ seen) B
  | [], B, seen => by simp [firstNew]
  | c :: A, B, seen => by
    by_cases hc : c.st ∈ seen
    · simp [firstNew, hc, firstNew_append A B seen]
    · have e1 : firstNew seen (c :: A ++ B) = c :: firstNew (c.st :: seen) (A ++ B) := by
        simp [firstNew, hc]
      have e2 : firstNew seen (c :: A) = c :: firstNew (c.st :: seen) A := by
        simp [firstNew, hc]
      rw [e1, e2, firstNew_append A B (c.st :: seen)]
      simp only [List.cons_append]
      congr 2
      apply firstNew_congr_seen
      intro x
      simp only [List.mem_append, List.mem_cons, List.map_cons]
      grind

/-- The join is "sort by key, then keep the first of each new state". -/
theorem nextLevel_eq_firstNew_sort {seen : List σ} {cs : List (Cand σ)} (hd : Distinct cs) :
    nextLevel seen cs = firstNew seen (sortCands cs) := by
  have hds : Distinct (sortCands cs) := hd.perm (sortCands_perm cs).symm
  rw [firstNew_eq_winners _ _ (pairwise_sortCands cs) hds]
  unfold nextLevel
  apply sorted_perm_unique
  · exact (sortCands_perm _).trans (winners_perm (seen := seen) (sortCands_perm cs).symm)
  · exact (hd.sublist (winners_sublist _ _)).perm (sortCands_perm _).symm
  · exact pairwise_sortCands _
  · exact (pairwise_sortCands cs).sublist (winners_sublist _ _)

/-- The chunks: lists of candidates, joined one after another. The parents of an earlier chunk
have smaller positions than those of a later one. -/
def ChunksOrdered (chs : List (List (Cand σ))) : Prop :=
  chs.Pairwise (fun a b => ∀ c ∈ a, ∀ d ∈ b, c.pos < d.pos)

/-- The join of chunks one after another: each chunk is joined with the states of the earlier
chunks in `seen`. Rust: the chunk joins of a level, in position order
(`seen_pending_publish.rs`, `extract_prefix` with a safe cutoff). -/
def joinChunks : List σ → List (List (Cand σ)) → List (Cand σ)
  | _, [] => []
  | seen, ch :: chs =>
    nextLevel seen ch ++ joinChunks ((nextLevel seen ch).map Cand.st ++ seen) chs

/-- Each chunk sorted, then the chunks in order. -/
def sortChunks (chs : List (List (Cand σ))) : List (Cand σ) := (chs.map sortCands).flatten

theorem sortChunks_perm : ∀ chs : List (List (Cand σ)), List.Perm (sortChunks chs) chs.flatten
  | [] => by simp [sortChunks]
  | ch :: chs => by
    simp only [sortChunks, List.map_cons, List.flatten_cons]
    exact (sortCands_perm ch).append (sortChunks_perm chs)

theorem sortChunks_sorted : ∀ chs : List (List (Cand σ)), ChunksOrdered chs →
    (sortChunks chs).Pairwise (fun a b => candLe a b = true)
  | [], _ => by simp [sortChunks]
  | ch :: chs, h => by
    have h' := List.pairwise_cons.mp h
    simp only [sortChunks, List.map_cons, List.flatten_cons, List.pairwise_append]
    refine ⟨pairwise_sortCands ch, sortChunks_sorted chs h'.2, ?_⟩
    intro a ha b hb
    have ha' : a ∈ ch := (sortCands_perm ch).mem_iff.mp ha
    have hb' : b ∈ chs.flatten := (sortChunks_perm chs).mem_iff.mp hb
    obtain ⟨ch2, hch2, hbm⟩ := List.mem_flatten.mp hb'
    have := h'.1 ch2 hch2 a ha' b hbm
    simp only [candLe, keyLe, Cand.key, decide_eq_true_eq]
    omega

theorem sortChunks_eq {chs : List (List (Cand σ))} (ho : ChunksOrdered chs)
    (hd : Distinct chs.flatten) : sortChunks chs = sortCands chs.flatten := by
  symm
  exact sorted_perm_unique ((sortCands_perm _).trans (sortChunks_perm chs).symm)
    (hd.perm (sortCands_perm _).symm) (pairwise_sortCands _) (sortChunks_sorted chs ho)

theorem joinChunks_eq_firstNew : ∀ (chs : List (List (Cand σ))) (seen : List σ),
    Distinct chs.flatten → joinChunks seen chs = firstNew seen (sortChunks chs)
  | [], seen, _ => by simp [joinChunks, sortChunks, firstNew]
  | ch :: chs, seen, hd => by
    simp only [List.flatten_cons] at hd
    have hch : Distinct ch := hd.sublist (List.sublist_append_left _ _)
    have hrest : Distinct chs.flatten := hd.sublist (List.sublist_append_right _ _)
    have e : sortChunks (ch :: chs) = sortCands ch ++ sortChunks chs := by
      simp [sortChunks]
    rw [e, firstNew_append, joinChunks, joinChunks_eq_firstNew chs _ hrest,
      nextLevel_eq_firstNew_sort hch]

/-- **Statement 5.** Joining the chunks of positions one after another, each chunk in any
arrival order, gives the join of all candidates together. -/
theorem joinChunks_eq_nextLevel {chs : List (List (Cand σ))} (ho : ChunksOrdered chs)
    (hd : Distinct chs.flatten) (seen : List σ) :
    joinChunks seen chs = nextLevel seen chs.flatten := by
  rw [joinChunks_eq_firstNew chs seen hd, sortChunks_eq ho hd, nextLevel_eq_firstNew_sort hd]

/-- Chunking does not change the level: if the chunks partition the candidates of the level
(`chs.flatten` is a permutation of them) and the chunks are in position order, the chunked join
is the one-worker level. -/
theorem joinChunks_eq_seqLevel {succ : σ → List σ} {lv : List σ} {chs : List (List (Cand σ))}
    (hp : List.Perm (levelCands succ lv) chs.flatten) (ho : ChunksOrdered chs) (seen : List σ) :
    joinChunks seen chs = seqLevel succ seen lv := by
  have hd : Distinct chs.flatten := (levelCands_distinct succ lv).perm hp
  rw [joinChunks_eq_nextLevel ho hd, nextLevel_eq_seqLevel hp]

/-! ### Item A: early drop of candidates before the join -/

/-- Two sorted lists with distinct keys and the same members are equal. -/
theorem sorted_mem_unique : ∀ {l1 l2 : List (Cand σ)}, Distinct l1 → Distinct l2 →
    l1.Pairwise (fun a b => candLe a b = true) → l2.Pairwise (fun a b => candLe a b = true) →
    (∀ a, a ∈ l1 ↔ a ∈ l2) → l1 = l2
  | [], l2, _, _, _, _, hm => by
    cases l2 with
    | nil => rfl
    | cons b t2 => exact absurd ((hm b).mpr List.mem_cons_self) (by simp)
  | a :: t1, l2, hd1, hd2, h1, h2, hm => by
    cases l2 with
    | nil => exact absurd ((hm a).mp List.mem_cons_self) (by simp)
    | cons b t2 =>
      have ha : a ∈ b :: t2 := (hm a).mp List.mem_cons_self
      have hb : b ∈ a :: t1 := (hm b).mpr List.mem_cons_self
      have hab : a = b := by
        rcases List.mem_cons.mp hb with hb' | hb'
        · exact hb'.symm
        · rcases List.mem_cons.mp ha with ha' | ha'
          · exact ha'
          · have l1 : candLe a b = true := (List.pairwise_cons.mp h1).1 b hb'
            have l2 : candLe b a = true := (List.pairwise_cons.mp h2).1 a ha'
            exact hd1.key_inj (List.mem_cons_self) (List.mem_cons_of_mem _ hb')
              (keyLe_antisymm l1 l2)
      subst hab
      have na1 : a ∉ t1 := by
        intro hm1
        unfold Distinct at hd1
        simp only [List.map_cons, List.nodup_cons] at hd1
        exact hd1.1 (List.mem_map_of_mem hm1)
      have na2 : a ∉ t2 := by
        intro hm1
        unfold Distinct at hd2
        simp only [List.map_cons, List.nodup_cons] at hd2
        exact hd2.1 (List.mem_map_of_mem hm1)
      have := sorted_mem_unique hd1.tail hd2.tail (List.pairwise_cons.mp h1).2
        (List.pairwise_cons.mp h2).2 (by
          intro x
          constructor
          · intro hx
            rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem _ hx)) with e | e
            · subst e; exact absurd hx na1
            · exact e
          · intro hx
            rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem _ hx)) with e | e
            · subst e; exact absurd hx na2
            · exact e)
      rw [this]

/-- The candidate `c` is not needed in `ds`: its state is already seen, or `ds` holds a
candidate for the same state with a key at most `c`'s. -/
def Dominated (seen : List σ) (ds : List (Cand σ)) (c : Cand σ) : Prop :=
  c.st ∈ seen ∨ ∃ d ∈ ds, d.st = c.st ∧ keyLe d.key c.key = true

/-- **Item A (the safe drop rule).** Take a sublist `ds` of the arrived candidates `cs` such
that each dropped candidate is dominated in `ds`. The join of `ds` is the join of `cs`.
Both rules of the code are instances: a candidate whose state is seen is dropped
(`worker_expand.rs:81-82`, `RecentKind::Pinned | Cached => Seen` at `visited/flat.rs:336`,
`exists => Seen` at `:347`), and a candidate is dropped when a wait with a key at most its own is
in R (`visited/flat.rs:350`: `(p, old_t) <= (position, t) => Duplicate`; the same in
`visited/recent.rs` for the exact map). -/
theorem nextLevel_drop {seen : List σ} {cs ds : List (Cand σ)} (hd : Distinct cs)
    (hsub : List.Sublist ds cs)
    (hdom : ∀ c ∈ cs, c ∉ ds → Dominated seen ds c) :
    nextLevel seen ds = nextLevel seen cs := by
  have hdd : Distinct ds := hd.sublist hsub
  have hsub' : ∀ d ∈ ds, d ∈ cs := fun d h => hsub.subset h
  have hmem : ∀ c, c ∈ winners seen ds ↔ c ∈ winners seen cs := by
    intro c
    rw [mem_winners, mem_winners]
    constructor
    · rintro ⟨hc, hn, hmin⟩
      refine ⟨hsub' c hc, hn, ?_⟩
      intro e he hes
      by_cases hed : e ∈ ds
      · exact hmin e hed hes
      · rcases hdom e he hed with h | ⟨d, hdm, hds, hdk⟩
        · exact absurd (hes ▸ h) hn
        · exact keyLe_trans (hmin d hdm (hds.trans hes)) hdk
    · rintro ⟨hc, hn, hmin⟩
      have hcd : c ∈ ds := by
        by_cases hcd : c ∈ ds
        · exact hcd
        · rcases hdom c hc hcd with h | ⟨d, hdm, hds, hdk⟩
          · exact absurd h hn
          · have := hmin d (hsub' d hdm) hds
            have e : c.key = d.key := keyLe_antisymm this hdk
            have := hd.key_inj hc (hsub' d hdm) e
            exact this ▸ hdm
      exact ⟨hcd, hn, fun e he hes => hmin e (hsub' e he) hes⟩
  unfold nextLevel
  apply sorted_mem_unique
  · exact (hdd.sublist (winners_sublist _ _)).perm (sortCands_perm _).symm
  · exact (hd.sublist (winners_sublist _ _)).perm (sortCands_perm _).symm
  · exact pairwise_sortCands _
  · exact pairwise_sortCands _
  · intro a
    rw [(sortCands_perm _).mem_iff, (sortCands_perm _).mem_iff]
    exact hmem a

/-- The drop rules of the worker, run on the candidates in their arrival order: a candidate
is kept unless its state is seen, or a kept candidate for the same state has a key at
most its own. Rust: the functions that answer Seen, Duplicate or Candidate for a new candidate
(`visited/recent.rs:166-195`, `visited/flat.rs:324-395`), called from `worker_expand.rs:104-136`.
R is one table shared by the workers, under a shard lock; the model has one list `acc` of
kept candidates in the order in which they were let through. -/
def keepStep (seen : List σ) (acc : List (Cand σ)) (c : Cand σ) : List (Cand σ) :=
  if c.st ∈ seen ∨ ∃ d ∈ acc, d.st = c.st ∧ keyLe d.key c.key = true then acc else acc ++ [c]

def keepRun (seen : List σ) : List (Cand σ) → List (Cand σ) → List (Cand σ)
  | acc, [] => acc
  | acc, c :: cs => keepRun seen (keepStep seen acc c) cs

theorem keepRun_sublist (seen : List σ) : ∀ (cs acc : List (Cand σ)),
    List.Sublist (keepRun seen acc cs) (acc ++ cs)
  | [], acc => by simp [keepRun]
  | c :: cs, acc => by
    unfold keepRun keepStep
    split
    · exact (keepRun_sublist seen cs acc).trans (List.Sublist.append_left (List.sublist_cons_self _ _) _)
    · have := keepRun_sublist seen cs (acc ++ [c])
      simpa using this

theorem keepRun_super (seen : List σ) : ∀ (cs acc : List (Cand σ)),
    List.Sublist acc (keepRun seen acc cs)
  | [], acc => by simp [keepRun]
  | c :: cs, acc => by
    unfold keepRun keepStep
    split
    · exact keepRun_super seen cs acc
    · exact (List.sublist_append_left acc [c]).trans (keepRun_super seen cs (acc ++ [c]))

theorem keepRun_dominated (seen : List σ) : ∀ (cs acc : List (Cand σ)),
    ∀ c ∈ cs, c ∉ keepRun seen acc cs → Dominated seen (keepRun seen acc cs) c
  | [], acc, c, hc, _ => by cases hc
  | c0 :: cs, acc, c, hc, hn => by
    unfold keepRun at hn ⊢
    by_cases hdrop : c0.st ∈ seen ∨ ∃ d ∈ acc, d.st = c0.st ∧ keyLe d.key c0.key = true
    · have e : keepStep seen acc c0 = acc := by simp [keepStep, hdrop]
      rw [e] at hn ⊢
      rcases List.mem_cons.mp hc with rfl | hc'
      · rcases hdrop with h | ⟨d, hdm, hds, hdk⟩
        · exact Or.inl h
        · exact Or.inr ⟨d, (keepRun_super seen cs acc).subset hdm, hds, hdk⟩
      · exact keepRun_dominated seen cs acc c hc' hn
    · have e : keepStep seen acc c0 = acc ++ [c0] := by simp [keepStep, hdrop]
      rw [e] at hn ⊢
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd ((keepRun_super seen cs (acc ++ [c])).subset (by simp)) hn
      · exact keepRun_dominated seen cs (acc ++ [c0]) c hc' hn

/-- **Item A.** The worker's drop rule (R and the seen lookups) does not change the join, for
any arrival order of the candidates. -/
theorem nextLevel_keepRun {seen : List σ} {cs : List (Cand σ)} (hd : Distinct cs) :
    nextLevel seen (keepRun seen [] cs) = nextLevel seen cs :=
  nextLevel_drop hd (by simpa using keepRun_sublist seen cs [])
    (fun c hc hn => keepRun_dominated seen cs [] c hc hn)

/-- The unsafe rule "keep the first candidate the worker produced for a state, whatever its
key" is NOT safe: the first one need not have the smallest key. Here the candidate for state
`5` from parent position 1 arrives before the one from parent position 0; dropping the second
gives the wrong parent. The code does not do this: its R keeps the wait with the smaller key
(`visited/flat.rs:350-354`, the old wait is replaced and both candidates are sent). -/
example :
    (winners ([] : List Nat) [(⟨1, 0, 5⟩ : Cand Nat)]).map Cand.key ≠
      (winners ([] : List Nat) [(⟨1, 0, 5⟩ : Cand Nat), ⟨0, 0, 5⟩]).map Cand.key := by
  decide

/-! ### Item B: arrival-order numbering depends on the interleaving -/

/-- The RAM numbering before the worker loop in discovery order: a state takes the next number when a worker
claims it, and the claim winner is the first candidate in time. `events` is the list of
candidates in the order of the claims in time. Rust: `worker_store.rs:25-39`
(`next_id.fetch_add(1)` at the claim) and `next_level` at `:341`. -/
def arrivalLevel (seen : List σ) (events : List (Cand σ)) : List (Cand σ) :=
  firstNew seen events

/-- `s` is an interleaving in time of the event lists `l` and `r` of two workers: each worker's
own order is kept, nothing else is fixed. -/
inductive Shuffle {α : Type u} : List α → List α → List α → Prop
  | nil : Shuffle [] [] []
  | left {a : α} {l r s : List α} : Shuffle l r s → Shuffle (a :: l) r (a :: s)
  | right {a : α} {l r s : List α} : Shuffle l r s → Shuffle l (a :: r) (a :: s)

theorem Shuffle.rest_left {α : Type u} : ∀ (l : List α), Shuffle l [] l
  | [] => Shuffle.nil
  | _ :: l => Shuffle.left (Shuffle.rest_left l)

theorem Shuffle.rest_right {α : Type u} : ∀ (r : List α), Shuffle [] r r
  | [] => Shuffle.nil
  | _ :: r => Shuffle.right (Shuffle.rest_right r)

/-- Worker `l` runs completely, then worker `r`. -/
theorem Shuffle.append_lr {α : Type u} : ∀ (l r : List α), Shuffle l r (l ++ r)
  | [], r => Shuffle.rest_right r
  | _ :: l, r => Shuffle.left (Shuffle.append_lr l r)

/-- Worker `r` runs completely, then worker `l`. -/
theorem Shuffle.append_rl {α : Type u} : ∀ (l r : List α), Shuffle l r (r ++ l)
  | l, [] => by simpa using Shuffle.rest_left l
  | l, _ :: r => Shuffle.right (Shuffle.append_rl l r)

/-- With the events in key order (one worker, or good luck in time), arrival numbering is the
discovery numbering. -/
theorem arrivalLevel_eq_nextLevel_of_sorted {seen : List σ} {cs : List (Cand σ)}
    (hs : cs.Pairwise (fun a b => candLe a b = true)) (hd : Distinct cs) :
    arrivalLevel seen cs = nextLevel seen cs := by
  unfold arrivalLevel
  rw [firstNew_eq_winners _ _ hs hd]
  unfold nextLevel
  exact (sortCands_of_sorted (hs.sublist (winners_sublist _ _))).symm

/-- The graph of the counterexample: level `[0, 1]`; `0 → 5, 6`; `1 → 6, 7`. -/
def cexSucc : Nat → List Nat
  | 0 => [5, 6]
  | 1 => [6, 7]
  | _ => []

/-- Worker 1 expands parent 0, worker 2 expands parent 1. Both run orders are interleavings of
the two workers (`Shuffle`). The candidates are the same multiset; the arrival numbering gives
different states in different orders, and for state `6` a different parent. -/
example : Shuffle (transCands 0 0 (cexSucc 0)) (transCands 1 0 (cexSucc 1))
    (transCands 0 0 (cexSucc 0) ++ transCands 1 0 (cexSucc 1)) := Shuffle.append_lr _ _

example : Shuffle (transCands 0 0 (cexSucc 0)) (transCands 1 0 (cexSucc 1))
    (transCands 1 0 (cexSucc 1) ++ transCands 0 0 (cexSucc 0)) := Shuffle.append_rl _ _

/-- Worker 1 first: numbers 5, 6, 7 with parents (0,0), (0,1), (1,1). -/
example :
    (arrivalLevel ([] : List Nat)
      (transCands 0 0 (cexSucc 0) ++ transCands 1 0 (cexSucc 1))).map
        (fun c => (c.pos, c.t, c.st)) = [(0, 0, 5), (0, 1, 6), (1, 1, 7)] := by
  decide

/-- Worker 2 first: numbers 6, 7, 5; state 6 has parent (1, 0), not (0, 1). -/
example :
    (arrivalLevel ([] : List Nat)
      (transCands 1 0 (cexSucc 1) ++ transCands 0 0 (cexSucc 0))).map
        (fun c => (c.pos, c.t, c.st)) = [(1, 0, 6), (1, 1, 7), (0, 0, 5)] := by
  decide

/-- The two numberings differ. -/
example :
    (arrivalLevel ([] : List Nat)
      (transCands 0 0 (cexSucc 0) ++ transCands 1 0 (cexSucc 1))).map Cand.st ≠
    (arrivalLevel ([] : List Nat)
      (transCands 1 0 (cexSucc 1) ++ transCands 0 0 (cexSucc 0))).map Cand.st := by
  decide

/-! ### Item C: level 0 -/

/-- Drop the states already in `seen` and the later copies of a state: keep the first of each.
Rust: the loop over the initial states with `if !seen.insert_flat(&key).1 { continue; }`
(`search_setup.rs:230-235`): the insert that adds the state is its claim, a duplicate is
skipped. -/
def dedupAcc : List σ → List σ → List σ
  | _, [] => []
  | seen, x :: xs => if x ∈ seen then dedupAcc seen xs else x :: dedupAcc (x :: seen) xs

theorem mem_dedupAcc : ∀ (xs seen : List σ) (y : σ),
    y ∈ dedupAcc seen xs ↔ y ∈ xs ∧ y ∉ seen
  | [], _, _ => by simp [dedupAcc]
  | x :: xs, seen, y => by
    by_cases hx : x ∈ seen
    · simp only [dedupAcc, if_pos hx, mem_dedupAcc xs seen y, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · subst h1; exact absurd hx h2
        · exact ⟨h1, h2⟩
    · simp only [dedupAcc, if_neg hx, mem_dedupAcc xs (x :: seen) y, List.mem_cons]
      by_cases hy : y = x
      · subst hy; simp [hx]
      · simp [hy]

theorem nodup_dedupAcc : ∀ (xs seen : List σ), (dedupAcc seen xs).Nodup
  | [], _ => by simp [dedupAcc]
  | x :: xs, seen => by
    by_cases hx : x ∈ seen
    · simp only [dedupAcc, if_pos hx]; exact nodup_dedupAcc xs seen
    · simp only [dedupAcc, if_neg hx]
      exact List.nodup_cons.mpr
        ⟨fun h => ((mem_dedupAcc xs (x :: seen) x).mp h).2 List.mem_cons_self,
          nodup_dedupAcc xs (x :: seen)⟩

/-- Sort the initial states by their encoded key; `κ` is the key (an injective code of the
state). Rust: `initial.sort()` (`search_setup.rs:220-223`, only with `--deterministic`). -/
def sortInit (κ : σ → Nat) (xs : List σ) : List σ :=
  List.mergeSort xs (fun a b => decide (κ a ≤ κ b))

theorem sorted_perm_unique_by (κ : σ → Nat) : ∀ {l1 l2 : List σ}, List.Perm l1 l2 →
    (∀ a ∈ l1, ∀ b ∈ l1, κ a = κ b → a = b) →
    l1.Pairwise (fun a b => κ a ≤ κ b) → l2.Pairwise (fun a b => κ a ≤ κ b) → l1 = l2
  | [], l2, hp, _, _, _ => by
    cases l2 with
    | nil => rfl
    | cons b t2 => exact absurd hp.length_eq (by simp)
  | a :: t1, l2, hp, hi, h1, h2 => by
    cases l2 with
    | nil => exact absurd hp.length_eq (by simp)
    | cons b t2 =>
      have ha : a ∈ b :: t2 := hp.mem_iff.mp List.mem_cons_self
      have hb : b ∈ a :: t1 := hp.symm.mem_iff.mp List.mem_cons_self
      have hab : a = b := by
        rcases List.mem_cons.mp hb with hb' | hb'
        · exact hb'.symm
        · rcases List.mem_cons.mp ha with ha' | ha'
          · exact ha'
          · have l1 : κ a ≤ κ b := (List.pairwise_cons.mp h1).1 b hb'
            have l2 : κ b ≤ κ a := (List.pairwise_cons.mp h2).1 a ha'
            exact hi a List.mem_cons_self b (List.mem_cons_of_mem _ hb') (by omega)
      subst hab
      have := sorted_perm_unique_by κ (List.Perm.cons_inv hp)
        (fun x hx y hy => hi x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
      rw [this]

theorem pairwise_sortInit (κ : σ → Nat) (xs : List σ) :
    (sortInit κ xs).Pairwise (fun a b => κ a ≤ κ b) :=
  (List.sorted_mergeSort (le := fun a b => decide (κ a ≤ κ b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) xs).imp
    (by intro a b h; simpa using h)

theorem sortInit_perm (κ : σ → Nat) (xs : List σ) : List.Perm (sortInit κ xs) xs :=
  List.mergeSort_perm xs _

/-- The initial states of a `--deterministic` run: sorted by key, then each state once.
Independent of the order in which the model's `Init` lists them. -/
def initDet (κ : σ → Nat) (xs : List σ) : List σ := dedupAcc [] (sortInit κ xs)

/-- The initial states of a `--tlc-parity` run (without `--deterministic`): in generation
order, the first copy of each state. -/
def initPar (xs : List σ) : List σ := dedupAcc [] xs

/-- **Item C.** The initial level of `--deterministic` does not depend on the order in which
the initial states are generated, when the key `κ` tells states apart. -/
theorem initDet_perm (κ : σ → Nat) {xs ys : List σ} (h : List.Perm xs ys)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, κ a = κ b → a = b) : initDet κ xs = initDet κ ys := by
  unfold initDet
  rw [sorted_perm_unique_by κ ((sortInit_perm κ xs).trans (h.trans (sortInit_perm κ ys).symm))
    (fun a ha b hb => hinj a ((sortInit_perm κ xs).mem_iff.mp ha) b
      ((sortInit_perm κ xs).mem_iff.mp hb))
    (pairwise_sortInit κ xs) (pairwise_sortInit κ ys)]

/-- The initial level is duplicate free and holds exactly the initial states. -/
theorem initDet_spec (κ : σ → Nat) (xs : List σ) :
    (initDet κ xs).Nodup ∧ ∀ y, y ∈ initDet κ xs ↔ y ∈ xs := by
  refine ⟨nodup_dedupAcc _ _, fun y => ?_⟩
  unfold initDet
  rw [mem_dedupAcc]
  simp [(sortInit_perm κ xs).mem_iff]

theorem initPar_spec (xs : List σ) :
    (initPar xs).Nodup ∧ ∀ y, y ∈ initPar xs ↔ y ∈ xs := by
  refine ⟨nodup_dedupAcc _ _, fun y => ?_⟩
  unfold initPar
  rw [mem_dedupAcc]
  simp

/-- **Item C, whole search.** From the initial states of `--deterministic`, any two arrival
orders give the same numbering and parents, and the initial states are numbered by key. -/
theorem numbering_eq_det (succ : σ → List σ) (κ : σ → Nat) (xs : List σ)
    (arr1 arr2 : Nat → List (Cand σ) → List (Cand σ))
    (h1 : ∀ n cs, List.Perm cs (arr1 n cs)) (h2 : ∀ n cs, List.Perm cs (arr2 n cs))
    (fuel : Nat) :
    numbering (initDet κ xs) (search succ arr1 fuel (initDet κ xs)) =
      numbering (initDet κ xs) (search succ arr2 fuel (initDet κ xs)) ∧
    parentIds 0 (initDet κ xs).length (search succ arr1 fuel (initDet κ xs)) =
      parentIds 0 (initDet κ xs).length (search succ arr2 fuel (initDet κ xs)) :=
  numbering_eq succ arr1 arr2 h1 h2 fuel _

/-- The same for `--tlc-parity`. -/
theorem numbering_eq_par (succ : σ → List σ) (xs : List σ)
    (arr1 arr2 : Nat → List (Cand σ) → List (Cand σ))
    (h1 : ∀ n cs, List.Perm cs (arr1 n cs)) (h2 : ∀ n cs, List.Perm cs (arr2 n cs))
    (fuel : Nat) :
    numbering (initPar xs) (search succ arr1 fuel (initPar xs)) =
      numbering (initPar xs) (search succ arr2 fuel (initPar xs)) ∧
    parentIds 0 (initPar xs).length (search succ arr1 fuel (initPar xs)) =
      parentIds 0 (initPar xs).length (search succ arr2 fuel (initPar xs)) :=
  numbering_eq succ arr1 arr2 h1 h2 fuel _

/-! ### Item D: stops -/

/-- `--max-states N`, level by level. `budget` is the number of states that may still be
stored. A join that gives more new states than the budget publishes the prefix in key order
and stops, incomplete. Rust: `take_state(options, limit, id)` at each store (`search_lifecycle`,
used at `seen_pending_publish.rs:253-258`: `shared.graph.incomplete = true; stopped`) and the
header of `seen_late.rs`: "A stop publishes the key-order prefix (capped at `--max-states`)". -/
def parLevelsN (succ : σ → List σ) (arr : Nat → List (Cand σ) → List (Cand σ)) :
    Nat → Nat → List σ → List σ → Nat → List (List (Cand σ)) × Bool
  | 0, _, _, _, _ => ([], false)
  | fuel + 1, n, seen, lv, budget =>
    let nxt := nextLevel seen (arr n (levelCands succ lv))
    if nxt.isEmpty then ([], false)
    else if nxt.length ≤ budget then
      let r := parLevelsN succ arr fuel (n + 1) (nxt.map Cand.st ++ seen) (nxt.map Cand.st)
        (budget - nxt.length)
      (nxt :: r.1, r.2)
    else ([nxt.take budget], true)

def seqLevelsN (succ : σ → List σ) : Nat → List σ → List σ → Nat → List (List (Cand σ)) × Bool
  | 0, _, _, _ => ([], false)
  | fuel + 1, seen, lv, budget =>
    let nxt := seqLevel succ seen lv
    if nxt.isEmpty then ([], false)
    else if nxt.length ≤ budget then
      let r := seqLevelsN succ fuel (nxt.map Cand.st ++ seen) (nxt.map Cand.st)
        (budget - nxt.length)
      (nxt :: r.1, r.2)
    else ([nxt.take budget], true)

/-- With a state limit, the stopped result (the published states, their order,
their parents, and the incomplete flag) is the same for every arrival order. -/
theorem parLevelsN_eq_seqLevelsN (succ : σ → List σ)
    (arr : Nat → List (Cand σ) → List (Cand σ))
    (harr : ∀ n cs, List.Perm cs (arr n cs)) :
    ∀ (fuel n : Nat) (seen lv : List σ) (b : Nat),
      parLevelsN succ arr fuel n seen lv b = seqLevelsN succ fuel seen lv b
  | 0, _, _, _, _ => by simp [parLevelsN, seqLevelsN]
  | fuel + 1, n, seen, lv, b => by
    have h := nextLevel_eq_seqLevel (seen := seen) (succ := succ) (lv := lv)
      (harr n (levelCands succ lv))
    simp only [parLevelsN, seqLevelsN, h]
    split
    · rfl
    · split
      · rw [parLevelsN_eq_seqLevelsN succ arr harr fuel (n + 1)]
      · rfl

/-- The states stored under the limit are the first `b` states of the unlimited
numbering (after the initial states): the same set for every worker count. -/
theorem seqLevelsN_flatten (succ : σ → List σ) :
    ∀ (fuel : Nat) (seen lv : List σ) (b : Nat),
      (seqLevelsN succ fuel seen lv b).1.flatten = (seqLevels succ fuel seen lv).flatten.take b
  | 0, _, _, _ => by simp [seqLevelsN, seqLevels]
  | fuel + 1, seen, lv, b => by
    simp only [seqLevelsN, seqLevels]
    split
    · simp_all
    · rename_i hne
      split
      · rename_i hle
        simp only [List.flatten_cons]
        rw [seqLevelsN_flatten succ fuel _ _ (b - _), List.take_append,
          List.take_of_length_le hle]
      · rename_i hgt
        simp only [List.flatten_cons]
        rw [List.take_append]
        have : b - (seqLevel succ seen lv).length = 0 := by omega
        simp [this]

/-- `--tlc-parity`: the run with the deadlock stop, and the count of transitions. `dead` is true
when a level before the one being expanded had a deadlock state. Then, at the end of the
expansion of this level, the job is decided: the confirm pass does not run (the next level is
not stored) and the transitions of this level are not counted. The result is the list of
published levels, the transitions counted, and whether the search ended by itself (an empty next
level, or a decided job) and not by the bound `fuel`.
Rust: `parity_stop` (`worker_discovery.rs`, the end of the discovery file), `parity_decided`
(`search_lifecycle.rs:183-194`: `graph.deadlock.is_some_and(|state| state < level_start)`),
`shared.graph.transitions = transitions_before`. With `parity = false` there is no stop. -/
/- The transitions counted when the states `lv` are expanded: for each state, the number of
DISTINCT destinations (two transitions of one state to one state count once). Rust:
`worker_expand.rs:180-206` (`scratch.destinations`, `*transition_count += usize::from(fresh)`;
a transition with an assertion is not counted; the model has none). This was `length` in the
first version of this file; the comparison with the engine (third version) showed the difference
on models where two actions reach one state from one parent. -/
def deg (succ : σ → List σ) (lv : List σ) : Nat := (lv.map (fun x => (succ x).eraseDups.length)).sum

def hasDeadlock (succ : σ → List σ) (lv : List σ) : Bool := lv.any (fun x => (succ x).isEmpty)

def parRun (succ : σ → List σ) (arr : Nat → List (Cand σ) → List (Cand σ)) (parity : Bool) :
    Nat → Nat → List σ → List σ → Bool → Nat → List (List (Cand σ)) × Nat × Bool
  | 0, _, _, _, _, tr => ([], tr, false)
  | fuel + 1, n, seen, lv, dead, tr =>
    if parity && dead then ([], tr, true)
    else
      let tr' := tr + deg succ lv
      let nxt := nextLevel seen (arr n (levelCands succ lv))
      if nxt.isEmpty then ([], tr', true)
      else
        let r := parRun succ arr parity fuel (n + 1) (nxt.map Cand.st ++ seen) (nxt.map Cand.st)
          (dead || hasDeadlock succ lv) tr'
        (nxt :: r.1, r.2)

/-- The one-worker run with the same stops. -/
def seqRun (succ : σ → List σ) (parity : Bool) :
    Nat → List σ → List σ → Bool → Nat → List (List (Cand σ)) × Nat × Bool
  | 0, _, _, _, tr => ([], tr, false)
  | fuel + 1, seen, lv, dead, tr =>
    if parity && dead then ([], tr, true)
    else
      let tr' := tr + deg succ lv
      let nxt := seqLevel succ seen lv
      if nxt.isEmpty then ([], tr', true)
      else
        let r := seqRun succ parity fuel (nxt.map Cand.st ++ seen) (nxt.map Cand.st)
          (dead || hasDeadlock succ lv) tr'
        (nxt :: r.1, r.2)

/-- The stopped result of `--tlc-parity`, and the counts of
states and transitions, are the same for every arrival order: the published levels (so their
states, numbers and parents), the number of transitions counted, and the end flag. -/
theorem parRun_eq_seqRun (succ : σ → List σ) (arr : Nat → List (Cand σ) → List (Cand σ))
    (harr : ∀ n cs, List.Perm cs (arr n cs)) (parity : Bool) :
    ∀ (fuel n : Nat) (seen lv : List σ) (dead : Bool) (tr : Nat),
      parRun succ arr parity fuel n seen lv dead tr = seqRun succ parity fuel seen lv dead tr
  | 0, _, _, _, _, _ => by simp [parRun, seqRun]
  | fuel + 1, n, seen, lv, dead, tr => by
    have h := nextLevel_eq_seqLevel (seen := seen) (succ := succ) (lv := lv)
      (harr n (levelCands succ lv))
    simp only [parRun, seqRun, h]
    split
    · rfl
    · split
      · rfl
      · rw [parRun_eq_seqRun succ arr harr parity fuel (n + 1)]

/-- The graph of the stop example: `0 → 1, 2`; `1` is a deadlock; `2 → 3`; `3 → 4`. -/
def stopSucc : Nat → List Nat
  | 0 => [1, 2]
  | 2 => [3]
  | 3 => [4]
  | _ => []

/-- The deadlock is in level 1 (state 1). Level 2 (`[3]`) is expanded with `dead = true`: the
job is decided there; level 3 (`[4]`) is not stored, and the transition `3 → 4`, counted when
level 2 is expanded, is dropped. Counted: `0 → 1, 2` (2) and `2 → 3` (1) = 3. Without the
parity stop the run goes on: levels 1, 2, 3 and 4 transitions. -/
example :
    ((seqRun stopSucc true 10 [0] [0] false 0).1.map (fun lv => lv.map Cand.st),
      (seqRun stopSucc true 10 [0] [0] false 0).2) = ([[1, 2], [3]], (3, true)) := by
  decide

example :
    ((seqRun stopSucc false 10 [0] [0] false 0).1.map (fun lv => lv.map Cand.st),
      (seqRun stopSucc false 10 [0] [0] false 0).2) = ([[1, 2], [3], [4]], (4, true)) := by
  decide

/-! ### Item E: the join on fingerprints -/

/-- The same candidate, with its state replaced by `f` of it (here `f` is the fingerprint). -/
def Cand.map {τ : Type u} (f : σ → τ) (c : Cand σ) : Cand τ := ⟨c.pos, c.t, f c.st⟩

theorem map_key {τ : Type u} (f : σ → τ) (c : Cand σ) : (c.map f).key = c.key := rfl

theorem map_keys {τ : Type u} (f : σ → τ) (cs : List (Cand σ)) :
    (cs.map (Cand.map f)).map Cand.key = cs.map Cand.key := by
  simp only [List.map_map]; rfl

theorem Distinct.map {τ : Type u} (f : σ → τ) {cs : List (Cand σ)} (h : Distinct cs) :
    Distinct (cs.map (Cand.map f)) := by
  unfold Distinct at *; rw [map_keys]; exact h

theorem sortCands_map {τ : Type u} [DecidableEq τ] (f : σ → τ) {cs : List (Cand σ)} (hd : Distinct cs) :
    sortCands (cs.map (Cand.map f)) = (sortCands cs).map (Cand.map f) := by
  apply sorted_perm_unique
  · exact (sortCands_perm _).trans ((sortCands_perm cs).map _).symm
  · exact (hd.map f).perm (sortCands_perm _).symm
  · exact pairwise_sortCands _
  · exact List.pairwise_map.mpr ((pairwise_sortCands cs).imp (by intro a b h; exact h))

/-- If `f` tells apart the states that occur, mapping the candidates and the seen set by `f`
maps the join. `U` is the set of states that occur. -/
theorem nextLevel_map {τ : Type u} [DecidableEq τ] (f : σ → τ) {seen : List σ}
    {cs : List (Cand σ)} (hd : Distinct cs) (U : σ → Prop)
    (hseen : ∀ s ∈ seen, U s) (hcs : ∀ c ∈ cs, U c.st)
    (hinj : ∀ a b, U a → U b → f a = f b → a = b) :
    nextLevel (seen.map f) (cs.map (Cand.map f)) = (nextLevel seen cs).map (Cand.map f) := by
  have hw : winners (seen.map f) (cs.map (Cand.map f)) = (winners seen cs).map (Cand.map f) := by
    unfold winners
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro c hc
    apply decide_eq_decide.mpr
    unfold IsWinner
    simp only [Cand.map, List.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hm => h1 ⟨c.st, hm, rfl⟩, fun d hd' hds => ?_⟩
      have := h2 (Cand.map f d) ⟨d, hd', rfl⟩ (by simp only [Cand.map]; rw [hds])
      simpa [Cand.map, Cand.key] using this
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, hyf⟩
        exact h1 (hinj y c.st (hseen y hy) (hcs c hc) hyf ▸ hy)
      · rintro d ⟨d0, hd0, rfl⟩ hds
        have := h2 d0 hd0 (hinj _ _ (hcs d0 hd0) (hcs c hc) hds)
        simpa [Cand.map, Cand.key] using this
  unfold nextLevel
  rw [hw]
  exact sortCands_map f (hd.sublist (winners_sublist _ _))

/-- The candidates of a level with their states replaced by fingerprints `fp`: what the engine
joins. Rust: `Cand { fp, position, t, .. }` (`worker_expand.rs:104-136`). -/
def fpCands {τ : Type u} (succ : σ → List σ) (fp : σ → τ) (lv : List σ) : List (Cand τ) :=
  (levelCands succ lv).map (Cand.map fp)

/-- The state named by a candidate: the `t`-th successor of the parent at position `pos`.
Rust: the late state is made again from its parent: "the parent decoded, its successors
generated once for all of them, item t taken" (`seen_late.rs` header). -/
def stateOf (succ : σ → List σ) (lv : List σ) {τ : Type u} (c : Cand τ) : Option σ :=
  (lv[c.pos]?).bind (fun x => (succ x)[c.t]?)

/-- The fingerprint-level search. `seenF` holds fingerprints; `lv` holds the states of the last
level, recovered from the winning `(pos, t)` of each fingerprint. -/
def parLevelsFp {τ : Type u} [DecidableEq τ] (succ : σ → List σ) (fp : σ → τ)
    (arr : Nat → List (Cand τ) → List (Cand τ)) :
    Nat → Nat → List τ → List σ → List (List (Cand τ))
  | 0, _, _, _ => []
  | fuel + 1, n, seenF, lv =>
    let nxt := nextLevel seenF (arr n (fpCands succ fp lv))
    if nxt.isEmpty then []
    else nxt :: parLevelsFp succ fp arr fuel (n + 1) (nxt.map Cand.st ++ seenF)
      (nxt.filterMap (stateOf succ lv))

theorem fpCands_distinct {τ : Type u} (succ : σ → List σ) (fp : σ → τ) (lv : List σ) :
    Distinct (fpCands succ fp lv) :=
  (levelCands_distinct succ lv).map fp

/-- **Item E, without injectivity.** The fingerprint-level search does not depend on the
arrival order, whatever `fp` is (collisions included). -/
theorem parLevelsFp_arr_indep {τ : Type u} [DecidableEq τ] (succ : σ → List σ) (fp : σ → τ)
    (arr1 arr2 : Nat → List (Cand τ) → List (Cand τ))
    (h1 : ∀ n cs, List.Perm cs (arr1 n cs)) (h2 : ∀ n cs, List.Perm cs (arr2 n cs)) :
    ∀ (fuel n : Nat) (seenF : List τ) (lv : List σ),
      parLevelsFp succ fp arr1 fuel n seenF lv = parLevelsFp succ fp arr2 fuel n seenF lv
  | 0, _, _, _ => by simp [parLevelsFp]
  | fuel + 1, n, seenF, lv => by
    have e : nextLevel seenF (arr1 n (fpCands succ fp lv)) =
        nextLevel seenF (arr2 n (fpCands succ fp lv)) :=
      (nextLevel_perm (h1 n _) (fpCands_distinct succ fp lv)).symm.trans
        (nextLevel_perm (h2 n _) (fpCands_distinct succ fp lv)) |>.symm |>.symm
    simp only [parLevelsFp, e]
    split
    · rfl
    · rw [parLevelsFp_arr_indep succ fp arr1 arr2 h1 h2 fuel (n + 1)]

/-- **Item E, without injectivity: the winner.** For each fingerprint that is new, the recorded
parent is the candidate with the smallest `(pos, t)` among all candidates with that
fingerprint, and the parent is a real parent in the previous level. -/
theorem fp_winner_min {τ : Type u} [DecidableEq τ] {succ : σ → List σ} {fp : σ → τ}
    {seenF : List τ} {lv : List σ} {cs : List (Cand τ)}
    (h : List.Perm (fpCands succ fp lv) cs) {c : Cand τ} (hc : c ∈ nextLevel seenF cs) :
    c.st ∉ seenF ∧ ∀ d ∈ fpCands succ fp lv, d.st = c.st → keyLe c.key d.key = true := by
  have hc' : c ∈ winners seenF cs := (sortCands_perm _).mem_iff.mp hc
  obtain ⟨hmem, hnew, hmin⟩ := mem_winners.mp hc'
  exact ⟨hnew, fun d hd hds => hmin d (h.mem_iff.mp hd) hds⟩

theorem filterMap_eq_map_of {α β : Type u} (g : α → Option β) (h : α → β) :
    ∀ l : List α, (∀ c ∈ l, g c = some (h c)) → l.filterMap g = l.map h
  | [], _ => rfl
  | c :: l, hl => by
    simp only [List.filterMap_cons, hl c List.mem_cons_self, List.map_cons]
    rw [filterMap_eq_map_of g h l (fun x hx => hl x (List.mem_cons_of_mem _ hx))]

/-- **Item E, with injectivity.** If `fp` is injective on the reachable states, the
fingerprint-level search is the state-level search with each state replaced by its
fingerprint, for any arrival order; the states recovered from `(pos, t)` are the states of the
state-level search. -/
theorem parLevelsFp_eq {τ : Type u} [DecidableEq τ] (succ : σ → List σ) (fp : σ → τ)
    (init : List σ) (hinj : ∀ a b, (∃ k, Reach succ init k a) → (∃ k, Reach succ init k b) →
      fp a = fp b → a = b)
    (arr : Nat → List (Cand τ) → List (Cand τ)) (harr : ∀ n cs, List.Perm cs (arr n cs)) :
    ∀ (fuel n : Nat) (seen lv : List σ),
      (∀ s ∈ seen, ∃ k, Reach succ init k s) → (∀ s ∈ lv, ∃ k, Reach succ init k s) →
      parLevelsFp succ fp arr fuel n (seen.map fp) lv =
        (seqLevels succ fuel seen lv).map (List.map (Cand.map fp))
  | 0, _, _, _, _, _ => by simp [parLevelsFp, seqLevels]
  | fuel + 1, n, seen, lv, hseen, hlv => by
    have hcs : ∀ c ∈ levelCands succ lv, ∃ k, Reach succ init k c.st := by
      intro c hc
      obtain ⟨_, x, hx, hs⟩ := parentCands_mem succ hc
      have hxl : x ∈ lv := List.mem_of_getElem? (by simpa using hx)
      obtain ⟨k, hk⟩ := hlv x hxl
      exact ⟨k + 1, x, hk, List.mem_of_getElem? hs⟩
    have e1 : nextLevel (seen.map fp) (arr n (fpCands succ fp lv)) =
        (seqLevel succ seen lv).map (Cand.map fp) := by
      rw [← nextLevel_perm (harr n _) (fpCands_distinct succ fp lv)]
      unfold fpCands
      rw [nextLevel_map fp (levelCands_distinct succ lv) _ hseen hcs hinj]
      rw [nextLevel_eq_seqLevel (List.Perm.refl _)]
    have hnx : ∀ c ∈ seqLevel succ seen lv, c ∈ levelCands succ lv := by
      intro c hc
      rw [seqLevel_eq_firstNew] at hc
      rw [firstNew_eq_winners _ _ (levelCands_sorted succ lv) (levelCands_distinct succ lv)] at hc
      exact (mem_winners.mp hc).1
    have e2 : ((seqLevel succ seen lv).map (Cand.map fp)).filterMap (stateOf succ lv) =
        (seqLevel succ seen lv).map Cand.st := by
      rw [List.filterMap_map]
      apply filterMap_eq_map_of
      intro c hc
      obtain ⟨_, x, hx, hs⟩ := parentCands_mem succ (hnx c hc)
      have hx' : lv[c.pos]? = some x := by simpa using hx
      simp [stateOf, Cand.map, Function.comp, hx', hs]
    simp only [parLevelsFp, seqLevels, e1, e2, List.isEmpty_map]
    split
    · rfl
    · have : ((seqLevel succ seen lv).map (Cand.map fp)).map Cand.st ++ seen.map fp =
          ((seqLevel succ seen lv).map Cand.st ++ seen).map fp := by
        simp [List.map_map, Function.comp, Cand.map]
      rw [this, parLevelsFp_eq succ fp init hinj arr harr fuel (n + 1)]
      · simp
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
          exact hcs c (hnx c (by simpa using hc))
        · exact hseen s hs
      · intro s hs
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
        exact hcs c (hnx c hc)

/-! ### Item G: counts -/

theorem firstNew_states_nodup : ∀ (cs : List (Cand σ)) (seen : List σ),
    ((firstNew seen cs).map Cand.st).Nodup
  | [], _ => by simp [firstNew]
  | c :: cs, seen => by
    by_cases hc : c.st ∈ seen
    · simp only [firstNew, if_pos hc]; exact firstNew_states_nodup cs seen
    · simp only [firstNew, if_neg hc, List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, firstNew_states_nodup cs (c.st :: seen)⟩
      intro h
      exact ((mem_firstNew_states cs (c.st :: seen) c.st).mp h).2 List.mem_cons_self

/-- The states of all levels of the one-worker run are pairwise different and new. -/
theorem seqLevels_nodup (succ : σ → List σ) : ∀ (fuel : Nat) (seen lv : List σ),
    ((seqLevels succ fuel seen lv).flatMap (fun L => L.map Cand.st)).Nodup ∧
    ∀ s ∈ (seqLevels succ fuel seen lv).flatMap (fun L => L.map Cand.st), s ∉ seen
  | 0, _, _ => by simp [seqLevels]
  | fuel + 1, seen, lv => by
    simp only [seqLevels]
    split
    · simp
    · rename_i hne
      have ih := seqLevels_nodup succ fuel ((seqLevel succ seen lv).map Cand.st ++ seen)
        ((seqLevel succ seen lv).map Cand.st)
      simp only [List.flatMap_cons]
      have hnew : ∀ s ∈ (seqLevel succ seen lv).map Cand.st, s ∉ seen := by
        intro s hs
        exact ((seqLevel_states succ seen lv s).mp hs).2
      refine ⟨?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨by rw [seqLevel_eq_firstNew]; exact firstNew_states_nodup _ _, ih.1, ?_⟩
        intro a ha b hb hab
        exact (ih.2 b hb) (by rw [← hab]; exact List.mem_append_left _ ha)
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact hnew s hs
        · intro hm
          exact (ih.2 s hs) (List.mem_append_right _ hm)

/-- **Item G, distinct states.** The numbering lists each state once (so its length is the
number of distinct states): the initial states are distinct, and each level holds new states. -/
theorem numbering_nodup (succ : σ → List σ) (fuel : Nat) {init : List σ}
    (hinit : init.Nodup) : (numbering init (seqSearch succ fuel init)).Nodup := by
  unfold numbering seqSearch
  rw [List.nodup_append]
  obtain ⟨h1, h2⟩ := seqLevels_nodup succ fuel init init
  exact ⟨hinit, h1, fun a ha b hb hab => (h2 b hb) (hab ▸ ha)⟩

/-- **Item G, distinct states for any arrival order.** -/
theorem numbering_nodup_par (succ : σ → List σ) (arr : Nat → List (Cand σ) → List (Cand σ))
    (harr : ∀ n cs, List.Perm cs (arr n cs)) (fuel : Nat) {init : List σ}
    (hinit : init.Nodup) : (numbering init (search succ arr fuel init)).Nodup := by
  rw [search_eq_seqSearch succ arr harr]
  exact numbering_nodup succ fuel hinit

theorem deg_append (succ : σ → List σ) (a b : List σ) : deg succ (a ++ b) = deg succ a + deg succ b := by
  simp [deg, List.map_append, List.sum_append_nat]

/-- Without a parity stop, a run that ends by itself counts every transition of every numbered
state, once: the transitions counted are `deg` of the numbering. -/
theorem seqRun_transitions (succ : σ → List σ) : ∀ (fuel : Nat) (seen lv : List σ) (dead : Bool)
    (tr : Nat), (seqRun succ false fuel seen lv dead tr).2.2 = true →
    (seqRun succ false fuel seen lv dead tr).2.1 =
      tr + deg succ lv + (((seqRun succ false fuel seen lv dead tr).1.map
        (fun L => deg succ (L.map Cand.st))).sum)
  | 0, _, _, _, _, h => by simp [seqRun] at h
  | fuel + 1, seen, lv, dead, tr, h => by
    by_cases hne : (seqLevel succ seen lv).isEmpty = true
    · simp [seqRun, hne]
    · have hne' : (seqLevel succ seen lv).isEmpty = false := by simpa using hne
      have ih := seqRun_transitions succ fuel ((seqLevel succ seen lv).map Cand.st ++ seen)
        ((seqLevel succ seen lv).map Cand.st) (dead || hasDeadlock succ lv) (tr + deg succ lv)
      simp only [seqRun, Bool.false_and, hne', if_false, Bool.false_eq_true, List.map_cons,
        List.sum_cons] at h ⊢
      have := ih h
      rw [this]; omega

/-- **Item G, transitions.** In a run without stops, the number of transitions counted is the
sum of the out-degrees of the states, and it is the same for every arrival order. -/
theorem transitions_par (succ : σ → List σ) (arr : Nat → List (Cand σ) → List (Cand σ))
    (harr : ∀ n cs, List.Perm cs (arr n cs)) (fuel : Nat) (init : List σ) :
    parRun succ arr false fuel 0 init init false 0 = seqRun succ false fuel init init false 0 :=
  parRun_eq_seqRun succ arr harr false fuel 0 init init false 0

/-! ### Item F: the transition index -/

/-- Reachability does not depend on the order of the successors of a state. -/
theorem Reach_congr {succ succ' : σ → List σ} (init : List σ)
    (h : ∀ x s, s ∈ succ x ↔ s ∈ succ' x) :
    ∀ (k : Nat) (s : σ), Reach succ init k s ↔ Reach succ' init k s
  | 0, _ => Iff.rfl
  | k + 1, s => by
    simp only [Reach, Talia.Sys.ReachAt]
    constructor
    · rintro ⟨x, hx, hs⟩; exact ⟨x, (Reach_congr init h k x).mp hx, (h x s).mp hs⟩
    · rintro ⟨x, hx, hs⟩; exact ⟨x, (Reach_congr init h k x).mpr hx, (h x s).mpr hs⟩

/-- The states at distance exactly `k`. -/
def Depth (succ : σ → List σ) (init : List σ) (k : Nat) (s : σ) : Prop :=
  Reach succ init k s ∧ ∀ j, j < k → ¬ Reach succ init j s

theorem depth_pred {succ : σ → List σ} {init : List σ} {m : Nat} {s : σ}
    (h : Depth succ init (m + 1) s) : ∃ x, Depth succ init m x ∧ s ∈ succ x := by
  obtain ⟨⟨x, hx, hs⟩, hn⟩ := h
  exact ⟨x, ⟨hx, fun j hj hr => hn (j + 1) (by omega) ⟨x, hr, hs⟩⟩, hs⟩

theorem depth_prefix {succ : σ → List σ} {init : List σ} :
    ∀ (d m : Nat) (s : σ), Depth succ init (m + d) s → ∃ y, Depth succ init m y
  | 0, m, s, h => ⟨s, h⟩
  | d + 1, m, s, h => by
    have h' : Depth succ init ((m + d) + 1) s := h
    obtain ⟨x, hx, _⟩ := depth_pred h'
    exact depth_prefix d m x hx

/-- Completeness of the levels: a state at distance `n + 1 + i` is in level `i` of the run,
if the fuel allows level `i`. -/
theorem seqLevels_complete (succ : σ → List σ) (init : List σ) :
    ∀ (fuel n : Nat) (seen lv : List σ), Inv succ init n seen lv →
      ∀ (i : Nat), i < fuel → ∀ s, Depth succ init (n + 1 + i) s →
        ∃ L, (seqLevels succ fuel seen lv)[i]? = some L ∧ s ∈ L.map Cand.st
  | 0, _, _, _, _, i, hi, _, _ => by omega
  | fuel + 1, n, seen, lv, hinv, i, hi, s, hs => by
    have hstep := hinv.step
    cases i with
    | zero =>
      have hm : s ∈ (seqLevel succ seen lv).map Cand.st := (hstep.1 s).mpr hs
      have hne : (seqLevel succ seen lv).isEmpty = false := by
        cases h : (seqLevel succ seen lv) with
        | nil => rw [h] at hm; simp at hm
        | cons c cs => rfl
      refine ⟨seqLevel succ seen lv, ?_, hm⟩
      simp [seqLevels, hne]
    | succ i =>
      obtain ⟨y, hy⟩ := depth_prefix (succ := succ) (init := init) (i + 1) (n + 1) s
        (by have : n + 1 + (i + 1) = n + 1 + (i + 1) := rfl; exact hs)
      have hym : y ∈ (seqLevel succ seen lv).map Cand.st := (hstep.1 y).mpr hy
      have hne : (seqLevel succ seen lv).isEmpty = false := by
        cases h : (seqLevel succ seen lv) with
        | nil => rw [h] at hym; simp at hym
        | cons c cs => rfl
      have ih := seqLevels_complete succ init fuel (n + 1) _ _ hstep i (by omega) s
        (by have e : n + 1 + 1 + i = n + 1 + (i + 1) := by omega
            rw [e]; exact hs)
      obtain ⟨L, hL, hsL⟩ := ih
      refine ⟨L, ?_, hsL⟩
      simp [seqLevels, hne, hL]

theorem Inv_init (succ : σ → List σ) (init : List σ) : Inv succ init 0 init init := by
  constructor
  · intro s; simp [Reach, Talia.Sys.ReachAt]
  · intro s; constructor
    · intro h; exact ⟨0, Nat.le_refl _, h⟩
    · rintro ⟨j, hj, hr⟩
      have : j = 0 := by omega
      subst this; exact hr

/-- Level `i` of the one-worker run holds exactly the states at distance `i + 1`
(if the fuel allows level `i`). -/
theorem mem_level_iff (succ : σ → List σ) (init : List σ) (fuel i : Nat) (hi : i < fuel) (s : σ) :
    (∃ L, (seqSearch succ fuel init)[i]? = some L ∧ s ∈ L.map Cand.st) ↔
      Depth succ init (i + 1) s := by
  constructor
  · rintro ⟨L, hL, hs⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    have := seqLevels_depth succ init fuel 0 init init (Inv_init succ init) i L hL c hc
    have e : 0 + 1 + i = i + 1 := by omega
    rw [e] at this
    exact this
  · intro h
    have := seqLevels_complete succ init fuel 0 init init (Inv_init succ init) i hi s
      (by have e : 0 + 1 + i = i + 1 := by omega
          rw [e]; exact h)
    exact this

/-- **Item F.** The numbering is a function of `succ`, and `succ` is a list per state: its order
is the transition index `t`. If the successors of each state are reordered, the numbers and the
parents may change (`reorder_changes_numbers`), but the set of states of each level, the
BFS depth of each state and the number of levels do not: a level holds the states at
distance `i + 1` whatever the order. So the property "the result does not depend on the worker
count" holds for the order in which the code generates the successors, and the order itself
only decides the numbers inside a level. -/
theorem levels_reorder_invariant (succ succ' : σ → List σ) (init : List σ)
    (h : ∀ x s, s ∈ succ x ↔ s ∈ succ' x) (fuel i : Nat) (hi : i < fuel) (s : σ) :
    (∃ L, (seqSearch succ fuel init)[i]? = some L ∧ s ∈ L.map Cand.st) ↔
      (∃ L, (seqSearch succ' fuel init)[i]? = some L ∧ s ∈ L.map Cand.st) := by
  rw [mem_level_iff succ init fuel i hi, mem_level_iff succ' init fuel i hi]
  unfold Depth
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Reach_congr init h _ s).mp h1, fun j hj hr => h2 j hj ((Reach_congr init h j s).mpr hr)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Reach_congr init h _ s).mpr h1, fun j hj hr => h2 j hj ((Reach_congr init h j s).mp hr)⟩

/-- Reversing the successors of every state changes the numbers (graph of item B). -/
def cexSuccRev : Nat → List Nat
  | 0 => [6, 5]
  | 1 => [7, 6]
  | _ => []

example : ((seqLevel cexSucc ([0, 1] : List Nat) [0, 1]).map Cand.st,
    (seqLevel cexSuccRev ([0, 1] : List Nat) [0, 1]).map Cand.st) =
      ([5, 6, 7], [6, 5, 7]) := by
  decide

theorem reorder_changes_numbers :
    (seqLevel cexSucc ([0, 1] : List Nat) [0, 1]).map Cand.st ≠
      (seqLevel cexSuccRev ([0, 1] : List Nat) [0, 1]).map Cand.st := by
  decide

/-! ### Round 3, item A: the numbered states are the reachable states -/

theorem seqRun_fst (succ : σ → List σ) : ∀ (fuel : Nat) (seen lv : List σ) (dead : Bool) (tr : Nat),
    (seqRun succ false fuel seen lv dead tr).1 = seqLevels succ fuel seen lv
  | 0, _, _, _, _ => by simp [seqRun, seqLevels]
  | fuel + 1, seen, lv, dead, tr => by
    by_cases hne : (seqLevel succ seen lv).isEmpty = true
    · simp [seqRun, seqLevels, hne]
    · simp [seqRun, seqLevels, hne, seqRun_fst succ fuel]

theorem exists_depth {succ : σ → List σ} {init : List σ} :
    ∀ (k : Nat) (s : σ), Reach succ init k s → ∃ d, Depth succ init d s
  | k, s, h => by
    by_cases hmin : ∀ j, j < k → ¬ Reach succ init j s
    · exact ⟨k, h, hmin⟩
    · have : ∃ j, j < k ∧ Reach succ init j s := by
        by_cases hx : ∃ j, j < k ∧ Reach succ init j s
        · exact hx
        · exact absurd (fun j hj hr => hx ⟨j, hj, hr⟩) hmin
      obtain ⟨j, hj, hr⟩ := this
      exact exists_depth j s hr
termination_by k => k

/-- A run that ends by itself (an empty next level) has numbered every reachable state:
each reachable state is in `seen` or in a published level. -/
theorem seqRun_covers (succ : σ → List σ) (init : List σ) :
    ∀ (fuel n : Nat) (seen lv : List σ) (dead : Bool) (tr : Nat), Inv succ init n seen lv →
      (seqRun succ false fuel seen lv dead tr).2.2 = true →
      ∀ s, (∃ k, Reach succ init k s) →
        s ∈ seen ∨ s ∈ (seqLevels succ fuel seen lv).flatMap (fun L => L.map Cand.st)
  | 0, _, _, _, _, _, _, h, _, _ => by simp [seqRun] at h
  | fuel + 1, n, seen, lv, dead, tr, hinv, h, s, ⟨k, hk⟩ => by
    have hstep := hinv.step
    obtain ⟨d, hd⟩ := exists_depth k s hk
    by_cases hne : (seqLevel succ seen lv).isEmpty = true
    · left
      by_cases hle : d ≤ n
      · exact (hinv.2 s).mpr ⟨d, hle, hd.1⟩
      · exfalso
        obtain ⟨y, hy⟩ := depth_prefix (succ := succ) (init := init) (d - (n + 1)) (n + 1) s
          (by have : n + 1 + (d - (n + 1)) = d := by omega
              rw [this]; exact hd)
        have hym : y ∈ (seqLevel succ seen lv).map Cand.st := (hstep.1 y).mpr hy
        cases hl : seqLevel succ seen lv with
        | nil => rw [hl] at hym; simp at hym
        | cons c cs => rw [hl] at hne; simp at hne
    · have hne' : (seqLevel succ seen lv).isEmpty = false := by simpa using hne
      simp only [seqRun, Bool.false_and, hne', if_false, Bool.false_eq_true] at h
      have ih := seqRun_covers succ init fuel (n + 1)
        ((seqLevel succ seen lv).map Cand.st ++ seen) ((seqLevel succ seen lv).map Cand.st)
        (dead || hasDeadlock succ lv) (tr + deg succ lv) hstep h s ⟨k, hk⟩
      simp only [seqLevels, hne', if_false, Bool.false_eq_true, List.flatMap_cons]
      rcases ih with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · right; exact List.mem_append_left _ h2
        · left; exact h2
      · right; exact List.mem_append_right _ h1

/-- **Round 3, item A.** If the one-worker run ends by itself (the graph has finitely many
reachable states and the levels become empty), a state is numbered if and only if it is
reachable, and each state is numbered once. So the number of numbered states is the number of
reachable states, at every worker count (`numbering_eq`, `numbering_nodup_par`). -/
theorem numbering_iff_reachable (succ : σ → List σ) (init : List σ) (hinit : init.Nodup)
    (fuel : Nat) (h : (seqRun succ false fuel init init false 0).2.2 = true) :
    (numbering init (seqSearch succ fuel init)).Nodup ∧
    ∀ s, s ∈ numbering init (seqSearch succ fuel init) ↔ ∃ k, Reach succ init k s := by
  refine ⟨numbering_nodup succ fuel hinit, fun s => ?_⟩
  unfold numbering seqSearch
  rw [List.mem_append]
  constructor
  · rintro (hs | hs)
    · exact ⟨0, hs⟩
    · obtain ⟨L, hL, hsL⟩ := List.mem_flatMap.mp hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hsL
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hL
      have := seqLevels_depth succ init fuel 0 init init (Inv_init succ init) i L hi c hc
      exact ⟨0 + 1 + i, this.1⟩
  · intro hr
    rcases seqRun_covers succ init fuel 0 init init false 0 (Inv_init succ init) h s hr with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1

/-- The deadlock state that the run reports (the first by number among the states without a
successor). Rust: the records of a level are applied at its end sorted by key
(`seen_records.rs`, `Record::key = (position, t or -1, order)`; a deadlock is `(position, -1, 0)`),
and `apply_deadlock` keeps the first (`graph.deadlock.get_or_insert(id)`, `seen_records.rs:109`).
So the reported deadlock is the smallest position of the first level that has one. -/
def reportedDeadlock (succ : σ → List σ) (nums : List σ) : Option σ :=
  nums.find? (fun s => (succ s).isEmpty)

/-- **Round 3, item A (deadlock state).** The reported deadlock state is the same for every
arrival order (it is a function of the numbering). -/
theorem reportedDeadlock_indep (succ : σ → List σ) (arr1 arr2 : Nat → List (Cand σ) → List (Cand σ))
    (h1 : ∀ n cs, List.Perm cs (arr1 n cs)) (h2 : ∀ n cs, List.Perm cs (arr2 n cs))
    (fuel : Nat) (init : List σ) :
    reportedDeadlock succ (numbering init (search succ arr1 fuel init)) =
      reportedDeadlock succ (numbering init (search succ arr2 fuel init)) := by
  rw [(numbering_eq succ arr1 arr2 h1 h2 fuel init).1]

#print axioms numbering_iff_reachable
#print axioms reportedDeadlock_indep
#print axioms levels_reorder_invariant
#print axioms numbering_nodup_par
#print axioms seqRun_transitions
#print axioms parRun_eq_seqRun
#print axioms parLevelsN_eq_seqLevelsN
#print axioms seqLevelsN_flatten
#print axioms parLevelsFp_eq
#print axioms parLevelsFp_arr_indep
#print axioms fp_winner_min
#print axioms initDet_perm
#print axioms numbering_eq_det
#print axioms nextLevel_drop
#print axioms nextLevel_keepRun
#print axioms nextLevel_perm
#print axioms nextLevel_eq_seqLevel
#print axioms parLevels_eq_seqLevels
#print axioms numbering_eq
#print axioms nextLevel_parent
#print axioms seqLevels_depth
#print axioms search_depth
#print axioms joinChunks_eq_nextLevel
#print axioms joinChunks_eq_seqLevel

end Talia.Search.DiscoveryOrder
