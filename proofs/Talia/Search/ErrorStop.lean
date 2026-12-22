import Talia.Search.DiscoveryOrder

set_option linter.unusedSectionVars false

namespace Talia.Search.DiscoveryOrder

universe u

inductive Fail where
  | expansion
  | check
  deriving DecidableEq, Repr

structure Failures (σ : Type u) where
  expansion : σ → Nat → Bool
  check : σ → Bool

variable {σ : Type u} [DecidableEq σ]

def failOf (F : Failures σ) (seen lv : List σ) (cs : List (Cand σ)) (c : Cand σ) : Option Fail :=
  if (lv[c.pos]?).any (fun x => F.expansion x c.t) then some Fail.expansion
  else if decide (IsWinner seen cs c) && F.check c.st then some Fail.check
  else none

def failing (F : Failures σ) (seen lv : List σ) (cs : List (Cand σ)) : List (Cand σ) :=
  sortCands (cs.filter (fun c => (failOf F seen lv cs c).isSome))

def errPlace (F : Failures σ) (seen lv : List σ) (cs : List (Cand σ)) : Option (Cand σ × Fail) :=
  match failing F seen lv cs with
  | [] => none
  | c :: _ => (failOf F seen lv cs c).map (fun f => (c, f))

def keyLt (a b : Nat × Nat) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

def beforePlace (p : Cand σ × Fail) (c : Cand σ) : Bool :=
  keyLt c.key p.1.key || (decide (p.2 = Fail.check) && decide (c.key = p.1.key))

def cutCands (p : Cand σ × Fail) (cs : List (Cand σ)) : List (Cand σ) :=
  cs.filter (beforePlace p)

def cutDeg (succ : σ → List σ) (lv : List σ) (p : Cand σ × Fail) : Nat :=
  deg succ (lv.take p.1.pos) +
    ((lv[p.1.pos]?).map (fun x =>
      ((succ x).take (p.1.t + if p.2 = Fail.check then 1 else 0)).eraseDups.length)).getD 0

def runE (F : Failures σ) (succ : σ → List σ) (arr : Nat → List (Cand σ) → List (Cand σ)) :
    Nat → Nat → List σ → List σ → Nat →
      List (List (Cand σ)) × Nat × Option (Nat × (Cand σ × Fail))
  | 0, _, _, _, tr => ([], tr, none)
  | fuel + 1, n, seen, lv, tr =>
    match errPlace F seen lv (arr n (levelCands succ lv)) with
    | some p =>
      ([nextLevel seen (cutCands p (arr n (levelCands succ lv)))], tr + cutDeg succ lv p, some (n, p))
    | none =>
      let tr' := tr + deg succ lv
      let nxt := nextLevel seen (arr n (levelCands succ lv))
      if nxt.isEmpty then ([], tr', none)
      else
        let r := runE F succ arr fuel (n + 1) (nxt.map Cand.st ++ seen) (nxt.map Cand.st) tr'
        (nxt :: r.1, r.2)

def oneWorker (F : Failures σ) (succ : σ → List σ) :
    Nat → Nat → List σ → List σ → Nat →
      List (List (Cand σ)) × Nat × Option (Nat × (Cand σ × Fail)) :=
  runE F succ (fun _ cs => cs)

def keptRecords (bad : σ → Bool)
    (r : List (List (Cand σ)) × Nat × Option (Nat × (Cand σ × Fail))) : List (Cand σ) :=
  r.1.flatten.filter (fun c => bad c.st)

theorem isWinner_perm {seen : List σ} {cs1 cs2 : List (Cand σ)} (h : List.Perm cs1 cs2)
    (c : Cand σ) : IsWinner seen cs1 c ↔ IsWinner seen cs2 c := by
  simp only [IsWinner, h.mem_iff]

theorem failOf_perm (F : Failures σ) (seen lv : List σ) {cs1 cs2 : List (Cand σ)}
    (h : List.Perm cs1 cs2) (c : Cand σ) : failOf F seen lv cs1 c = failOf F seen lv cs2 c := by
  unfold failOf
  have hw : decide (IsWinner seen cs1 c) = decide (IsWinner seen cs2 c) :=
    decide_eq_decide.mpr (isWinner_perm h c)
  rw [hw]

theorem failing_perm (F : Failures σ) (seen lv : List σ) {cs1 cs2 : List (Cand σ)}
    (h : List.Perm cs1 cs2) (hd : Distinct cs1) : failing F seen lv cs1 = failing F seen lv cs2 := by
  unfold failing
  have hf : cs1.filter (fun c => (failOf F seen lv cs1 c).isSome) =
      cs1.filter (fun c => (failOf F seen lv cs2 c).isSome) := by
    apply List.filter_congr
    intro c _
    rw [failOf_perm F seen lv h c]
  rw [hf]
  have hp : List.Perm (cs1.filter (fun c => (failOf F seen lv cs2 c).isSome))
      (cs2.filter (fun c => (failOf F seen lv cs2 c).isSome)) := h.filter _
  have hd' : Distinct (cs1.filter (fun c => (failOf F seen lv cs2 c).isSome)) :=
    hd.sublist List.filter_sublist
  exact sorted_perm_unique
    (((sortCands_perm _).trans hp).trans (sortCands_perm _).symm)
    (hd'.perm (sortCands_perm _).symm) (pairwise_sortCands _) (pairwise_sortCands _)

theorem errPlace_perm (F : Failures σ) (seen lv : List σ) {cs1 cs2 : List (Cand σ)}
    (h : List.Perm cs1 cs2) (hd : Distinct cs1) : errPlace F seen lv cs1 = errPlace F seen lv cs2 := by
  unfold errPlace
  rw [failing_perm F seen lv h hd]
  split
  · rfl
  · rw [failOf_perm F seen lv h]

theorem cutCands_level_perm (seen : List σ) (p : Cand σ × Fail) {cs1 cs2 : List (Cand σ)}
    (h : List.Perm cs1 cs2) (hd : Distinct cs1) :
    nextLevel seen (cutCands p cs1) = nextLevel seen (cutCands p cs2) :=
  nextLevel_perm (h.filter _) (hd.sublist List.filter_sublist)

def runP (F : Failures σ) (succ : σ → List σ)
    (arr : Nat → List σ → List (Cand σ) → List (Cand σ)) :
    Nat → Nat → List σ → List σ → Nat →
      List (List (Cand σ)) × Nat × Option (Nat × (Cand σ × Fail))
  | 0, _, _, _, tr => ([], tr, none)
  | fuel + 1, n, seen, lv, tr =>
    match errPlace F seen lv (arr n seen (levelCands succ lv)) with
    | some p =>
      ([nextLevel seen (cutCands p (arr n seen (levelCands succ lv)))], tr + cutDeg succ lv p,
        some (n, p))
    | none =>
      let tr' := tr + deg succ lv
      let nxt := nextLevel seen (arr n seen (levelCands succ lv))
      if nxt.isEmpty then ([], tr', none)
      else
        let r := runP F succ arr fuel (n + 1) (nxt.map Cand.st ++ seen) (nxt.map Cand.st) tr'
        (nxt :: r.1, r.2)

def PartialArrival (p : Cand σ × Fail) (full cs : List (Cand σ)) : Prop :=
  Distinct cs ∧ (∀ c ∈ cs, c ∈ full) ∧ p.1 ∈ cs ∧ (∀ c ∈ full, beforePlace p c = true → c ∈ cs)

theorem keyLt_of_not_keyLe {a b : Nat × Nat} (h : ¬ keyLe a b = true) : keyLt b a = true := by
  simp only [keyLe, keyLt, decide_eq_true_eq] at h ⊢
  omega

theorem keyLt_of_keyLt_keyLe {a b c : Nat × Nat} (h1 : keyLt a b = true) (h2 : keyLe b c = true) :
    keyLt a c = true := by
  simp only [keyLe, keyLt, decide_eq_true_eq] at h1 h2 ⊢
  omega

theorem not_keyLt_of_keyLe {a b : Nat × Nat} (h : keyLe a b = true) : ¬ keyLt b a = true := by
  simp only [keyLe, keyLt, decide_eq_true_eq] at h ⊢
  omega

theorem isWinner_sub {seen : List σ} {full cs : List (Cand σ)} {c : Cand σ}
    (hsub : ∀ d ∈ cs, d ∈ full) (hlow : ∀ d ∈ full, keyLt d.key c.key = true → d ∈ cs) :
    IsWinner seen cs c ↔ IsWinner seen full c := by
  constructor
  · rintro ⟨hs, hw⟩
    refine ⟨hs, fun d hd hst => ?_⟩
    by_cases hle : keyLe c.key d.key = true
    · exact hle
    · exact absurd (hw d (hlow d hd (keyLt_of_not_keyLe hle)) hst) hle
  · rintro ⟨hs, hw⟩
    exact ⟨hs, fun d hd hst => hw d (hsub d hd) hst⟩

theorem failOf_sub (F : Failures σ) (seen lv : List σ) {full cs : List (Cand σ)} {c : Cand σ}
    (hsub : ∀ d ∈ cs, d ∈ full) (hlow : ∀ d ∈ full, keyLt d.key c.key = true → d ∈ cs) :
    failOf F seen lv cs c = failOf F seen lv full c := by
  unfold failOf
  rw [decide_eq_decide.mpr (isWinner_sub hsub hlow)]

theorem mem_failing (F : Failures σ) (seen lv : List σ) (cs : List (Cand σ)) (c : Cand σ) :
    c ∈ failing F seen lv cs ↔ c ∈ cs ∧ (failOf F seen lv cs c).isSome = true := by
  unfold failing
  rw [(sortCands_perm _).mem_iff, List.mem_filter]

theorem distinct_failing (F : Failures σ) (seen lv : List σ) {cs : List (Cand σ)} (hd : Distinct cs) :
    Distinct (failing F seen lv cs) :=
  (hd.sublist List.filter_sublist).perm (sortCands_perm _).symm

theorem errPlace_mem {F : Failures σ} {seen lv : List σ} {cs : List (Cand σ)} {p : Cand σ × Fail}
    (h : errPlace F seen lv cs = some p) : p.1 ∈ cs := by
  unfold errPlace at h
  split at h
  · cases h
  · rename_i c rest hf
    cases hc : failOf F seen lv cs c with
    | none => simp [hc] at h
    | some f =>
      simp only [hc, Option.map_some, Option.some.injEq] at h
      subst h
      have : c ∈ failing F seen lv cs := by rw [hf]; exact List.mem_cons_self
      exact ((mem_failing F seen lv cs c).mp this).1

theorem low_in_arrival {full cs : List (Cand σ)} {p : Cand σ × Fail} {c : Cand σ}
    (ha : PartialArrival p full cs) (hc : keyLe c.key p.1.key = true) :
    ∀ d ∈ full, keyLt d.key c.key = true → d ∈ cs := by
  intro d hd hlt
  apply ha.2.2.2 d hd
  simp [beforePlace, keyLt_of_keyLt_keyLe hlt hc]

theorem errPlace_partial (F : Failures σ) {seen lv : List σ} {full cs : List (Cand σ)}
    {p : Cand σ × Fail} (hp : errPlace F seen lv full = some p) (ha : PartialArrival p full cs) :
    errPlace F seen lv cs = some p := by
  obtain ⟨h, f⟩ := p
  unfold errPlace at hp
  split at hp
  · cases hp
  · rename_i h0 rest hf
    cases hc0 : failOf F seen lv full h0 with
    | none => simp [hc0] at hp
    | some f0 =>
      simp only [hc0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hmin : ∀ c ∈ failing F seen lv full, keyLe h0.key c.key = true := by
        intro c hc
        rw [hf] at hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact keyLe_refl _
        · have hs := pairwise_sortCands (cs := full.filter (fun c => (failOf F seen lv full c).isSome))
          unfold failing at hf
          rw [hf] at hs
          exact (List.pairwise_cons.mp hs).1 c hc
      have hh_in : h0 ∈ cs := ha.2.2.1
      have hh_fail : failOf F seen lv cs h0 = some f0 := by
        rw [failOf_sub F seen lv ha.2.1 (low_in_arrival ha (keyLe_refl _)), hc0]
      have hlow_all : ∀ c ∈ failing F seen lv cs, keyLe h0.key c.key = true := by
        intro c hc
        obtain ⟨hcs, hsome⟩ := (mem_failing F seen lv cs c).mp hc
        by_cases hle : keyLe h0.key c.key = true
        · exact hle
        · exfalso
          have hlt := keyLt_of_not_keyLe hle
          have hcl : keyLe c.key h0.key = true := by
            simp only [keyLe, keyLt, decide_eq_true_eq] at hlt ⊢
            omega
          have heq := failOf_sub F seen lv ha.2.1 (low_in_arrival ha hcl) (c := c)
          rw [heq] at hsome
          have := hmin c ((mem_failing F seen lv full c).mpr ⟨ha.2.1 c hcs, hsome⟩)
          exact hle this
      have hmem : h0 ∈ failing F seen lv cs :=
        (mem_failing F seen lv cs h0).mpr ⟨hh_in, by rw [hh_fail]; rfl⟩
      have hd := distinct_failing F seen lv ha.1
      unfold errPlace
      split
      · rename_i hnil
        rw [hnil] at hmem
        cases hmem
      · rename_i k rest' hk
        have hkmem : k ∈ failing F seen lv cs := by rw [hk]; exact List.mem_cons_self
        have hkh : keyLe k.key h0.key = true := by
          rw [hk] at hmem
          rcases List.mem_cons.mp hmem with h | h
          · rw [h]; exact keyLe_refl _
          · have hs := pairwise_sortCands (cs := cs.filter (fun c => (failOf F seen lv cs c).isSome))
            unfold failing at hk
            rw [hk] at hs
            exact (List.pairwise_cons.mp hs).1 h0 h
        have hkey : k.key = h0.key := keyLe_antisymm hkh (hlow_all k hkmem)
        have hkeq : k = h0 := hd.key_inj hkmem hmem hkey
        rw [hkeq, hh_fail]
        rfl

theorem cut_partial {seen : List σ} {full cs : List (Cand σ)} {p : Cand σ × Fail}
    (hfull : Distinct full) (ha : PartialArrival p full cs) :
    nextLevel seen (cutCands p cs) = nextLevel seen (cutCands p full) := by
  have hm : ∀ x, x ∈ cutCands p cs ↔ x ∈ cutCands p full := by
    intro x
    unfold cutCands
    simp only [List.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨ha.2.1 x h1, h2⟩, fun ⟨h1, h2⟩ => ⟨ha.2.2.2 x h1 h2, h2⟩⟩
  have hw : ∀ x, IsWinner seen (cutCands p cs) x ↔ IsWinner seen (cutCands p full) x := by
    intro x
    simp only [IsWinner, hm]
  have dcs : Distinct (cutCands p cs) := ha.1.sublist List.filter_sublist
  have dfull : Distinct (cutCands p full) := hfull.sublist List.filter_sublist
  unfold nextLevel
  apply sorted_mem_unique
    ((dcs.sublist (winners_sublist _ _)).perm (sortCands_perm _).symm)
    ((dfull.sublist (winners_sublist _ _)).perm (sortCands_perm _).symm)
    (pairwise_sortCands _) (pairwise_sortCands _)
  intro a
  rw [(sortCands_perm _).mem_iff, (sortCands_perm _).mem_iff, mem_winners, mem_winners, hm, hw]

theorem runP_eq_oneWorker (F : Failures σ) (succ : σ → List σ)
    (arr : Nat → List σ → List (Cand σ) → List (Cand σ))
    (hnone : ∀ n seen lv, errPlace F seen lv (levelCands succ lv) = none →
      List.Perm (levelCands succ lv) (arr n seen (levelCands succ lv)))
    (hsome : ∀ n seen lv p, errPlace F seen lv (levelCands succ lv) = some p →
      PartialArrival p (levelCands succ lv) (arr n seen (levelCands succ lv))) :
    ∀ (fuel n : Nat) (seen lv : List σ) (tr : Nat),
      runP F succ arr fuel n seen lv tr = oneWorker F succ fuel n seen lv tr
  | 0, _, _, _, _ => by simp [runP, oneWorker, runE]
  | fuel + 1, n, seen, lv, tr => by
    have hd := levelCands_distinct succ lv
    unfold oneWorker
    cases hp : errPlace F seen lv (levelCands succ lv) with
    | none =>
      have hperm := hnone n seen lv hp
      have h1 : errPlace F seen lv (arr n seen (levelCands succ lv)) = none := by
        rw [← errPlace_perm F seen lv hperm hd]; exact hp
      have h2 : nextLevel seen (arr n seen (levelCands succ lv)) =
          nextLevel seen (levelCands succ lv) := (nextLevel_perm hperm hd).symm
      simp only [runP, runE, h1, hp, h2]
      split
      · rfl
      · have ih := runP_eq_oneWorker F succ arr hnone hsome fuel (n + 1)
        unfold oneWorker at ih
        rw [ih]
    | some p =>
      have ha := hsome n seen lv p hp
      have h1 := errPlace_partial F hp ha
      have h2 := cut_partial (seen := seen) hd ha
      simp only [runP, runE, h1, hp, h2]

theorem runE_eq_runP (F : Failures σ) (succ : σ → List σ)
    (arr : Nat → List (Cand σ) → List (Cand σ)) :
    ∀ (fuel n : Nat) (seen lv : List σ) (tr : Nat),
      runE F succ arr fuel n seen lv tr = runP F succ (fun n _ cs => arr n cs) fuel n seen lv tr
  | 0, _, _, _, _ => by simp [runE, runP]
  | fuel + 1, n, seen, lv, tr => by
    simp only [runE, runP]
    split
    · rfl
    · split
      · rfl
      · rw [runE_eq_runP F succ arr fuel (n + 1)]

theorem permutation_is_partialArrival (F : Failures σ) {seen lv : List σ} {full cs : List (Cand σ)}
    {p : Cand σ × Fail} (hp : errPlace F seen lv full = some p) (h : List.Perm full cs)
    (hd : Distinct full) : PartialArrival p full cs :=
  ⟨hd.perm h, fun _ hc => h.symm.mem_iff.mp hc, h.mem_iff.mp (errPlace_mem hp),
    fun _ hc _ => h.mem_iff.mp hc⟩

theorem runE_eq_oneWorker (F : Failures σ) (succ : σ → List σ)
    (arr : Nat → List (Cand σ) → List (Cand σ)) (harr : ∀ n cs, List.Perm cs (arr n cs)) :
    ∀ (fuel n : Nat) (seen lv : List σ) (tr : Nat),
      runE F succ arr fuel n seen lv tr = oneWorker F succ fuel n seen lv tr := by
  intro fuel n seen lv tr
  rw [runE_eq_runP]
  exact runP_eq_oneWorker F succ _ (fun n _ lv _ => harr n (levelCands succ lv))
    (fun n _ lv _ hp => permutation_is_partialArrival F hp (harr n _) (levelCands_distinct succ lv))
    fuel n seen lv tr

theorem runE_schedule_free (F : Failures σ) (succ : σ → List σ)
    (arr1 arr2 : Nat → List (Cand σ) → List (Cand σ))
    (h1 : ∀ n cs, List.Perm cs (arr1 n cs)) (h2 : ∀ n cs, List.Perm cs (arr2 n cs))
    (fuel n : Nat) (seen lv : List σ) (tr : Nat) :
    runE F succ arr1 fuel n seen lv tr = runE F succ arr2 fuel n seen lv tr := by
  rw [runE_eq_oneWorker F succ arr1 h1, runE_eq_oneWorker F succ arr2 h2]

theorem keptRecords_schedule_free (F : Failures σ) (succ : σ → List σ) (bad : σ → Bool)
    (arr : Nat → List (Cand σ) → List (Cand σ)) (harr : ∀ n cs, List.Perm cs (arr n cs))
    (fuel n : Nat) (seen lv : List σ) (tr : Nat) :
    keptRecords bad (runE F succ arr fuel n seen lv tr) =
      keptRecords bad (oneWorker F succ fuel n seen lv tr) := by
  rw [runE_eq_oneWorker F succ arr harr]

theorem winner_before_place_in_cut {seen : List σ} {cs : List (Cand σ)} {p : Cand σ × Fail}
    {c : Cand σ} (hc : c ∈ cs) (hw : IsWinner seen cs c) (hb : keyLt c.key p.1.key = true) :
    c ∈ nextLevel seen (cutCands p cs) := by
  have hin : c ∈ cutCands p cs := by
    unfold cutCands
    exact List.mem_filter.mpr ⟨hc, by simp [beforePlace, hb]⟩
  have hw' : IsWinner seen (cutCands p cs) c :=
    ⟨hw.1, fun d hd hst => hw.2 d (List.mem_filter.mp hd).1 hst⟩
  unfold nextLevel
  exact (sortCands_perm _).symm.mem_iff.mp (mem_winners.mpr ⟨hin, hw'⟩)

theorem violation_before_error_kept (F : Failures σ) (succ : σ → List σ) (bad : σ → Bool)
    (arr : Nat → List (Cand σ) → List (Cand σ)) (harr : ∀ n cs, List.Perm cs (arr n cs))
    (fuel n : Nat) (seen lv : List σ) (tr : Nat) (p : Cand σ × Fail) (c : Cand σ)
    (hplace : errPlace F seen lv (levelCands succ lv) = some p)
    (hc : c ∈ levelCands succ lv) (hw : IsWinner seen (levelCands succ lv) c)
    (hb : keyLt c.key p.1.key = true) (hbad : bad c.st = true) :
    c ∈ keptRecords bad (runE F succ arr (fuel + 1) n seen lv tr) := by
  rw [runE_eq_oneWorker F succ arr harr]
  unfold oneWorker keptRecords
  simp only [runE, hplace, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact List.mem_filter.mpr ⟨winner_before_place_in_cut hc hw hb, hbad⟩

theorem violation_before_error_kept_cut (F : Failures σ) (succ : σ → List σ) (bad : σ → Bool)
    (arr : Nat → List σ → List (Cand σ) → List (Cand σ))
    (hnone : ∀ n seen lv, errPlace F seen lv (levelCands succ lv) = none →
      List.Perm (levelCands succ lv) (arr n seen (levelCands succ lv)))
    (hsome : ∀ n seen lv p, errPlace F seen lv (levelCands succ lv) = some p →
      PartialArrival p (levelCands succ lv) (arr n seen (levelCands succ lv)))
    (fuel n : Nat) (seen lv : List σ) (tr : Nat) (p : Cand σ × Fail) (c : Cand σ)
    (hplace : errPlace F seen lv (levelCands succ lv) = some p)
    (hc : c ∈ levelCands succ lv) (hw : IsWinner seen (levelCands succ lv) c)
    (hb : keyLt c.key p.1.key = true) (hbad : bad c.st = true) :
    c ∈ keptRecords bad (runP F succ arr (fuel + 1) n seen lv tr) := by
  rw [runP_eq_oneWorker F succ arr hnone hsome]
  exact violation_before_error_kept F succ bad (fun _ cs => cs) (fun _ _ => List.Perm.refl _)
    fuel n seen lv tr p c hplace hc hw hb hbad

theorem cut_only_before_place {seen : List σ} {cs : List (Cand σ)} {p : Cand σ × Fail}
    {c : Cand σ} (h : c ∈ nextLevel seen (cutCands p cs)) : beforePlace p c = true := by
  unfold nextLevel at h
  have hin := (mem_winners.mp ((sortCands_perm _).mem_iff.mp h)).1
  unfold cutCands at hin
  exact (List.mem_filter.mp hin).2

def noFailures : Failures σ := ⟨fun _ _ => false, fun _ => false⟩

theorem errPlace_noFailures (seen lv : List σ) (cs : List (Cand σ)) :
    errPlace (noFailures (σ := σ)) seen lv cs = none := by
  have hf : failing (noFailures (σ := σ)) seen lv cs = [] := by
    unfold failing
    have : cs.filter (fun c => (failOf (noFailures (σ := σ)) seen lv cs c).isSome) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c _
      simp [failOf, noFailures]
    rw [this]
    simp [sortCands]
  unfold errPlace
  rw [hf]

theorem runE_noFailures (succ : σ → List σ) (arr : Nat → List (Cand σ) → List (Cand σ)) :
    ∀ (fuel n : Nat) (seen lv : List σ) (dead : Bool) (tr : Nat),
      (runE noFailures succ arr fuel n seen lv tr).1 = (parRun succ arr false fuel n seen lv dead tr).1 ∧
      (runE noFailures succ arr fuel n seen lv tr).2.1 =
        (parRun succ arr false fuel n seen lv dead tr).2.1
  | 0, _, _, _, _, _ => by simp [runE, parRun]
  | fuel + 1, n, seen, lv, dead, tr => by
    simp only [runE, parRun, errPlace_noFailures, Bool.false_and]
    split
    · exact ⟨rfl, rfl⟩
    · have ih := runE_noFailures succ arr fuel (n + 1)
        ((nextLevel seen (arr n (levelCands succ lv))).map Cand.st ++ seen)
        ((nextLevel seen (arr n (levelCands succ lv))).map Cand.st) (dead || hasDeadlock succ lv)
        (tr + deg succ lv)
      exact ⟨by simp [ih.1], ih.2⟩

def initOne (F : Failures σ) : List σ → List σ × Option σ
  | [] => ([], none)
  | s :: rest => if F.check s then ([], some s) else (s :: (initOne F rest).1, (initOne F rest).2)

def initJoin : List (List σ × Option σ) → List σ × Option σ
  | [] => ([], none)
  | (p, some f) :: _ => (p, some f)
  | (p, none) :: rest => (p ++ (initJoin rest).1, (initJoin rest).2)

inductive InitAgrees (F : Failures σ) : List (List σ) → List (List σ × Option σ) → Prop
  | nil : InitAgrees F [] []
  | fail {c : List σ} {cs : List (List σ)} {p : List σ} {f : σ} {rs : List (List σ × Option σ)} :
      initOne F c = (p, some f) → InitAgrees F (c :: cs) ((p, some f) :: rs)
  | pass {c : List σ} {cs : List (List σ)} {p : List σ} {rs : List (List σ × Option σ)} :
      initOne F c = (p, none) → InitAgrees F cs rs → InitAgrees F (c :: cs) ((p, none) :: rs)

theorem initOne_append (F : Failures σ) (a b : List σ) :
    initOne F (a ++ b) =
      match initOne F a with
      | (p, some f) => (p, some f)
      | (p, none) => (p ++ (initOne F b).1, (initOne F b).2) := by
  induction a with
  | nil => simp [initOne]
  | cons s a ih =>
    by_cases hs : F.check s = true
    · simp [initOne, hs]
    · rcases ha : initOne F a with ⟨p, _ | f⟩ <;> simp_all [initOne]

theorem initJoin_eq (F : Failures σ) :
    ∀ {cs : List (List σ)} {rs : List (List σ × Option σ)}, InitAgrees F cs rs →
      initJoin rs = initOne F cs.flatten
  | _, _, .nil => by simp [initJoin, initOne]
  | _, _, .fail h => by simp [initJoin, List.flatten_cons, initOne_append, h]
  | _, _, .pass h hr => by
    rw [List.flatten_cons, initOne_append, h, initJoin, initJoin_eq F hr]

theorem initOne_prefix (F : Failures σ) :
    ∀ l : List σ, (initOne F l).1 <+: l ∧ ∀ s ∈ (initOne F l).1, F.check s = false
  | [] => by simp [initOne]
  | s :: rest => by
    by_cases hs : F.check s = true
    · simp [initOne, hs]
    · have ih := initOne_prefix F rest
      simp only [initOne, hs, if_false, Bool.false_eq_true]
      refine ⟨List.cons_prefix_cons.mpr ⟨rfl, ih.1⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hs
      · exact ih.2 x hx

theorem initOne_failure (F : Failures σ) :
    ∀ (l : List σ) (f : σ), (initOne F l).2 = some f →
      F.check f = true ∧ (initOne F l).1 ++ [f] <+: l
  | [], _, h => by simp [initOne] at h
  | s :: rest, f, h => by
    by_cases hs : F.check s = true
    · simp only [initOne, hs, if_true, Option.some.injEq] at h
      subst h
      simp [initOne, hs]
    · simp only [initOne, hs, if_false, Bool.false_eq_true] at h ⊢
      have ih := initOne_failure F rest f h
      exact ⟨ih.1, List.cons_prefix_cons.mpr ⟨rfl, ih.2⟩⟩

theorem initJoin_initDet (F : Failures σ) (κ : σ → Nat) (xs : List σ) {cs : List (List σ)}
    {rs : List (List σ × Option σ)} (hsplit : cs.flatten = initDet κ xs) (h : InitAgrees F cs rs) :
    initJoin rs = initOne F (initDet κ xs) := by
  rw [initJoin_eq F h, hsplit]

#print axioms failOf_perm
#print axioms failing_perm
#print axioms errPlace_perm
#print axioms cutCands_level_perm
#print axioms errPlace_partial
#print axioms cut_partial
#print axioms runP_eq_oneWorker
#print axioms runE_eq_runP
#print axioms runE_eq_oneWorker
#print axioms runE_schedule_free
#print axioms keptRecords_schedule_free
#print axioms winner_before_place_in_cut
#print axioms violation_before_error_kept
#print axioms violation_before_error_kept_cut
#print axioms cut_only_before_place
#print axioms errPlace_noFailures
#print axioms runE_noFailures
#print axioms initOne_append
#print axioms initJoin_eq
#print axioms initOne_prefix
#print axioms initOne_failure
#print axioms initJoin_initDet

end Talia.Search.DiscoveryOrder
