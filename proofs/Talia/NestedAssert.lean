import Talia.AssertDomain
import Talia.Frame

namespace Talia

section Nested

variable {α β S K Act J E : Type}

theorem assertMapped_comp (M : Sys α) (outer : α → β) (inner : β → S) (c : Cell Act K S) (go : Act)
    (a : Action K S) :
    assertMapped M (inner ∘ outer) (c.calls go) a ↔
      ∀ x y k, M.Reach x → M.step x y → c.takes (inner (outer x)) go k →
        a.fits k (inner (outer x)) (inner (outer y)) → a.cond k (inner (outer x)) :=
  Iff.rfl

theorem framed_comp (M : Sys α) (outer : α → β) (inner : β → S) (P : S → S → Prop) :
    StepJob M (framed (inner ∘ outer) P) ↔
      ∀ x y, M.Reach x → M.step x y → inner (outer x) ≠ inner (outer y) →
        P (inner (outer x)) (inner (outer y)) :=
  framed_iff M (inner ∘ outer) P

def assertThroughMiddle (M : Sys α) (outer : α → β) (mid : Sys β) (inner : β → S) (c : Cell Act K S)
    (go : Act) (a : Action K S) : Prop :=
  ∀ x y k, M.Reach x → M.step x y → mid.step (outer x) (outer y) → c.takes (inner (outer x)) go k →
    a.fits k (inner (outer x)) (inner (outer y)) → a.cond k (inner (outer x))

theorem comp_gives_through_middle {M : Sys α} {outer : α → β} {mid : Sys β} {inner : β → S}
    {c : Cell Act K S} {go : Act} {a : Action K S} (h : assertMapped M (inner ∘ outer) (c.calls go) a) :
    assertThroughMiddle M outer mid inner c go a :=
  fun x y k hx hs _ hc hf => h x y k hx hs hc hf

def oneTwo : Cell Unit Nat Nat := ⟨fun n => n = 0, fun _ k => narrowGo.fits k, fun _ _ k => k = 2⟩

theorem nested_reads_no_middle_step :
    let mid : Sys Nat := ⟨fun n => n = 0, fun _ _ => False⟩
    ¬ RefinesObs narrowModel mid id ∧ assertThroughMiddle narrowModel id mid id oneTwo () narrowGo ∧
      ¬ assertMapped narrowModel (id ∘ id) (oneTwo.calls ()) narrowGo := by
  intro mid
  have h0 : narrowModel.Reach 0 := Sys.Reach.init rfl
  have st : narrowModel.step 0 1 := ⟨rfl, rfl⟩
  refine ⟨fun h => ?_, fun _ _ _ _ _ no => no.elim, fun h => h 0 1 2 h0 st rfl ⟨rfl, rfl⟩ rfl⟩
  rcases h.2 0 1 h0 st with e | f
  · exact Nat.noConfusion e
  · exact f

def Action.at (a : Action K S) (j : J) : Action K ((J → S) × E) :=
  ⟨fun k x => a.before k (at_ j x), fun k x => a.cond k (at_ j x),
    fun k x y => a.rest k (at_ j x) (at_ j y) ∧ (∀ i, i ≠ j → y.1 i = x.1 i) ∧ y.2 = x.2⟩

def Action.atIndex (a : Action K S) : Action (J × K) ((J → S) × E) :=
  ⟨fun jk x => (a.at jk.1).before jk.2 x, fun jk x => (a.at jk.1).cond jk.2 x,
    fun jk x y => (a.at jk.1).rest jk.2 x y⟩

theorem at_fits_free_step [DecidableEq J] (a : Action K S) (j : J) (init : S → Prop) (entry : Sys E)
    {k : K} {x y : (J → S) × E} (h : (a.at j).fits k x y) :
    (free ⟨init, fun s t => ∃ k, a.fits k s t⟩ entry).step x y :=
  Or.inl ⟨j, ⟨k, h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩

theorem at_rest_changed (a : Action K S) (j : J) {k : K} {x y : (J → S) × E}
    (changed : (∃ i, i ≠ j ∧ y.1 i ≠ x.1 i) ∨ y.2 ≠ x.2) : ¬ (a.at j).fits k x y := by
  rintro ⟨_, _, others, same⟩
  rcases changed with ⟨i, hi, ne⟩ | ne
  · exact ne (others i hi)
  · exact ne same

theorem assertMapped_at (M : Sys α) (m : α → (J → S) × E) (c : Cell Act K ((J → S) × E)) (dgo : Act)
    (a : Action K S) (j : J) :
    assertMapped M m (c.calls dgo) (a.at j) ↔
      ∀ x y k, M.Reach x → M.step x y → c.takes (m x) dgo k → a.fits k ((m x).1 j) ((m y).1 j) →
        (∀ i, i ≠ j → (m y).1 i = (m x).1 i) → (m y).2 = (m x).2 → a.cond k ((m x).1 j) :=
  ⟨fun h x y k hx hs hc hf ho he => h x y k hx hs hc ⟨hf.1, hf.2, ho, he⟩,
    fun h x y k hx hs hc hf => h x y k hx hs hc ⟨hf.1, hf.2.1⟩ hf.2.2.1 hf.2.2.2⟩

theorem assertMapped_atIndex_iff (M : Sys α) (m : α → (J → S) × E) (c : Cell Act (J × K) ((J → S) × E))
    (dgo : Act) (a : Action K S) :
    assertMapped M m (c.calls dgo) a.atIndex ↔
      ∀ j, assertMapped M m (fun s k => c.takes s dgo (j, k)) (a.at j) :=
  ⟨fun h j x y k hx hs hc hf => h x y (j, k) hx hs hc hf,
    fun h x y jk hx hs hc hf => h jk.1 x y jk.2 hx hs hc hf⟩

theorem csAssert_atIndex_iff {D F : Type} (M : Sys ((D → (J → S) × E) × F))
    (c : Cell Act (J × K) ((J → S) × E)) (dgo : Act) (a : Action K S) :
    csAssert M (c.calls dgo) a.atIndex ↔
      ∀ i j, assertMapped M (at_ i) (fun s k => c.takes s dgo (j, k)) (a.at j) :=
  forall_congr' fun i => assertMapped_atIndex_iff M (at_ i) c dgo a

end Nested

end Talia
