import Talia.Scope

/-!
# A name of a loaded file and a built-in: no silent change, no silent ignore

`Scope.lean` has the rule of non-interference.
This file states two more properties and decides each option.

- `NoSilentChange`: when a file that `f` loads GAINS a declaration, a bare call of `f` that
  had a meaning keeps that meaning or becomes an error. It never runs another declaration in
  silence.
- `NoSilentIgnore`: when `f` loads `g` with `use g *` and `g` declares a name of a built-in,
  a bare call of that name in `f` never runs the built-in in silence.
- `BodyIndependent`: the validity of a file does not depend on the bare calls
  inside the bodies of other files.

The model (`Uses`) adds the named import `use g { max }` to `Files`. Two loaded files that
bring the same name are an error (`pickOne`), as in the code; `Scope.lean` takes one of them.
"Ambiguous" is the result `Res.error`.

The options (named as in `Scope.lean`). For a name that a loaded file and a built-in both have
(`clash`): A is today's rule (own names, loaded names, built-ins); B puts the built-in before a
loaded name; C2 brings no name of a built-in through `use g *` and makes a bare call of it the error
"ambiguous"; C1 refuses the file at its `use g *` line when `g` declares a name of a built-in. For a
call of a built-in in the body of a loaded file (`body`): A is today's rule; B is an error at the
cell's call or at the entry's declaration.

Results: clash-A breaks `NoSilentChange` (`useA_silent_change`) and keeps `NoSilentIgnore`.
clash-B keeps `NoSilentChange` (`useB_no_silent_change`) and breaks `NoSilentIgnore`
(`useB_silent_ignore`). clash-C2 keeps both and non-interference (`useC2_no_silent_change`,
`useC2_no_silent_ignore`, `useC2_ni`). clash-C1 refuses a file that never calls `max`; C2 does
not (`c1_breaks_noncaller`). body-A keeps `BodyIndependent` (`d6A_body_independent`); body-B at
the entry breaks it (`d6B_body_dependent`).
-/

set_option linter.unusedSectionVars false

namespace Talia

open Classical

section Stable

variable {F N : Type}

/-- The files of a model with the two forms of `use`: `star f g` is `use g *` in `f`,
`named f g n` is `use g { n }` in `f`. -/
structure Uses (F N : Type) where
  decl : F → N → Prop
  star : F → F → Prop
  named : F → F → N → Prop
  calls : F → N → Prop

/-- The one loaded file that brings the name; two of them, or none, are an error. -/
noncomputable def pickOne (cand : F → Prop) : Res F :=
  if h : ∃ g, cand g ∧ ∀ g', cand g' → g' = g then .loaded (Classical.choose h) else .error

/-- `pickOne` with one candidate. -/
theorem pickOne_pos {cand : F → Prop} (h : ∃ g, cand g ∧ ∀ g', cand g' → g' = g) :
    pickOne cand = .loaded (Classical.choose h) := dif_pos h

/-- `pickOne` without exactly one candidate. -/
theorem pickOne_neg {cand : F → Prop} (h : ¬ ∃ g, cand g ∧ ∀ g', cand g' → g' = g) :
    pickOne cand = .error := dif_neg h

/-- `pickOne` never gives the built-in. -/
theorem pickOne_ne_builtin (cand : F → Prop) : pickOne cand ≠ .builtin := by
  intro e
  by_cases h : ∃ g, cand g ∧ ∀ g', cand g' → g' = g
  · rw [pickOne_pos h] at e
    exact Res.noConfusion e
  · rw [pickOne_neg h] at e
    exact Res.noConfusion e

/-- With more candidates, the picked file stays or the result becomes an error. -/
theorem pickOne_mono {cand cand' : F → Prop} (hsub : ∀ g, cand g → cand' g)
    (hne : pickOne cand ≠ .error) : pickOne cand' = pickOne cand ∨ pickOne cand' = .error := by
  by_cases h' : ∃ g, cand' g ∧ ∀ g', cand' g' → g' = g
  · by_cases h : ∃ g, cand g ∧ ∀ g', cand g' → g' = g
    · left
      have e : Classical.choose h' = Classical.choose h :=
        ((Classical.choose_spec h').2 _ (hsub _ (Classical.choose_spec h).1)).symm
      rw [pickOne_pos h', pickOne_pos h, e]
    · exact absurd (pickOne_neg h) hne
  · exact Or.inr (pickOne_neg h')

/-- `g` brings `n` to `f` through `use g *`. -/
def starCand (p : Uses F N) (f : F) (n : N) (g : F) : Prop := p.star f g ∧ p.decl g n

/-- `g` brings `n` to `f` through `use g { n }`. -/
def namedCand (p : Uses F N) (f : F) (n : N) (g : F) : Prop := p.named f g n ∧ p.decl g n

/-- `g` brings `n` to `f` through either form. -/
def anyCand (p : Uses F N) (f : F) (n : N) (g : F) : Prop := starCand p f n g ∨ namedCand p f n g

/-- clash-A on its inputs: own name, then a loaded name, then a built-in. -/
noncomputable def ruleA (own : Prop) (cand : F → Prop) (bi : Prop) : Res F :=
  if own then .own else if ∃ g, cand g then pickOne cand else if bi then .builtin else .error

/-- clash-B on its inputs: own name, then a built-in, then a loaded name. -/
noncomputable def ruleB (own : Prop) (cand : F → Prop) (bi : Prop) : Res F :=
  if own then .own else if bi then .builtin else pickOne cand

/-- clash-C2 on its inputs: own name; then a name that the user named in `use g { n }`; then,
for a name of a built-in, an error "ambiguous" when a `use g *` file declares it, else the
built-in; then a name of a `use g *` file. -/
noncomputable def ruleC2 (own : Prop) (nc : F → Prop) (bi : Prop) (sc : F → Prop) : Res F :=
  if own then .own else if ∃ g, nc g then pickOne nc
  else if bi then (if ∃ g, sc g then .error else .builtin) else pickOne sc

/-- clash-A, today's rule: `use cell *` brings `max`, and the bare call runs the cell's `fn`. -/
noncomputable def useA (bi : N → Prop) (p : Uses F N) (f : F) (n : N) : Res F :=
  ruleA (p.decl f n) (anyCand p f n) (bi n)

/-- clash-B: the built-in wins; `cell.max` stays available, qualified. -/
noncomputable def useB (bi : N → Prop) (p : Uses F N) (f : F) (n : N) : Res F :=
  ruleB (p.decl f n) (anyCand p f n) (bi n)

/-- clash-C2: `use cell *` brings no name of a built-in; a bare call of such a name is the
error "ambiguous"; `use cell { max }` brings it. -/
noncomputable def useC2 (bi : N → Prop) (p : Uses F N) (f : F) (n : N) : Res F :=
  ruleC2 (p.decl f n) (namedCand p f n) (bi n) (starCand p f n)

/-- clash-C1: the file `f` is refused at its `use g *` line when `g` declares a name of a
built-in. -/
def refusedC1 (bi : N → Prop) (p : Uses F N) (f : F) : Prop :=
  ∃ g n, p.star f g ∧ p.decl g n ∧ bi n

/-- clash-C1 as a result of each call: an error in a refused file, else today's rule. -/
noncomputable def useC1 (bi : N → Prop) (p : Uses F N) (f : F) (n : N) : Res F :=
  if refusedC1 bi p f then .error else useA bi p f n

/-- ASSUMPTION of `NoSilentChange`, the change: the files that `f` loads gain declarations.
`f` keeps its own declarations and every `use` line stays. `namedOk`: each `use g { n }` of
`f` names a declaration that `g` has (the code refuses the line otherwise). -/
structure Gains (p q : Uses F N) (f : F) : Prop where
  more : ∀ g n, p.decl g n → q.decl g n
  own : q.decl f = p.decl f
  star : q.star = p.star
  named : q.named = p.named
  namedOk : ∀ g n, p.named f g n → p.decl g n

/-- THE PROPERTY no silent change: when the files that `f` loads gain declarations, a bare
call of `f` that had a meaning keeps it or becomes an error. -/
def NoSilentChange (res : Uses F N → F → N → Res F) : Prop :=
  ∀ p q f n, Gains p q f → res p f n ≠ .error → res q f n = res p f n ∨ res q f n = .error

/-- THE PROPERTY no silent ignore: when `f` has `use g *` and `g` declares a name of a
built-in, a bare call of that name in `f` does not run the built-in. -/
def NoSilentIgnore (bi : N → Prop) (res : Uses F N → F → N → Res F) : Prop :=
  ∀ p f g n, p.star f g → p.decl g n → bi n → res p f n ≠ .builtin

/-- Two models agree on `f` and on the files that `f` names in a `use` line. Agreement on
every file that `f` loads through loads (`AgreeOn` of `Scope.lean`) gives it. -/
structure AgreeNear (p q : Uses F N) (f : F) : Prop where
  decl : p.decl f = q.decl f
  star : p.star f = q.star f
  named : p.named f = q.named f
  near : ∀ g, (p.star f g ∨ ∃ n, p.named f g n) → p.decl g = q.decl g

/-! ### The rules on their inputs -/

theorem ruleA_cand {own : Prop} {cand : F → Prop} {bi : Prop} (h1 : ¬ own)
    (h2 : ∃ g, cand g) : ruleA own cand bi = pickOne cand := by
  unfold ruleA
  rw [if_neg h1, if_pos h2]

theorem ruleA_bi {own : Prop} {cand : F → Prop} {bi : Prop} (h1 : ¬ own)
    (h2 : ¬ ∃ g, cand g) (h3 : bi) : ruleA own cand bi = .builtin := by
  unfold ruleA
  rw [if_neg h1, if_neg h2, if_pos h3]

theorem ruleB_own {own : Prop} {cand : F → Prop} {bi : Prop} (h1 : own) :
    ruleB own cand bi = .own := if_pos h1

theorem ruleB_bi {own : Prop} {cand : F → Prop} {bi : Prop} (h1 : ¬ own) (h2 : bi) :
    ruleB own cand bi = .builtin := by
  unfold ruleB
  rw [if_neg h1, if_pos h2]

theorem ruleB_cand {own : Prop} {cand : F → Prop} {bi : Prop} (h1 : ¬ own) (h2 : ¬ bi) :
    ruleB own cand bi = pickOne cand := by
  unfold ruleB
  rw [if_neg h1, if_neg h2]

theorem ruleC2_own {own : Prop} {nc : F → Prop} {bi : Prop} {sc : F → Prop} (h1 : own) :
    ruleC2 own nc bi sc = .own := if_pos h1

theorem ruleC2_named {own : Prop} {nc : F → Prop} {bi : Prop} {sc : F → Prop} (h1 : ¬ own)
    (h2 : ∃ g, nc g) : ruleC2 own nc bi sc = pickOne nc := by
  unfold ruleC2
  rw [if_neg h1, if_pos h2]

theorem ruleC2_amb {own : Prop} {nc : F → Prop} {bi : Prop} {sc : F → Prop} (h1 : ¬ own)
    (h2 : ¬ ∃ g, nc g) (h3 : bi) (h4 : ∃ g, sc g) : ruleC2 own nc bi sc = .error := by
  unfold ruleC2
  rw [if_neg h1, if_neg h2, if_pos h3, if_pos h4]

theorem ruleC2_bi {own : Prop} {nc : F → Prop} {bi : Prop} {sc : F → Prop} (h1 : ¬ own)
    (h2 : ¬ ∃ g, nc g) (h3 : bi) (h4 : ¬ ∃ g, sc g) : ruleC2 own nc bi sc = .builtin := by
  unfold ruleC2
  rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4]

theorem ruleC2_star {own : Prop} {nc : F → Prop} {bi : Prop} {sc : F → Prop} (h1 : ¬ own)
    (h2 : ¬ ∃ g, nc g) (h3 : ¬ bi) : ruleC2 own nc bi sc = pickOne sc := by
  unfold ruleC2
  rw [if_neg h1, if_neg h2, if_neg h3]

/-- clash-B with more candidates: the result stays or becomes an error. -/
theorem ruleB_mono {own own' : Prop} {cand cand' : F → Prop} {bi : Prop} (ho : own' = own)
    (hsub : ∀ g, cand g → cand' g) (hne : ruleB own cand bi ≠ .error) :
    ruleB own' cand' bi = ruleB own cand bi ∨ ruleB own' cand' bi = .error := by
  subst ho
  by_cases h1 : own'
  · left
    rw [ruleB_own (cand := cand') h1, ruleB_own (cand := cand) h1]
  · by_cases h2 : bi
    · left
      rw [ruleB_bi (cand := cand') h1 h2, ruleB_bi (cand := cand) h1 h2]
    · rw [ruleB_cand (cand := cand) h1 h2] at hne
      rw [ruleB_cand (cand := cand') h1 h2, ruleB_cand (cand := cand) h1 h2]
      exact pickOne_mono hsub hne

/-- clash-C2 with more `use g *` candidates: the result stays or becomes an error. -/
theorem ruleC2_mono {own own' : Prop} {nc nc' : F → Prop} {bi : Prop} {sc sc' : F → Prop}
    (ho : own' = own) (hn : nc' = nc) (hsub : ∀ g, sc g → sc' g)
    (hne : ruleC2 own nc bi sc ≠ .error) :
    ruleC2 own' nc' bi sc' = ruleC2 own nc bi sc ∨ ruleC2 own' nc' bi sc' = .error := by
  subst ho
  subst hn
  by_cases h1 : own'
  · left
    rw [ruleC2_own (sc := sc') h1, ruleC2_own (sc := sc) h1]
  · by_cases h2 : ∃ g, nc' g
    · left
      rw [ruleC2_named (sc := sc') h1 h2, ruleC2_named (sc := sc) h1 h2]
    · by_cases h3 : bi
      · by_cases h4 : ∃ g, sc' g
        · exact Or.inr (ruleC2_amb h1 h2 h3 h4)
        · left
          have h4' : ¬ ∃ g, sc g := fun ⟨g, hg⟩ => h4 ⟨g, hsub g hg⟩
          rw [ruleC2_bi h1 h2 h3 h4, ruleC2_bi h1 h2 h3 h4']
      · rw [ruleC2_star (sc := sc) h1 h2 h3] at hne
        rw [ruleC2_star (sc := sc') h1 h2 h3, ruleC2_star (sc := sc) h1 h2 h3]
        exact pickOne_mono hsub hne

/-! ### What a gain of declarations does to the candidates -/

theorem gains_star {p q : Uses F N} {f : F} (G : Gains p q f) (n : N) (g : F)
    (h : starCand p f n g) : starCand q f n g :=
  ⟨by rw [G.star]; exact h.1, G.more _ _ h.2⟩

theorem gains_named {p q : Uses F N} {f : F} (G : Gains p q f) (n : N) :
    namedCand q f n = namedCand p f n := by
  funext g
  apply propext
  constructor
  · intro h
    have h1 : p.named f g n := by rw [← G.named]; exact h.1
    exact ⟨h1, G.namedOk g n h1⟩
  · intro h
    exact ⟨by rw [G.named]; exact h.1, G.more _ _ h.2⟩

theorem gains_any {p q : Uses F N} {f : F} (G : Gains p q f) (n : N) (g : F)
    (h : anyCand p f n g) : anyCand q f n g := by
  rcases h with h | h
  · exact Or.inl (gains_star G n g h)
  · exact Or.inr (by rw [gains_named G n]; exact h)

/-! ### The options clash-A, clash-B and clash-C -/

/-- clash-B keeps `NoSilentChange`: the built-in wins before and after, and another name stays
or becomes an error. -/
theorem useB_no_silent_change (bi : N → Prop) : NoSilentChange (F := F) (useB bi) := by
  intro p q f n G hne
  exact ruleB_mono (congrFun G.own n) (gains_any G n) hne

/-- clash-C2 keeps `NoSilentChange`: a library that gains `fn max` turns a bare `max` of its
user into the error "ambiguous", never into the library's `fn`. -/
theorem useC2_no_silent_change (bi : N → Prop) : NoSilentChange (F := F) (useC2 bi) := by
  intro p q f n G hne
  exact ruleC2_mono (congrFun G.own n) (gains_named G n) (gains_star G n) hne

/-- clash-A keeps `NoSilentIgnore`: the cell's `fn` runs, or two files clash. -/
theorem useA_no_silent_ignore (bi : N → Prop) : NoSilentIgnore (F := F) bi (useA bi) := by
  intro p f g n hs hd _ e
  have e' : ruleA (p.decl f n) (anyCand p f n) (bi n) = .builtin := e
  by_cases h1 : p.decl f n
  · have h : ruleA (p.decl f n) (anyCand p f n) (bi n) = .own := if_pos h1
    rw [h] at e'
    exact Res.noConfusion e'
  · rw [ruleA_cand h1 ⟨g, Or.inl ⟨hs, hd⟩⟩] at e'
    exact pickOne_ne_builtin _ e'

/-- clash-C2 keeps `NoSilentIgnore`: the bare call is the file's own `fn`, the `fn` that the
user named, or the error "ambiguous". -/
theorem useC2_no_silent_ignore (bi : N → Prop) : NoSilentIgnore (F := F) bi (useC2 bi) := by
  intro p f g n hs hd hb e
  have e' : ruleC2 (p.decl f n) (namedCand p f n) (bi n) (starCand p f n) = .builtin := e
  by_cases h1 : p.decl f n
  · rw [ruleC2_own h1] at e'
    exact Res.noConfusion e'
  · by_cases h2 : ∃ g, namedCand p f n g
    · rw [ruleC2_named h1 h2] at e'
      exact pickOne_ne_builtin _ e'
    · rw [ruleC2_amb h1 h2 hb ⟨g, hs, hd⟩] at e'
      exact Res.noConfusion e'

/-- clash-C1 keeps `NoSilentIgnore`: the file is refused. -/
theorem useC1_no_silent_ignore (bi : N → Prop) : NoSilentIgnore (F := F) bi (useC1 bi) := by
  intro p f g n hs hd hb e
  have h : useC1 bi p f n = .error := if_pos ⟨g, n, hs, hd, hb⟩
  rw [h] at e
  exact Res.noConfusion e

/-- clash-C2 meets non-interference: what a bare call of `f` runs reads only `f` and the files
that `f` names in a `use` line. -/
theorem useC2_ni (bi : N → Prop) (p q : Uses F N) (f : F) (h : AgreeNear p q f) :
    useC2 bi p f = useC2 bi q f := by
  funext n
  have e1 : p.decl f n = q.decl f n := congrFun h.decl n
  have e2 : namedCand p f n = namedCand q f n := by
    funext g
    apply propext
    constructor
    · intro hc
      exact ⟨by rw [← h.named]; exact hc.1, by rw [← h.near g (Or.inr ⟨n, hc.1⟩)]; exact hc.2⟩
    · intro hc
      have h1 : p.named f g n := by rw [h.named]; exact hc.1
      exact ⟨h1, by rw [h.near g (Or.inr ⟨n, h1⟩)]; exact hc.2⟩
  have e3 : starCand p f n = starCand q f n := by
    funext g
    apply propext
    constructor
    · intro hc
      exact ⟨by rw [← h.star]; exact hc.1, by rw [← h.near g (Or.inl hc.1)]; exact hc.2⟩
    · intro hc
      have h1 : p.star f g := by rw [h.star]; exact hc.1
      exact ⟨h1, by rw [h.near g (Or.inl h1)]; exact hc.2⟩
  show ruleC2 (p.decl f n) (namedCand p f n) (bi n) (starCand p f n) =
    ruleC2 (q.decl f n) (namedCand q f n) (bi n) (starCand q f n)
  rw [e1, e2, e3]

end Stable

/-! ### The models of the clash rule

Two files: `true` is the entry `main.tal` with `use cell *`, `false` is `cell.tal`. One
name, `max`, a built-in. The entry calls `max(1, 2)` bare. -/

/-- Before: the cell declares no `max`. -/
def d5Before : Uses Bool Unit :=
  ⟨fun _ _ => False, fun f g => f = true ∧ g = false, fun _ _ _ => False, fun f _ => f = true⟩

/-- After: the cell gained `fn max`. -/
def d5After : Uses Bool Unit :=
  ⟨fun f _ => f = false, fun f g => f = true ∧ g = false, fun _ _ _ => False,
    fun f _ => f = true⟩

/-- After, and the entry does not call `max`. -/
def d5Quiet : Uses Bool Unit :=
  ⟨fun f _ => f = false, fun f g => f = true ∧ g = false, fun _ _ _ => False, fun _ _ => False⟩

/-- The cell gained a declaration. -/
theorem d5_gains : Gains d5Before d5After true :=
  ⟨fun _ _ h => h.elim,
    funext fun _ => propext ⟨fun h => absurd h (by decide : ¬ (true = false)), fun h => h.elim⟩,
    rfl, rfl, fun _ _ h => h.elim⟩

/-- Before, the entry's `max` runs the built-in under clash-A. -/
theorem d5_before_A : useA (fun _ => True) d5Before true () = .builtin := by
  have h1 : ¬ d5Before.decl true () := fun h => h
  have h2 : ¬ ∃ g, anyCand d5Before true () g :=
    fun ⟨_, hg⟩ => Or.elim hg (fun h => h.2) (fun h => h.1)
  exact ruleA_bi h1 h2 trivial

/-- After, the entry's `max` runs the cell's `fn` under clash-A. -/
theorem d5_after_A : ∃ g, useA (fun _ => True) d5After true () = .loaded g := by
  have h1 : ¬ d5After.decl true () := fun h => absurd h (by decide : ¬ (true = false))
  have hu : ∃ g, anyCand d5After true () g ∧ ∀ g', anyCand d5After true () g' → g' = g :=
    ⟨false, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩,
      fun _ hg => Or.elim hg (fun h => h.1.2) (fun h => False.elim h.1)⟩
  have h2 : ∃ g, anyCand d5After true () g := ⟨false, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
  refine ⟨Classical.choose hu, ?_⟩
  show ruleA (d5After.decl true ()) (anyCand d5After true ()) True = _
  rw [ruleA_cand h1 h2, pickOne_pos hu]

/-- clash-A (today) breaks `NoSilentChange`: when `cell.tal` gains `fn max`, the entry's bare
`max(1, 2)` changes from the built-in to the cell's `fn`, with no error. -/
theorem useA_silent_change : ¬ NoSilentChange (F := Bool) (useA (fun _ : Unit => True)) := by
  intro h
  obtain ⟨g, hg⟩ := d5_after_A
  have hne : useA (fun _ : Unit => True) d5Before true () ≠ .error := by
    rw [d5_before_A]
    exact fun e => Res.noConfusion e
  rcases h d5Before d5After true () d5_gains hne with e | e
  · rw [hg, d5_before_A] at e
    exact Res.noConfusion e
  · rw [hg] at e
    exact Res.noConfusion e

/-- clash-B breaks `NoSilentIgnore`: with `use cell *` and the cell's `fn max`, the entry's
bare `max(1, 2)` runs the built-in. -/
theorem useB_silent_ignore :
    ¬ NoSilentIgnore (F := Bool) (fun _ : Unit => True) (useB (fun _ : Unit => True)) := by
  intro h
  have h1 : ¬ d5After.decl true () := fun h => absurd h (by decide : ¬ (true = false))
  have hb : useB (fun _ : Unit => True) d5After true () = .builtin := ruleB_bi h1 trivial
  exact h d5After true false () ⟨rfl, rfl⟩ rfl trivial hb

/-- A file is valid under clash-C1: it is not refused, and no bare call of it is an error. -/
def validC1 {F N : Type} (bi : N → Prop) (p : Uses F N) (f : F) : Prop :=
  ¬ refusedC1 bi p f ∧ ∀ n, p.calls f n → useA bi p f n ≠ .error

/-- A file is valid under clash-C2: no bare call of it is an error. -/
def validC2 {F N : Type} (bi : N → Prop) (p : Uses F N) (f : F) : Prop :=
  ∀ n, p.calls f n → useC2 bi p f n ≠ .error

/-- clash-C2 does not touch a file that calls no name bare. -/
theorem c2_noncaller {F N : Type} (bi : N → Prop) (p : Uses F N) (f : F)
    (h : ∀ n, ¬ p.calls f n) : validC2 bi p f :=
  fun n hc => absurd hc (h n)

/-- clash-C1 breaks a file that does not call `max`: the entry has `use cell *`, the cell
declares `fn max`, and the entry never calls `max`. C1 refuses the entry; C2 accepts it. -/
theorem c1_breaks_noncaller :
    (∀ n, ¬ d5Quiet.calls true n) ∧ ¬ validC1 (fun _ => True) d5Quiet true ∧
      validC2 (fun _ => True) d5Quiet true :=
  ⟨fun _ h => h, fun h => h.1 ⟨false, (), ⟨rfl, rfl⟩, rfl, trivial⟩,
    c2_noncaller _ _ _ (fun _ h => h)⟩

/-! ### The options body-A and body-B -/

section Bodies

variable {F N : Type}

/-- Two models that differ only in the bare calls inside the bodies of files other than
`f`. -/
def SameButBodies (p q : Files F N) (f : F) : Prop :=
  p.decl = q.decl ∧ p.loads = q.loads ∧ p.calls f = q.calls f

/-- THE PROPERTY: the validity of a file does not depend on which names the
other files call inside their own bodies. A library that adds one inner call of `max` does
not break a user that has its own `fn max`. -/
def BodyIndependent (valid : Files F N → F → Prop) : Prop :=
  ∀ p q f, SameButBodies p q f → (valid p f ↔ valid q f)

/-- body-A: a file is valid when no bare call of it is an error. -/
def validA6 (bi : N → Prop) (p : Files F N) (f : F) : Prop :=
  ∀ n, p.calls f n → resolveA bi p f n ≠ .error

/-- body-B at the entry: valid as under body-A, and not refused for a `fn` that hides a built-in
that a loaded file calls. -/
def validB6 (bi : N → Prop) (p : Files F N) (f : F) : Prop :=
  validA6 bi p f ∧ ¬ RefusedB6 bi p f

/-- body-A keeps `BodyIndependent`. -/
theorem d6A_body_independent (bi : N → Prop) : BodyIndependent (F := F) (validA6 bi) := by
  intro p q f ⟨hd, hl, hc⟩
  have e : resolveA bi p f = resolveA bi q f := by
    funext n
    unfold resolveA
    rw [hd, hl]
  show (∀ n, p.calls f n → resolveA bi p f n ≠ .error) ↔
    (∀ n, q.calls f n → resolveA bi q f n ≠ .error)
  rw [hc, e]

end Bodies

/-- The model of the body rule before the cell calls `max`: the entry loads the cell and declares
`fn max`. -/
def d6Quiet : Files Bool Unit :=
  ⟨fun f _ => f = true, fun f g => f = true ∧ g = false, fun _ _ => False⟩

/-- body-B at the entry breaks `BodyIndependent`: the entry has its own `fn max` and loads
the cell. When the cell adds one inner call of `max`, the entry, which did not change,
becomes an error. -/
theorem d6B_body_dependent :
    ¬ BodyIndependent (F := Bool) (validB6 (fun _ : Unit => True)) := by
  intro h
  have hs : SameButBodies d6Model d6Quiet true :=
    ⟨rfl, rfl, funext fun _ =>
      propext ⟨fun h => absurd h (by decide : ¬ (true = false)), fun h => h.elim⟩⟩
  have hq : validB6 (fun _ : Unit => True) d6Quiet true :=
    ⟨fun _ hc => False.elim hc, fun ⟨_, _, _, _, _, _, hc, _⟩ => hc⟩
  exact ((h d6Model d6Quiet true hs).2 hq).2 d6_options.2.1

end Talia
