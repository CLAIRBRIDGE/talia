import Talia.Ref.WalkTerm

/-!
# Stage S2: the check on a temporal property, and its flat property

Limit first. `propS2` covers a temporal property whose body is a term of the stage: bound
names, states, primed names, and for a property of a COPY a test of an action with no
parameter of its own module by name. It does not cover a test with arguments, a test of an
action in a property of the entry, a read of a step invariant by name or a formula of the
owner (K3, K4). For a property of a COPY whose body reads a step it covers the two step shapes
and the three other shapes (there the two sides refuse the property), and it needs
`Term.letHeadC`.

- `propS2`: the check.
- `instProp_state`, `entryProp_state`: the flat property of a property that reads no step.
- `tw_owner`, `entryProp_prime`: the walk of the owner changes no term of the stage.
- `walk_copy`: the walk of the checker has what `tw_reading` needs (`WalkS1`).
- `instProp_prime`: the flat property of a property of a copy that reads primed names, with
  its readings (`WalkOk`).
-/

namespace Talia.Ref

/-! ## The flat property of a temporal property that reads no step -/

/-- The two shapes of a temporal property that read a step. -/
def stepShape : TShape → Bool
  | .alwaysEventually => true
  | .eventuallyAlways => true
  | _ => false

/-- A NAME OF A STEP INVARIANT OF THE OWN TEMPLATE that a temporal property of stage S2 may
read: an invariant of the template whose body is a term of the wider stage (`okX`: states,
bound names, primed names, tests of actions with no parameter of the template by name) that
reads a step (`Term.stepC`): a primed name (kind K1) or a test of an action (`ng { !go }`, `isgo { go }`). -/
def invS (c : Ctx) (oki : Path → String → Bool) (x : String) : Bool :=
  match c.find x with
  | .prop pr =>
    (match pr.kind with
      | .invariant => pr.body.s1 (okX c oki) [] && pr.body.stepC c []
      | _ => false)
  | _ => false

/-- What `invS` says. -/
theorem invS_parts {c : Ctx} {oki : Path → String → Bool} {x : String}
    (h : invS c oki x = true) :
    ∃ pr, c.find x = .prop pr ∧ pr.kind = .invariant ∧ pr.body.s1 (okX c oki) [] = true ∧
      pr.body.stepC c [] = true := by
  cases hf : c.find x with
  | prop pr =>
    cases hk : pr.kind with
    | invariant =>
      simp only [invS, hf, hk, Bool.and_eq_true] at h
      exact ⟨pr, rfl, hk, h.1, h.2⟩
    | _ => simp [invS, hf, hk] at h
  | _ => simp [invS, hf] at h

/-- The body of an alias in a copy: the name of a step invariant of the own template (`invS`),
with no path and no prime. -/
def aliasC (c : Ctx) (oki : Path → String → Bool) : Term → Bool
  | .ref path y primed => path.isEmpty && !primed && invS c oki y
  | _ => false

/-- AN INVARIANT OF THE OWN TEMPLATE THAT READS ANOTHER BY NAME (kind K2, with one
link): its body is exactly the name of a step invariant of `invS` (`upn { up }`). -/
def invS2 (c : Ctx) (oki : Path → String → Bool) (x : String) : Bool :=
  match c.find x with
  | .prop pr =>
    (match pr.kind with
      | .invariant => aliasC c oki pr.body
      | _ => false)
  | _ => false

/-- What `invS2` says. -/
theorem invS2_parts {c : Ctx} {oki : Path → String → Bool} {x : String}
    (h : invS2 c oki x = true) :
    ∃ pr y, c.find x = .prop pr ∧ pr.kind = .invariant ∧ pr.body = .ref [] y false ∧
      invS c oki y = true := by
  cases hf : c.find x with
  | prop pr =>
    cases hk : pr.kind with
    | invariant =>
      cases hb : pr.body with
      | ref path y primed =>
        simp only [invS2, hf, hk, hb, aliasC, Bool.and_eq_true, List.isEmpty_iff,
          Bool.not_eq_true'] at h
        obtain ⟨⟨hp, hpr⟩, hy⟩ := h
        subst hp
        subst hpr
        exact ⟨pr, y, rfl, hk, hb, hy⟩
      | _ => simp [invS2, hf, hk, hb, aliasC] at h
    | _ => simp [invS2, hf, hk] at h
  | _ => simp [invS2, hf] at h

/-- A Boolean literal. -/
def Term.isBoolLit : Term → Bool
  | .bool _ => true
  | _ => false

/-- A SIDE OF `==`, `!=`, `<=>` IN STAGE S2 (the reading of both signs): a side that is no term
of the wider stage (it reads a step invariant by name), a side that reads a step
(`Term.stepC`), or a Boolean literal. A side that is a formula over states and no literal is
not in the stage: the walk gives `!F` there, which the flat side reads in one state, while the
reference reads `F` and negates it; the two agree, but the proof needs a lemma on the fuel of
`eval` that is not written. -/
def Term.sideC (c : Ctx) (oki : Path → String → Bool) (a : Term) : Bool :=
  a.isBoolLit || a.stepC c [] || !(a.s1 (okX c oki) [] && a.letHeadC c [])

/-- A FORMULA OF STAGE S2 THAT MAY READ A STEP INVARIANT BY NAME: a term of the wider stage
that passes `Term.letHeadC` (the second and the third part), or the name of a step invariant
of the own template (`invS`) or of an alias of one (`invS2`), or `!`, `&&`, `||`, `=>` over
such formulas, or `==`, `!=`, `<=>` over two such formulas that are sides of the stage
(`Term.sideC`; the reading of both signs). These are the
places where the reference and the walk know the sign of the read. A name under an arm of
`if`, in the body of a `let` or of a quantifier is not in this stage. -/
def Term.s2w (c : Ctx) (oki : Path → String → Bool) : Term → Bool
  | .un .not a =>
    ((Term.un .not a).s1 (okX c oki) [] && (Term.un .not a).letHeadC c []) || a.s2w c oki
  | .bin .and a b =>
    ((Term.bin .and a b).s1 (okX c oki) [] && (Term.bin .and a b).letHeadC c []) ||
      (a.s2w c oki && b.s2w c oki)
  | .bin .or a b =>
    ((Term.bin .or a b).s1 (okX c oki) [] && (Term.bin .or a b).letHeadC c []) ||
      (a.s2w c oki && b.s2w c oki)
  | .bin .imp a b =>
    ((Term.bin .imp a b).s1 (okX c oki) [] && (Term.bin .imp a b).letHeadC c []) ||
      (a.s2w c oki && b.s2w c oki)
  | .bin .eq a b =>
    ((Term.bin .eq a b).s1 (okX c oki) [] && (Term.bin .eq a b).letHeadC c []) ||
      (a.s2w c oki && b.s2w c oki && a.sideC c oki && b.sideC c oki)
  | .bin .ne a b =>
    ((Term.bin .ne a b).s1 (okX c oki) [] && (Term.bin .ne a b).letHeadC c []) ||
      (a.s2w c oki && b.s2w c oki && a.sideC c oki && b.sideC c oki)
  | .bin .iff a b =>
    ((Term.bin .iff a b).s1 (okX c oki) [] && (Term.bin .iff a b).letHeadC c []) ||
      (a.s2w c oki && b.s2w c oki && a.sideC c oki && b.sideC c oki)
  | .ref path x primed =>
    ((Term.ref path x primed).s1 (okX c oki) [] && (Term.ref path x primed).letHeadC c []) ||
      (path.isEmpty && !primed && (invS c oki x || invS2 c oki x))
  | tm => tm.s1 (okX c oki) [] && tm.letHeadC c []

/-- THE PROPERTIES OF STAGE S2: a temporal property whose goal is a term of stage S1 with no
primed name. For the entry the body is a term of the wider stage (bound names, states, primed
names, and a test of an action with no parameter of the entry by name), in each shape. For a
copy the body is a term of the wider stage (`okX`: also a test of an
action with no parameter of its own module, by name); a body that reads a step (`Term.stepC`)
is covered when its `let` chains pass `Term.letHeadC`: in the two step shapes by its readings,
in the three other shapes because the two sides refuse it. For a copy the body
may also read step invariants of its own template by name under `!`, `&&`, `||`, `=>`
(`Term.s2w`), when three times its depth, the count of the states and 7 are at most 100000
(the reading of both signs makes the walked term up to three times deeper). -/
def propS2 (c : Ctx) (oki : Path → String → Bool) (pr : Property) : Bool :=
  (match pr.kind with
    | .temporal _ =>
      if c.path.isEmpty then pr.body.s1 (okX c oki) []
      else (pr.body.s1 (okX c oki) [] && (!pr.body.stepC c [] || pr.body.letHeadC c [])) ||
        (pr.body.s2w c oki && decide (3 * pr.body.depth + c.states.length + 7 ≤ 100000))
    | _ => false) &&
    pr.goal.s1 (okW c oki) [] && !pr.goal.hasPrime

/-- What `propS2` says. -/
theorem propS2_parts {c : Ctx} {oki : Path → String → Bool} {pr : Property}
    (h : propS2 c oki pr = true) :
    ∃ sh, pr.kind = .temporal sh ∧ pr.goal.s1 (okW c oki) [] = true ∧
      pr.goal.hasPrime = false ∧
      ((c.path = [] ∧ pr.body.s1 (okX c oki) [] = true) ∨
        (c.path ≠ [] ∧ pr.body.s1 (okX c oki) [] = true ∧
          (pr.body.stepC c [] = false ∨ pr.body.letHeadC c [] = true)) ∨
        (c.path ≠ [] ∧ pr.body.s2w c oki = true ∧
          3 * pr.body.depth + c.states.length + 7 ≤ 100000)) := by
  simp only [propS2, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hk, hgs⟩, hgp⟩ := h
  cases hkk : pr.kind with
  | temporal sh =>
    rw [hkk] at hk
    refine ⟨sh, rfl, hgs, hgp, ?_⟩
    by_cases hp : c.path = []
    · have hk' : (if c.path.isEmpty then pr.body.s1 (okX c oki) []
          else (pr.body.s1 (okX c oki) [] &&
            (!pr.body.stepC c [] || pr.body.letHeadC c [])) ||
            (pr.body.s2w c oki && decide (3 * pr.body.depth + c.states.length + 7 ≤ 100000))) =
          true := hk
      rw [if_pos (List.isEmpty_iff.mpr hp)] at hk'
      exact Or.inl ⟨hp, hk'⟩
    · have hk' : (if c.path.isEmpty then pr.body.s1 (okX c oki) []
          else (pr.body.s1 (okX c oki) [] &&
            (!pr.body.stepC c [] || pr.body.letHeadC c [])) ||
            (pr.body.s2w c oki && decide (3 * pr.body.depth + c.states.length + 7 ≤ 100000))) =
          true := hk
      rw [if_neg (fun hh => hp (List.isEmpty_iff.mp hh))] at hk'
      rcases (Bool.or_eq_true _ _).mp hk' with h1 | h2
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
        exact Or.inr (Or.inl ⟨hp, h1.1, h1.2⟩)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact Or.inr (Or.inr ⟨hp, h2.1, h2.2⟩)
  | invariant =>
    rw [hkk] at hk
    cases hk
  | reach =>
    rw [hkk] at hk
    cases hk
  | refused r =>
    rw [hkk] at hk
    cases hk

/-- THE CHECK ON A PROPERTY, STAGES S1 AND S2: an invariant or a `reach` of stage S1, or a
temporal property of stage S2 (`propS2`). -/
def propS12 (c : Ctx) (oki : Path → String → Bool) (pr : Property) : Bool :=
  propS1 c oki pr || propS2 c oki pr

/-- A framed step invariant of a template is a property of the template. -/
theorem framed_sub (m : File) (x : String) (hx : x ∈ framedNames true (bpFile m)) :
    x ∈ m.props.map (·.name) := by
  have hx' : x ∈ ((bpFile m).props.filter (fun q => q.kind == .invariant &&
      (stepNames true (bpFile m)).contains q.name)).map (·.name) := hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx'
  have hq' : q ∈ m.props.map (bpProp (bName m.declNames)) := (List.mem_filter.mp hq).1
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hq'
  exact List.mem_map.mpr ⟨pr, hpr, rfl⟩

/-- THE FLAT PROPERTY OF A TEMPORAL PROPERTY OF A COPY THAT READS NO STEP: the property after
the binder pass and the rename, of the same shape; the walk adds no frame. -/
theorem instProp_state (e : File) (pl : Plan) (pr : Property) (hargs : pl.args = [])
    (hplN : pl.file.allNames.Nodup) (sh : TShape) (hk : pr.kind = .temporal sh)
    (hs : pr.body.s1 (okS (copyCtx e pl)) [] = true) (hp : pr.body.hasPrime = false)
    (hgs : pr.goal.s1 (okS (copyCtx e pl)) [] = true) (hgp : pr.goal.hasPrime = false) :
    instProp pl pr =
      { name := flatName pl.inst.name pr.name, kind := pr.kind,
        body := (pr.body.bp (instPass pl).β []).fl (instPass pl).r [],
        goal := (pr.goal.bp (instPass pl).β []).fl (instPass pl).r [] } := by
  have hstate : ∀ x, okS (copyCtx e pl) [] x = true →
      ∃ d, findDecl [pl.file] x = .state d ∧ d ∈ pl.file.states ∧ d.name = x := by
    intro x hx
    obtain ⟨d, hd⟩ := okS_state hx
    have hd' : findDecl [pl.file] x = .state d := hd
    exact ⟨d, hd', find_state pl.file x d hd'⟩
  have hok : ∀ path x, okS (copyCtx e pl) path x = true →
      path = [] ∧ (copyTW true {} (bpFile pl.file)).names.contains x = false ∧
        (copyTW true {} (bpFile pl.file)).formulas.lookup x = none := by
    intro path x hx
    have hpth := okS_nil hx
    subst hpth
    obtain ⟨d, _, hdm, hdn⟩ := hstate x hx
    have hnp := state_not_prop pl.file hplN x (List.mem_map.mpr ⟨d, hdm, hdn⟩)
    refine ⟨rfl, ?_, rfl⟩
    show (framedNames true (bpFile pl.file)).contains x = false
    cases hc : (framedNames true (bpFile pl.file)).contains x with
    | false => rfl
    | true => exact absurd (framed_sub pl.file x (by simpa using hc)) hnp
  have hacc : ∀ x, okS (copyCtx e pl) [] x = true →
      x ∉ (bpFile pl.file).actions.map (·.name) := by
    intro x hx hm
    obtain ⟨d, hd, _, _⟩ := hstate x hx
    obtain ⟨a', ha', hxa⟩ := List.mem_map.mp hm
    have ha'' : a' ∈ pl.file.actions.map (bpAction (bName pl.file.declNames)) := ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha''
    have hfa := find_of_mem pl.file a.name (.action a) hplN (kinds_action pl.file a ha)
    have hxa' : a.name = x := hxa
    rw [hxa', hd] at hfa
    cases hfa
  have hrs : ∀ (tm : Term) (bs : List String), tm.s1 (okS (copyCtx e pl)) bs = true →
      tm.hasPrime = false →
      (copyTW true {} (bpFile pl.file)).readsStep (bs.map (bName pl.file.declNames))
        (tm.bp (bName pl.file.declNames) bs) = false :=
    fun tm bs hs hp => stepT_s1 (copyCtx e pl) (bName pl.file.declNames) _ hacc tm bs hs hp
  unfold instProp
  split
  · simp only [twProp_state (copyTW true {} (bpFile pl.file)) (bName pl.file.declNames)
      (okS (copyCtx e pl)) hok hrs pr hs hp hgs hgp]
    rw [hargs]
    rfl
  · rename_i hne
    exact absurd hk (hne sh)

/-- A state of the flat file is no framed step invariant of an instance and no formula of the
owner: the names of the flat file are distinct. -/
theorem entryW_ok {p : Project} {e : File} {plans : List Plan}
    (hfN : (flatOf true {} p e plans).allNames.Nodup) :
    ∀ path x, okS (flatCtx [flatOf true {} p e plans]) path x = true →
      path = [] ∧ (entryW plans e).names.contains x = false ∧
        (entryW plans e).formulas.lookup x = none := by
  intro path x hx
  have hp := okS_nil hx
  subst hp
  obtain ⟨d, hd⟩ := okS_state hx
  obtain ⟨hdm, hdn⟩ := find_state (flatOf true {} p e plans) x d hd
  have hnp := state_not_prop _ hfN x (List.mem_map.mpr ⟨d, hdm, hdn⟩)
  rw [flat_prop_names] at hnp
  refine ⟨rfl, ?_, lookup_absent _ x (fun kv hkv hkx => ?_)⟩
  · cases hc : (entryW plans e).names.contains x with
    | false => rfl
    | true =>
      exact absurd (List.mem_append_right _ (entryW_names plans e x (by simpa using hc))) hnp
  · exact hnp (List.mem_append_left _ (hkx ▸ entryW_formulas plans e kv hkv))

/-- THE FLAT PROPERTY OF A TEMPORAL PROPERTY OF THE ENTRY THAT READS NO STEP: the property
after the rename of the owner; the walk of the owner changes nothing. -/
theorem entryProp_state {p : Project} {e : File} {plans : List Plan}
    (hfN : (flatOf true {} p e plans).allNames.Nodup) (pr : Property) (sh : TShape)
    (hk : pr.kind = .temporal sh)
    (hs : (entryPropS plans pr).body.s1 (okS (flatCtx [flatOf true {} p e plans])) [] = true)
    (hp : (entryPropS plans pr).body.hasPrime = false)
    (hgs : (entryPropS plans pr).goal.s1 (okS (flatCtx [flatOf true {} p e plans])) [] = true)
    (hgp : (entryPropS plans pr).goal.hasPrime = false) :
    entryProp plans e pr = entryPropS plans pr := by
  have hrs : ∀ (tm : Term) (bs : List String),
      tm.s1 (okS (flatCtx [flatOf true {} p e plans])) bs = true → tm.hasPrime = false →
      (entryW plans e).readsStep (bs.map id) (tm.bp id bs) = false :=
    fun tm bs hs hp => stepT_s1 (flatCtx [flatOf true {} p e plans]) id []
      (fun _ _ => by simp) tm bs hs hp
  have h := twProp_state (entryW plans e) id _ (entryW_ok hfN) hrs (entryPropS plans pr) hs hp
    hgs hgp
  have e1 : bpProp id (entryPropS plans pr) = entryPropS plans pr := by
    unfold bpProp
    rw [term_bp_id, term_bp_id]
  rw [e1] at h
  unfold entryProp
  split
  · rfl
  · split
    · exact h
    · rename_i heq
      rw [hk] at heq
      cases heq
    · rfl

/-! ## The flat property of a temporal property that reads a primed value -/

/-- The case of the walk for a term that it does not open, for a walk with no `unchanged` of
its own: the term stays, when it reads no framed step invariant. -/
theorem tw_other3 (W : TW) (hu : W.unch = none) (bs : List String) (ev neg : Bool) (tm : Term)
    (hf : firstRead W.reads bs tm = false) (cnd : Bool) :
    (do
      W.noRead bs tm
      if cnd then pure (W.stepFormula bs ev neg tm)
      else pure tm : Except String Term) = .ok tm := by
  rw [noRead_first W bs tm hf, stepFormula_plain W hu]
  cases cnd <;> rfl

/-- THE WALK OF THE OWNER IS THE IDENTITY ON A TERM OF STAGE S1, ALSO FOR A TEMPORAL PROPERTY
(the strict walk): the owner has no `unchanged` of its own, so a step formula stays; a term of
the stage reads no framed step invariant, so no read is an error. -/
theorem tw_owner (W : TW) (hu : W.unch = none) (ok : Path → String → Bool)
    (hok : ∀ path x, ok path x = true →
      W.names.contains x = false ∧ W.formulas.lookup x = none) :
    ∀ (tm : Term) (n : Nat) (inside bs : List String) (ev neg : Bool),
      tm.s1 ok bs = true → tm.depth < n → tw W n inside bs ev neg tm = .ok tm := by
  have hfr := firstRead_plain W.reads ok (fun path x h => reads_not W x (hok path x h).1 (hok path x h).2)
  intro tm
  induction tm with
  | ref path x primed =>
    intro n inside bs ev neg hs hd
    have hf := hfr _ bs hs
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.or_eq_true, Bool.and_eq_true] at hs
      rcases hs with h | h
      · simp only [tw, h.2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact tw_other3 W hu bs ev neg _ hf _
      · obtain ⟨hnm, hfm⟩ := hok path x h
        simp only [tw, hfm, hnm, ite_self, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact tw_other3 W hu bs ev neg _ hf _
  | call path x args => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | enabled path x args => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | refuse r => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | unreachable r => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | int v =>
    intro n inside bs ev neg hs hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other3 W hu bs ev neg _ (hfr _ bs hs) _
  | bool b =>
    intro n inside bs ev neg hs hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other3 W hu bs ev neg _ (hfr _ bs hs) _
  | setNil =>
    intro n inside bs ev neg hs hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other3 W hu bs ev neg _ (hfr _ bs hs) _
  | range lo up _ _ =>
    intro n inside bs ev neg hs hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other3 W hu bs ev neg _ (hfr _ bs hs) _
  | setCons e r _ _ =>
    intro n inside bs ev neg hs hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other3 W hu bs ev neg _ (hfr _ bs hs) _
  | un op a ih =>
    intro n inside bs ev neg hs hd
    have hf := hfr _ bs hs
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1] at hs
      have hda : a.depth < n := by
        simp only [Term.depth] at hd
        omega
      have ha := fun neg => ih n inside bs ev neg hs hda
      cases op with
      | not =>
        simp only [tw, ha]
        rfl
      | neg => exact tw_other3 W hu bs ev neg _ hf _
  | bin op a b iha ihb =>
    intro n inside bs ev neg hs hd
    have hf := hfr _ bs hs
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hda : a.depth < n := by
        simp only [Term.depth] at hd
        omega
      have hdb : b.depth < n := by
        simp only [Term.depth] at hd
        omega
      have ha := fun ev neg => iha n inside bs ev neg hs.1 hda
      have hb := fun ev neg => ihb n inside bs ev neg hs.2 hdb
      have hfa := hfr a bs hs.1
      have hfb := hfr b bs hs.2
      have hsf := stepFormula_plain W hu bs ev neg
      cases op with
      | and =>
        simp only [tw, ha, hb]
        rfl
      | or =>
        simp only [tw, ha, hb]
        rfl
      | imp =>
        simp only [tw, ha, hb]
        rfl
      | iff =>
        simp only [tw, hfa, hfb, hsf, Bool.not_false, Bool.and_self, ite_self, ↓reduceIte]
        rfl
      | eq =>
        simp only [tw, hfa, hfb, hsf, Bool.not_false, Bool.and_self, ite_self, ↓reduceIte]
        rfl
      | ne =>
        simp only [tw, hfa, hfb, hsf, Bool.not_false, Bool.and_self, ite_self, ↓reduceIte]
        rfl
      | _ => exact tw_other3 W hu bs ev neg _ hf _
  | ite c0 a b _ iha ihb =>
    intro n inside bs ev neg hs hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hda : a.depth < n := by
        simp only [Term.depth] at hd
        omega
      have hdb : b.depth < n := by
        simp only [Term.depth] at hd
        omega
      simp only [tw, noRead_first W _ _ (hfr c0 bs hs.1.1), hu, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, iha n inside bs ev neg hs.1.2 hda,
        ihb n inside bs ev neg hs.2 hdb]
      rfl
  | letE x v b _ ihb =>
    intro n inside bs ev neg hs hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hdb : b.depth < n := by
        simp only [Term.depth] at hd
        omega
      simp only [tw, noRead_first W _ _ (hfr v bs hs.1), hu, Option.isSome_none, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, ihb n inside (x :: bs) ev neg hs.2 hdb]
      rfl
  | quant all x dom body _ ihb =>
    intro n inside bs ev neg hs hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hdb : body.depth < n := by
        simp only [Term.depth] at hd
        omega
      simp only [tw, noRead_first W _ _ (hfr dom bs hs.1), hu, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, ihb n inside (x :: bs) ev neg hs.2 hdb]
      rfl

/-- THE FLAT PROPERTY OF A TEMPORAL PROPERTY OF THE ENTRY whose body and goal are terms of
stage S1 (with or without a primed name): the property after the rename of the owner. The
walk of the owner changes nothing: the entry reads its step over the whole model. -/
theorem entryProp_prime {p : Project} {e : File} {plans : List Plan}
    (hfN : (flatOf true {} p e plans).allNames.Nodup) (pr : Property) (sh : TShape)
    (hk : pr.kind = .temporal sh)
    (hs : (entryPropS plans pr).body.s1 (okS (flatCtx [flatOf true {} p e plans])) [] = true)
    (hgs : (entryPropS plans pr).goal.s1 (okS (flatCtx [flatOf true {} p e plans])) [] = true) :
    entryProp plans e pr = entryPropS plans pr := by
  have hf : 0 < twFuel := by
    unfold twFuel
    omega
  have hok : ∀ path x, okS (flatCtx [flatOf true {} p e plans]) path x = true →
      (entryW plans e).names.contains x = false ∧ (entryW plans e).formulas.lookup x = none :=
    fun path x h => (entryW_ok hfN path x h).2
  have hb := fun ev neg => tw_owner (entryW plans e) rfl _ hok (entryPropS plans pr).body
    (twFuel + (entryPropS plans pr).body.depth) [] [] ev neg hs (Nat.lt_add_of_pos_left hf)
  have hg := fun ev neg => tw_owner (entryW plans e) rfl _ hok (entryPropS plans pr).goal
    (twFuel + (entryPropS plans pr).goal.depth) [] [] ev neg hgs (Nat.lt_add_of_pos_left hf)
  have h : twProp (entryW plans e) (entryPropS plans pr) = entryPropS plans pr := by
    unfold twProp
    split
    · dsimp only
      rw [hb, hg]
    · rfl
  unfold entryProp
  split
  · rfl
  · split
    · exact h
    · rename_i heq
      rw [hk] at heq
      cases heq
    · rfl

/-- The place of the body of a step shape has the mode of the shape. -/
theorem mode_shape (sh : TShape) (h : stepShape sh = true) :
    modeOf (shapePlace sh).1.1 (shapePlace sh).1.2 = readMode (.temporal sh) := by
  cases sh <;> first | rfl | cases h

/-- THE WALK OF THE CHECKER ON THE TEMPLATE OF A PLAIN INSTANCE HAS WHAT THE PROOF NEEDS
(`WalkS1`): `unchanged` of the copy; the rule for a binder of a step value; `unchanged` as it
is; a state or an action is no framed step invariant; the walk reads a step where the
reference does (a primed name; a free name that is an action, and a bound name is none: the
walk knows the bound names, and the binder pass gave a binder with the name of an action a
new name); no new name of a binder is a state of the template or a flat state (`namesOk`). -/
theorem walk_copy {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (pl : Plan) (hpl : pl ∈ plans) :
    WalkS1 (copyTW true {} (bpFile pl.file)) (copyCtx e pl) (instPass pl) pl.inst.name := by
  have hplan' := hplan
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨_, _⟩, hpls⟩, _⟩, _⟩ := hn'
  have hplN := (hpls pl hpl).1.1
  have hloc := (hpls pl hpl).1.2
  have hflatb := (hpls pl hpl).2
  have hcs : (copyCtx e pl).states = pl.file.states := by
    simp [Ctx.states, copyCtx, Ctx.files]
  have hstate : ∀ x, okS (copyCtx e pl) [] x = true →
      ∃ d, findDecl [pl.file] x = .state d ∧ d ∈ pl.file.states ∧ d.name = x := by
    intro x hx
    obtain ⟨d, hd⟩ := okS_state hx
    have hd' : findDecl [pl.file] x = .state d := hd
    exact ⟨d, hd', find_state pl.file x d hd'⟩
  have hacc : ∀ x, okS (copyCtx e pl) [] x = true →
      x ∉ (bpFile pl.file).actions.map (·.name) := by
    intro x hx hm
    obtain ⟨d, hd, _, _⟩ := hstate x hx
    obtain ⟨a', ha', hxa⟩ := List.mem_map.mp hm
    have ha'' : a' ∈ pl.file.actions.map (bpAction (bName pl.file.declNames)) := ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha''
    have hfa := find_of_mem pl.file a.name (.action a) hplN (kinds_action pl.file a ha)
    have hxa' : a.name = x := hxa
    rw [hxa', hd] at hfa
    cases hfa
  have hA := flatten_copyA hplan hn hS (plan_closed hplan) (copyCtx e pl) (instPass pl)
    (Or.inr ⟨pl, hpl, rfl, rfl⟩)
  have hactN : ∀ x, okAct (copyCtx e pl) [] x = true →
      ∃ a0, (copyCtx e pl).find x = .action a0 ∧ a0 ∈ pl.file.actions ∧ a0.name = x := by
    intro x hx
    obtain ⟨a0, ha0, _⟩ := okAct_action hx
    exact ⟨a0, ha0, find_action pl.file x a0 ha0⟩
  have hact : ∀ x, okX (copyCtx e pl) (fun _ _ => false) [] x = true →
      ((bpFile pl.file).actions.map (·.name)).contains x = isAct (copyCtx e pl) x := by
    intro x hx
    rcases okX_cases hx with h1 | h2
    · have h1' := okW_none h1
      obtain ⟨d, hd, _, _⟩ := hstate x h1'
      have hno := hacc x h1'
      have hf : (copyCtx e pl).find x = .state d := hd
      simp [isAct, hf, hno]
    · obtain ⟨a0, ha0, hm, hnm⟩ := hactN x h2
      have hin : x ∈ (bpFile pl.file).actions.map (·.name) :=
        List.mem_map.mpr ⟨bpAction (bName pl.file.declNames) a0,
          List.mem_map.mpr ⟨a0, hm, rfl⟩, hnm⟩
      simp [isAct, ha0, hin]
  refine { unch := ?_, binder := rfl, binders := rfl, ok := ?_, rs0 := ?_, rs := ?_,
           fr1 := ?_, fr2 := ?_ }
  · show some (unchOf ((bpFile pl.file).states.map (·.name))) =
      some (unchOf ((copyCtx e pl).states.map (·.name)))
    rw [bp_state_names, hcs]
  · intro path x hx0
    rcases okX_cases hx0 with hx1 | hx2
    · have hx := okW_none hx1
      have hpth := okS_nil hx
      subst hpth
      obtain ⟨d, _, hdm, hdn⟩ := hstate x hx
      have hnp := state_not_prop pl.file hplN x (List.mem_map.mpr ⟨d, hdm, hdn⟩)
      refine ⟨rfl, ?_, rfl⟩
      show (framedNames true (bpFile pl.file)).contains x = false
      cases hcn : (framedNames true (bpFile pl.file)).contains x with
      | false => rfl
      | true => exact absurd (framed_sub pl.file x (by simpa using hcn)) hnp
    · have hpth := okAct_nil hx2
      subst hpth
      obtain ⟨a0, ha0, _, _⟩ := hactN x hx2
      refine ⟨rfl, ?_, rfl⟩
      show (framedNames true (bpFile pl.file)).contains x = false
      cases hcn : (framedNames true (bpFile pl.file)).contains x with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨q, hq, hqn⟩ := List.mem_map.mp (framed_sub pl.file x (by simpa using hcn))
        have hfq := find_of_mem pl.file q.name (.prop q) hplN (kinds_prop pl.file q hq)
        have ha0' : findDecl [pl.file] x = .action a0 := ha0
        rw [hqn, ha0'] at hfq
        cases hfq
  · intro tm bs hs hp
    refine stepT_s1 (copyCtx e pl) (bName pl.file.declNames) _ (fun x hx hm => ?_) tm bs
      (s1_mono (fun _ _ h => okW_none h) _ _ hs) hp
    first
      | exact hacc x hx hm
      | simp [copyTW] at hm
  · intro tm bs hs hB hb
    exact stepT_x (copyCtx e pl) (bName pl.file.declNames) _
      (okX (copyCtx e pl) (fun _ _ => false)) (instPass pl).B (fun _ _ h => okX_nil h) hact
      hA.renok.own tm bs hs hB hb
  · intro z _ d hd heq
    rw [hcs] at hd
    have hdn := state_declName pl.file d hd
    have heq' : bName pl.file.declNames z = d.name := heq
    unfold bName at heq'
    split at heq'
    · rename_i hzin
      have h1 := not_contains (hloc d.name (List.mem_append_right _ hdn))
      exact h1 (List.mem_map.mpr ⟨z, by simpa using hzin, heq'⟩)
    · rename_i hzin
      rw [heq'] at hzin
      exact hzin (by simpa using hdn)
  · intro z hz d hd heq
    rw [hcs] at hd
    obtain ⟨d', hd'm, hd'n, -⟩ := flat_state_inst p e plans pl hpl d hd
    have h1 := not_contains (hflatb z hz)
    apply h1
    have heq' : bName pl.file.declNames z = flatName pl.inst.name d.name := heq
    rw [heq', ← hd'n]
    unfold File.allNames
    repeat apply List.mem_append_left
    exact List.mem_map.mpr ⟨d', hd'm, rfl⟩

/-- The walk of a temporal property, from the walk of its body and of its goal. -/
theorem twProp_temporal (W : TW) (q : Property) (sh : TShape) (hk : q.kind = .temporal sh)
    (b g : Term)
    (hb : tw W (twFuel + q.body.depth) [] [] (shapePlace sh).1.1 (shapePlace sh).1.2 q.body =
      .ok b)
    (hg : tw W (twFuel + q.goal.depth) [] [] (shapePlace sh).2.1 (shapePlace sh).2.2 q.goal =
      .ok g) :
    twProp W q = { q with body := b, goal := g } := by
  unfold twProp
  split
  · rename_i sh' heq
    have e : sh' = sh := by
      have h2 := heq.symm.trans hk
      cases h2
      rfl
    dsimp only
    rw [e, hb, hg]
  · rename_i hne
    exact absurd hk (hne sh)

/-- The flat property of a temporal property of a copy, from the walk of its body and of its
goal: the walked terms after the rename, under the flat name. -/
theorem instProp_walk (pl : Plan) (pr : Property) (hargs : pl.args = []) (sh : TShape)
    (hk : pr.kind = .temporal sh) (Tb Tg : Term)
    (hTb : tw (copyTW true {} (bpFile pl.file))
      (twFuel + (pr.body.bp (bName pl.file.declNames) []).depth) [] [] (shapePlace sh).1.1
      (shapePlace sh).1.2 (pr.body.bp (bName pl.file.declNames) []) = .ok Tb)
    (hTg : tw (copyTW true {} (bpFile pl.file))
      (twFuel + (pr.goal.bp (bName pl.file.declNames) []).depth) [] [] (shapePlace sh).2.1
      (shapePlace sh).2.2 (pr.goal.bp (bName pl.file.declNames) []) = .ok Tg) :
    instProp pl pr =
      { name := flatName pl.inst.name pr.name, kind := pr.kind,
        body := Tb.fl (instPass pl).r [], goal := Tg.fl (instPass pl).r [] } := by
  have htw := twProp_temporal (copyTW true {} (bpFile pl.file))
    (bpProp (bName pl.file.declNames) pr) sh hk Tb Tg hTb hTg
  unfold instProp
  split
  · simp only [htw]
    rw [hargs]
    rfl
  · rename_i hne
    exact absurd hk (hne sh)

/-- THE FLAT PROPERTY OF A TEMPORAL PROPERTY OF A COPY WHOSE BODY READS A STEP (primed names,
tests of actions of its module by name): the body is the walked term `Tb` after the rename,
and `Tb` has the reading of the reference at the place of the shape, on each step (`WalkOk`,
from `tw_reading`); the goal reads no step and stays. -/
theorem instProp_prime {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (sh : TShape) (hk : pr.kind = .temporal sh)
    (hs : pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgs : pr.goal.s1 (okW (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgp : pr.goal.hasPrime = false) :
    ∃ Tb, instProp pl pr =
        { name := flatName pl.inst.name pr.name, kind := pr.kind,
          body := Tb.fl (instPass pl).r [],
          goal := (pr.goal.bp (instPass pl).β []).fl (instPass pl).r [] } ∧
      WalkOk (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (copyCtx e pl) (instPass pl) (unchOf ((copyCtx e pl).states.map (·.name))) pr.body []
        (shapePlace sh).1.1 (shapePlace sh).1.2 Tb := by
  have hA := flatten_copyA hplan hn hS (plan_closed hplan) (copyCtx e pl) (instPass pl)
    (Or.inr ⟨pl, hpl, rfl, rfl⟩)
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  have hargs := (hS'.1.2 pl hpl).1.1.1
  obtain ⟨_, hplN, hins⟩ := plan_facts hplan hn hS pl hpl
  obtain ⟨i0, _, hpo⟩ := mapM_mem (planOne p) e.insts plans (plan_mapM hplan) pl hpl
  have hcs : (copyCtx e pl).states = pl.file.states := by
    simp [Ctx.states, copyCtx, Ctx.files]
  have hci : (copyCtx e pl).insts = [] := by simp [Ctx.insts, copyCtx, Ctx.files, hins]
  have hcne : (copyCtx e pl).states ≠ [] := by
    rw [hcs]
    exact planOne_states hpo
  have hstates : ∀ d, d ∈ (copyCtx e pl).states → okS (copyCtx e pl) [] d.name = true :=
    fun d hd => by
      have hd' : d ∈ pl.file.states := hcs ▸ hd
      have hf : (copyCtx e pl).find d.name = .state d :=
        find_of_mem pl.file d.name (.state d) hplN (kinds_state pl.file d hd')
      simp [okS, hf]
  have hW := walk_copy hplan hn hS pl hpl
  have hb : ∀ z, z ∈ pr.body.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_left _ hz)
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (instPass pl).B z := fun z hz => by simp [keys] at hz
  have hf : 0 < twFuel := by
    unfold twFuel
    omega
  obtain ⟨Tb, hTb, hWalk, _⟩ := tw_reading hA pl.inst.name rfl hci hcne hstates _ hW pr.body
    ([] : Scope) (shapePlace sh).1.1 (shapePlace sh).1.2
    (twFuel + (pr.body.bp (bName pl.file.declNames) []).depth) [] hnil hb hs
    (by rw [depth_bp]; omega)
  have hTg := tw_state (copyTW true {} (bpFile pl.file)) (bName pl.file.declNames)
    (okW (copyCtx e pl) (fun _ _ => false)) (fun path x h => hW.ok path x (okX_of_W h)) hW.rs0
    pr.goal
    (twFuel + (pr.goal.bp (bName pl.file.declNames) []).depth) [] [] (shapePlace sh).2.1
    (shapePlace sh).2.2 hgs hgp (Nat.lt_add_of_pos_left hf)
  exact ⟨Tb, instProp_walk pl pr hargs sh hk Tb _ hTb hTg, hWalk⟩

end Talia.Ref
