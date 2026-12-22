import Talia.Ref.Link

/-!
# The theorems of stage S1 for `flatten`

For a project of stage S1 that `flatten` accepts:

- `s1_statements`: the statements of the entry and of each copy have in the flat project
  the same paths (the same guards, the same writes on the flat states, the same steps);
- `s1_state_formula`: a formula of a copy that reads no step (the body of a state invariant
  or of a `reach`) is in the flat project a formula that reads no step, with the same
  truth in each state.
-/

namespace Talia.Ref

/-- A term reads a primed name. -/
def Term.hasPrime : Term → Bool
  | .ref _ _ primed => primed
  | .un _ a => a.hasPrime
  | .bin _ a b => a.hasPrime || b.hasPrime
  | .ite c a b => c.hasPrime || a.hasPrime || b.hasPrime
  | .letE _ v b => v.hasPrime || b.hasPrime
  | .range lo hi => lo.hasPrime || hi.hasPrime
  | .setCons e r => e.hasPrime || r.hasPrime
  | .quant _ _ dom body => dom.hasPrime || body.hasPrime
  | _ => false

/-- EACH NAME THAT A STAGE READS IS A STATE, by the templates alone: a state of the module,
or a state of the module of a plain instance. -/
def StaticOk (p : Project) (files : List File) (ok : Path → String → Bool) : Prop :=
  ∀ path x, ok path x = true → ∃ d, lookupStatic p files path x = .state d

/-- A state of the module is a state by the templates alone. -/
theorem static_own (p : Project) (c : Ctx) : StaticOk p c.files (okS c) := by
  intro path x hok
  have hp := okS_nil hok
  subst hp
  obtain ⟨d, hd⟩ := okS_state hok
  refine ⟨d, ?_⟩
  simp only [lookupStatic, List.map_nil, tmplAt]
  exact hd

/-- Each name that a linked copy reads is a state by the templates alone. -/
theorem static_copy {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) : StaticOk w.proj c.files (okW c π.oki) := by
  intro path x hok
  rcases okW_cases hok with h1 | h2
  · exact static_own w.proj c path x h1
  · obtain ⟨_, _, d, _, _, _, _, _, _, _, _, hl, _⟩ := hc.inst path x h2
    exact ⟨d, hl⟩

/-- For a term of a stage, "reads a step in its own text" is "reads a primed name": no
free name is an action. -/
theorem primT_g (p : Project) (files : List File) (ok : Path → String → Bool)
    (hst : StaticOk p files ok) : ∀ (tm : Term) (bs : List String),
    tm.s1 ok bs = true → primT p files bs tm = tm.hasPrime := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs
    simp only [Term.s1] at hs
    cases hok : ok path x with
    | true =>
      obtain ⟨d, hl⟩ := hst path x hok
      simp [primT, hl, Term.hasPrime]
    | false =>
      simp only [hok, Bool.or_false, Bool.and_eq_true] at hs
      obtain ⟨⟨hp, hpr⟩, hc⟩ := hs
      have hq : primed = false := by simpa using hpr
      subst hq
      have hm : x ∈ bs := by simpa using hc
      simp [primT, hp, hm, Term.hasPrime]
  | call path x args => intro bs hs; simp [Term.s1] at hs
  | enabled path x args => intro bs hs; simp [Term.s1] at hs
  | refuse r => intro bs hs; simp [Term.s1] at hs
  | unreachable r => intro bs hs; simp [Term.s1] at hs
  | int v => intro bs _; rfl
  | bool b => intro bs _; rfl
  | setNil => intro bs _; rfl
  | un op a ih =>
    intro bs hs
    simp only [Term.s1] at hs
    simp only [primT, Term.hasPrime, ih bs hs]
  | bin op a b iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.hasPrime, iha bs hs.1, ihb bs hs.2]
  | ite c0 a b ihc iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.hasPrime, ihc bs hs.1.1, iha bs hs.1.2, ihb bs hs.2]
  | letE x v b ihv ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.hasPrime, ihv bs hs.1, ihb (x :: bs) hs.2]
  | range lo hi iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.hasPrime, iha bs hs.1, ihb bs hs.2]
  | setCons e r iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.hasPrime, iha bs hs.1, ihb bs hs.2]
  | quant all x dom body iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.hasPrime, iha bs hs.1, ihb (x :: bs) hs.2]

/-- A term of stage S1 reads no step invariant by name. -/
theorem namedT_g (p : Project) (files : List File) (ok : Path → String → Bool)
    (hst : StaticOk p files ok) : ∀ (n : Nat) (tm : Term) (bs : List String),
    tm.s1 ok bs = true → namedT p n files bs tm = false := by
  intro n
  induction n with
  | zero => intro tm bs _; rfl
  | succ n ih =>
    intro tm bs hs
    cases tm with
    | ref path x primed =>
      simp only [Term.s1] at hs
      cases hok : ok path x with
      | true =>
        obtain ⟨d, hl⟩ := hst path x hok
        simp [namedT, hl]
      | false =>
        simp only [hok, Bool.or_false, Bool.and_eq_true] at hs
        obtain ⟨⟨hp, _⟩, hc⟩ := hs
        have hm : x ∈ bs := by simpa using hc
        simp [namedT, hp, hm]
    | call path x args => simp [Term.s1] at hs
    | enabled path x args => simp [Term.s1] at hs
    | refuse r => simp [Term.s1] at hs
    | unreachable r => simp [Term.s1] at hs
    | int v => rfl
    | bool b => rfl
    | setNil => rfl
    | un op a =>
      simp only [Term.s1] at hs
      simp only [namedT, ih a bs hs]
    | bin op a b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [namedT, ih a bs hs.1, ih b bs hs.2, Bool.or_self]
    | ite c0 a b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [namedT, ih c0 bs hs.1.1, ih a bs hs.1.2, ih b bs hs.2, Bool.or_self]
    | letE x v b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [namedT, ih v bs hs.1, ih b (x :: bs) hs.2, Bool.or_self]
    | range lo hi =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [namedT, ih lo bs hs.1, ih hi bs hs.2, Bool.or_self]
    | setCons e r =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [namedT, ih e bs hs.1, ih r bs hs.2, Bool.or_self]
    | quant all x dom body =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [namedT, ih dom bs hs.1, ih body (x :: bs) hs.2, Bool.or_self]

/-- A term whose names are states reads no step invariant of an instance, by the templates
alone (`ownerT`). -/
theorem ownerT_g (p : Project) (files : List File) (ok : Path → String → Bool)
    (hst : StaticOk p files ok) : ∀ (n : Nat) (tm : Term) (bs : List String),
    tm.s1 ok bs = true → ownerT p n files bs tm = false := by
  intro n
  induction n with
  | zero => intro tm bs _; rfl
  | succ n ih =>
    intro tm bs hs
    cases tm with
    | ref path x primed =>
      simp only [Term.s1] at hs
      cases hok : ok path x with
      | true =>
        obtain ⟨d, hl⟩ := hst path x hok
        simp [ownerT, hl]
      | false =>
        simp only [hok, Bool.or_false, Bool.and_eq_true] at hs
        obtain ⟨⟨hp, _⟩, hc⟩ := hs
        have hm : x ∈ bs := by simpa using hc
        simp [ownerT, hp, hm]
    | call path x args => simp [Term.s1] at hs
    | enabled path x args => simp [Term.s1] at hs
    | refuse r => simp [Term.s1] at hs
    | unreachable r => simp [Term.s1] at hs
    | int v => rfl
    | bool b => rfl
    | setNil => rfl
    | un op a =>
      simp only [Term.s1] at hs
      simp only [ownerT, ih a bs hs]
    | bin op a b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih a bs hs.1, ih b bs hs.2, Bool.or_self]
    | ite c0 a b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih c0 bs hs.1.1, ih a bs hs.1.2, ih b bs hs.2, Bool.or_self]
    | letE x v b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih v bs hs.1, ih b (x :: bs) hs.2, Bool.or_self]
    | range lo hi =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih lo bs hs.1, ih hi bs hs.2, Bool.or_self]
    | setCons e r =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih e bs hs.1, ih r bs hs.2, Bool.or_self]
    | quant all x dom body =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih dom bs hs.1, ih body (x :: bs) hs.2, Bool.or_self]

/-- For a term of stage S1, "reads a step in its own text" is "reads a primed name". -/
theorem primT_s1 (p : Project) (c : Ctx) : ∀ (tm : Term) (bs : List String),
    tm.s1 (okS c) bs = true → primT p c.files bs tm = tm.hasPrime :=
  primT_g p c.files (okS c) (static_own p c)

/-- A term of stage S1 reads no step invariant by name. -/
theorem namedT_s1 (p : Project) (c : Ctx) : ∀ (n : Nat) (tm : Term) (bs : List String),
    tm.s1 (okS c) bs = true → namedT p n c.files bs tm = false :=
  namedT_g p c.files (okS c) (static_own p c)

/-- A FORMULA THAT READS NO STEP is read in one state. -/
theorem reading_state_g (w : World) (n : Nat) (c : Ctx) (ok : Path → String → Bool)
    (hst : StaticOk w.proj c.files ok) (sc : Scope) (tm : Term)
    (hs : tm.s1 ok (keys sc) = true) (hp : tm.hasPrime = false) :
    reading w (n + 1) c sc tm =
      .st (fun s => eval .scopeFirst (decls w n c) termFuel sc s s tm >>= asBool) := by
  have h1 := primT_g w.proj c.files ok hst tm (keys sc) hs
  have h2 := namedT_g w.proj c.files ok hst deepFuel tm (keys sc) hs
  rw [hp] at h1
  simp only [reading, h1, h2, Bool.not_false, Bool.and_self, ↓reduceIte]

/-- A FORMULA OF STAGE S1 THAT READS NO STEP is read in one state. -/
theorem reading_state (w : World) (n : Nat) (c : Ctx) (sc : Scope) (tm : Term)
    (hs : tm.s1 (okS c) (keys sc) = true) (hp : tm.hasPrime = false) :
    reading w (n + 1) c sc tm =
      .st (fun s => eval .scopeFirst (decls w n c) termFuel sc s s tm >>= asBool) :=
  reading_state_g w n c (okS c) (static_own w.proj c) sc tm hs hp

/-- A NAME after the two passes: a bound name has its new name; a declared name has its
flat name. -/
theorem ref_tr {β : String → String} {r : Ren} {σ : Path → String → String}
    {ok : Path → String → Bool} {B : String → Prop} (hst : RenOk β r σ ok B) (sc : Scope)
    (hsc : ∀ z, z ∈ keys sc → B z) (path : Path) (x : String) (primed : Bool)
    (hs : ((path.isEmpty && !primed && (keys sc).contains x) || ok path x) = true) :
    (primed = false ∧ β x ∈ keys (mapSc β sc) ∧
        ((Term.ref path x primed).bp β (keys sc)).fl r (keys (mapSc β sc)) =
          .ref [] (β x) false) ∨
      (ok path x = true ∧
        ((Term.ref path x primed).bp β (keys sc)).fl r (keys (mapSc β sc)) =
          .ref [] (σ path x) primed) := by
  by_cases hA : (path.isEmpty && !primed && (keys sc).contains x) = true
  · have hA' := hA
    simp only [Bool.and_eq_true] at hA'
    obtain ⟨⟨hp, hpr⟩, hc⟩ := hA'
    have hpath : path = [] := List.isEmpty_iff.mp hp
    have hprf : primed = false := by simpa using hpr
    subst hpath
    subst hprf
    have hmem : x ∈ keys sc := by simpa using hc
    have hmem' : β x ∈ keys (mapSc β sc) := by
      rw [keys_mapSc]
      exact List.mem_map.mpr ⟨x, hmem, rfl⟩
    exact Or.inl ⟨rfl, hmem', by simp [Term.bp, Term.fl, hmem, hmem']⟩
  · have hok : ok path x = true := by
      rcases (Bool.or_eq_true _ _).mp hs with h | h
      · exact absurd h hA
      · exact h
    have hpl := hst.plain path x hok
    have hbp := path_bp_plain β (keys sc) path hpl
    have hAf : (path.isEmpty && !primed && (keys sc).contains x) = false := by
      simpa using hA
    have hfl : (path.isEmpty && !primed && (keys (mapSc β sc)).contains x) = false := by
      cases hc : (path.isEmpty && !primed && (keys (mapSc β sc)).contains x) with
      | false => rfl
      | true =>
        exfalso
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hp, hpr⟩, hcx⟩ := hc
        have hpath : path = [] := List.isEmpty_iff.mp hp
        subst hpath
        have hm : x ∈ keys (mapSc β sc) := by simpa using hcx
        rw [keys_mapSc] at hm
        obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hm
        have hzx' := hst.own x z hok (hsc z hz) hzx
        subst hzx'
        apply hA
        simp [hpr, hz]
    refine Or.inr ⟨hok, ?_⟩
    simp only [Term.bp, hAf, Bool.false_eq_true, ↓reduceIte, hbp, Term.fl, hfl,
      hst.ren path x primed hok]

/-- A TERM OF STAGE S1 IS AFTER THE TWO PASSES A TERM OF STAGE S1 of the flat module, and
it reads a primed name when the term does. -/
theorem tr_s1 {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) : ∀ (tm : Term) (sc : Scope), (∀ z, z ∈ keys sc → π.B z) →
      (∀ z, z ∈ tm.binders → π.B z) → tm.s1 (okW c π.oki) (keys sc) = true →
      ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))).s1 (okS (flatCtx fs))
          (keys (mapSc π.β sc)) = true ∧
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))).hasPrime = tm.hasPrime := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro sc hsc _ hs
    simp only [Term.s1] at hs
    rcases ref_tr hc.renok sc hsc path x primed hs with ⟨hq, hm, ht⟩ | ⟨hok, ht⟩
    · rw [ht, hq]
      simp [Term.s1, Term.hasPrime, hm]
    · rcases okW_cases hok with hown | hin
      · have hp := okS_nil hown
        subst hp
        obtain ⟨d', hd', hdk⟩ := hc.stateq x hown
        rw [ht]
        simp [Term.s1, Term.hasPrime, okS, sig, hd']
      · obtain ⟨seg, _, _, d', hp, _, _, _, _, hfd', _, _, _⟩ := hc.inst path x hin
        subst hp
        rw [ht]
        simp [Term.s1, Term.hasPrime, okS, sig, hfd']
  | call path x args => intro sc _ _ hs; simp [Term.s1] at hs
  | enabled path x args => intro sc _ _ hs; simp [Term.s1] at hs
  | refuse r => intro sc _ _ hs; simp [Term.s1] at hs
  | unreachable r => intro sc _ _ hs; simp [Term.s1] at hs
  | int v => intro sc _ _ _; exact ⟨rfl, rfl⟩
  | bool b => intro sc _ _ _; exact ⟨rfl, rfl⟩
  | setNil => intro sc _ _ _; exact ⟨rfl, rfl⟩
  | un op a ih =>
    intro sc hsc hb hs
    simp only [Term.s1] at hs
    have h := ih sc hsc (fun z hz => hb z (by simpa [Term.binders] using hz)) hs
    simp only [Term.bp, Term.fl, Term.s1, Term.hasPrime]
    exact h
  | bin op a b iha ihb =>
    intro sc hsc hb hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have h1 := iha sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
    have h2 := ihb sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
    simp only [Term.bp, Term.fl, Term.s1, Term.hasPrime, h1.1, h1.2, h2.1, h2.2, Bool.and_self,
      and_self]
  | ite c0 a b ihc iha ihb =>
    intro sc hsc hb hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have h0 := ihc sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1.1
    have h1 := iha sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1.2
    have h2 := ihb sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
    simp only [Term.bp, Term.fl, Term.s1, Term.hasPrime, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2,
      Bool.and_self, and_self]
  | letE x v b ihv ihb =>
    intro sc hsc hb hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have hx : π.B x := hb x (by simp [Term.binders])
    have h1 := ihv sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
    have h2 := ihb ((x, Val.int 0) :: sc)
      (fun z hz => by
        rcases List.mem_cons.mp hz with h | h
        · exact h ▸ hx
        · exact hsc z h)
      (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
    simp only [Term.bp, Term.fl, Term.s1, Term.hasPrime, h1.1, h1.2, Bool.true_and]
    exact ⟨h2.1, congrArg (fun y => v.hasPrime || y) h2.2⟩
  | range lo hi iha ihb =>
    intro sc hsc hb hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have h1 := iha sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
    have h2 := ihb sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
    simp only [Term.bp, Term.fl, Term.s1, Term.hasPrime, h1.1, h1.2, h2.1, h2.2, Bool.and_self,
      and_self]
  | setCons e r iha ihb =>
    intro sc hsc hb hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have h1 := iha sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
    have h2 := ihb sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
    simp only [Term.bp, Term.fl, Term.s1, Term.hasPrime, h1.1, h1.2, h2.1, h2.2, Bool.and_self,
      and_self]
  | quant all x dom body iha ihb =>
    intro sc hsc hb hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have hx : π.B x := hb x (by simp [Term.binders])
    have h1 := iha sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
    have h2 := ihb ((x, Val.int 0) :: sc)
      (fun z hz => by
        rcases List.mem_cons.mp hz with h | h
        · exact h ▸ hx
        · exact hsc z h)
      (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
    simp only [Term.bp, Term.fl, Term.s1, Term.hasPrime, h1.1, h1.2, Bool.true_and]
    exact ⟨h2.1, congrArg (fun y => dom.hasPrime || y) h2.2⟩

/-- S1, THE STATEMENTS. For a project of stage S1 that `flatten` accepts: the statements of
the entry and of each copy (an action, the `step` block) have in the flat project the same
paths: the same guards, the same writes on the flat states, the same steps under their flat
names. -/
theorem s1_statements {p q : Project} (h : flatten p = .ok q) :
    ∃ e plans, p.files.filter (·.name == p.entry) = [e] ∧ plan p e = .ok plans ∧
      q = { files := [flatOf true {} p e plans], entry := e.name } ∧
      (stageS1 e plans = true →
        ∀ (n : Nat) (c : Ctx) (π : Pass), Known e plans c π →
          ∀ (stmts : List Stmt) (sc : Scope) (s : St) (part : Part),
            (∀ z, z ∈ keys sc → π.B z) → (∀ z, z ∈ stmtsBinders stmts → π.B z) →
            stmtsS1 (okW c π.oki) π.okc (keys sc) stmts = true →
            AgreeF (List.map mapPart) (exec (refWorld p e plans) n c sc stmts s part)
              (exec (flatWorld p e plans) n (flatCtx [flatOf true {} p e plans])
                (mapSc π.β sc)
                (flStmts π.r (keys (mapSc π.β sc)) (bpStmts π.β (keys sc) stmts)) s
                (mapPart part))) := by
  obtain ⟨e, plans, he, hp, hn, hq⟩ := flatten_parts h
  exact ⟨e, plans, he, hp, hq, fun hS n c π hk =>
    exec_sim (flatten_copy hp hn hS (plan_closed hp)) n c π hk⟩

/-- A FORMULA THAT READS NO STEP, for a linked copy: the flat formula has no primed name,
and in each state it has the truth of the formula in the copy. -/
theorem state_formula_copy {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hc : Copy K w w' fs c π) (tm : Term) (hb : ∀ z, z ∈ tm.binders → π.B z)
    (hs : tm.s1 (okW c π.oki) [] = true) (hpr : tm.hasPrime = false) :
    isStep w.proj c.files tm = false ∧
      isStep w'.proj fs ((tm.bp π.β []).fl π.r []) = false ∧
      ∀ (n : Nat) (m : Mode) (s t : St),
        Agree ((reading w n c [] tm).rd m s t)
          ((reading w' n (flatCtx fs) [] ((tm.bp π.β []).fl π.r [])).rd m s t) := by
  have ht : ((tm.bp π.β []).fl π.r []).s1 (okS (flatCtx fs)) [] = true ∧
      ((tm.bp π.β []).fl π.r []).hasPrime = tm.hasPrime :=
    tr_s1 hc tm [] (fun z hz => by simp [keys] at hz) hb hs
  have ht2 : ((tm.bp π.β []).fl π.r []).hasPrime = false := by
    have := ht.2
    rw [hpr] at this
    exact this
  refine ⟨?_, ?_, fun n m s t => ?_⟩
  · simp only [isStep, primT_g w.proj c.files _ (static_copy hc) tm [] hs,
      namedT_g w.proj c.files _ (static_copy hc) deepFuel tm [] hs, hpr, Bool.or_self]
  · have h1 := primT_s1 w'.proj (flatCtx fs) _ [] ht.1
    have h2 := namedT_s1 w'.proj (flatCtx fs) deepFuel _ [] ht.1
    rw [ht2] at h1
    simp only [isStep]
    exact (Bool.or_eq_false_iff).mpr ⟨h1, h2⟩
  · cases n with
    | zero =>
      simp only [reading]
      exact AgreeR.err _ _
    | succ n =>
      rw [reading_state_g _ n c _ (static_copy hc) [] tm hs hpr,
        reading_state _ n (flatCtx fs) [] _ ht.1 ht2]
      simp only [RF.rd]
      exact Agree.bind (eval_ctx hc n termFuel [] s s tm (fun z hz => by simp [keys] at hz)
        hb hs) (fun _ => Agree.rfl)

/-! ## A state invariant of a copy stays a state invariant -/

/-- A property of a file, in `kinds`. -/
theorem kinds_prop (f : File) (pr : Property) (h : pr ∈ f.props) :
    (pr.name, DeclKind.prop pr) ∈ f.kinds :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨pr, h, rfl⟩)))

/-- THE WALK OF `step_names` ON A FORMULA THAT READS NO STEP gives "no step": a bound name
is no read of a step name (the binder pass gave it its new name and the walk knows the
bound names), and a state is no step name. -/
theorem stepT_s1 (c : Ctx) (β : String → String) (acc : List String)
    (hacc : ∀ x, okS c [] x = true → x ∉ acc) : ∀ (tm : Term) (bs : List String),
      tm.s1 (okS c) bs = true → tm.hasPrime = false →
      stepT true acc (bs.map β) (tm.bp β bs) = false := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs hp
    simp only [Term.hasPrime] at hp
    subst hp
    simp only [Term.s1] at hs
    have hpath : path = [] := by
      rcases (Bool.or_eq_true _ _).mp hs with h | h
      · simp only [Bool.and_eq_true] at h
        exact List.isEmpty_iff.mp h.1.1
      · exact okS_nil h
    subst hpath
    by_cases hm : x ∈ bs
    · have hm' : β x ∈ bs.map β := List.mem_map.mpr ⟨x, hm, rfl⟩
      simp [Term.bp, stepT, hm, hm']
    · have hok : okS c [] x = true := by
        rcases (Bool.or_eq_true _ _).mp hs with h | h
        · simp only [Bool.and_eq_true] at h
          exact absurd (by simpa using h.2) hm
        · exact h
      simp [Term.bp, stepT, hm, hacc x hok]
  | call path x args => intro bs hs; simp [Term.s1] at hs
  | enabled path x args => intro bs hs; simp [Term.s1] at hs
  | refuse r => intro bs hs; simp [Term.s1] at hs
  | unreachable r => intro bs hs; simp [Term.s1] at hs
  | int v => intro bs _ _; rfl
  | bool b => intro bs _ _; rfl
  | setNil => intro bs _ _; rfl
  | un op a ih =>
    intro bs hs hp
    simp only [Term.s1] at hs
    simp only [Term.hasPrime] at hp
    simp only [Term.bp, stepT, ih bs hs hp]
  | bin op a b iha ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.hasPrime, Bool.or_eq_false_iff] at hp
    simp only [Term.bp, stepT, iha bs hs.1 hp.1, ihb bs hs.2 hp.2, Bool.or_self]
  | ite c0 a b ihc iha ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.hasPrime, Bool.or_eq_false_iff] at hp
    simp only [Term.bp, stepT, ihc bs hs.1.1 hp.1.1, iha bs hs.1.2 hp.1.2, ihb bs hs.2 hp.2,
      Bool.or_self]
  | letE x v b ihv ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.hasPrime, Bool.or_eq_false_iff] at hp
    have h2 := ihb (x :: bs) hs.2 hp.2
    simp only [List.map_cons] at h2
    simp only [Term.bp, stepT, ihv bs hs.1 hp.1, h2, Bool.or_self]
  | range lo hi iha ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.hasPrime, Bool.or_eq_false_iff] at hp
    simp only [Term.bp, stepT, iha bs hs.1 hp.1, ihb bs hs.2 hp.2, Bool.or_self]
  | setCons e r iha ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.hasPrime, Bool.or_eq_false_iff] at hp
    simp only [Term.bp, stepT, iha bs hs.1 hp.1, ihb bs hs.2 hp.2, Bool.or_self]
  | quant all x dom body iha ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.hasPrime, Bool.or_eq_false_iff] at hp
    have h2 := ihb (x :: bs) hs.2 hp.2
    simp only [List.map_cons] at h2
    simp only [Term.bp, stepT, iha bs hs.1 hp.1, h2, Bool.or_self]

/-- What the walk of `step_names` keeps: the property `bad` is no step name, and each step
name is an action or a property of the file. -/
def StepInv (m : File) (bad : String) (acc : List String) : Prop :=
  bad ∉ acc ∧ ∀ x, x ∈ acc →
    (∃ a, a ∈ m.actions ∧ a.name = x) ∨ (∃ q, q ∈ m.props ∧ q.name = x)

/-- A STATE INVARIANT IS NO STEP NAME: a property of the template whose body is a formula of
stage S1 with no primed name is not in `stepNames` of the template after the binder pass.
So it gets no frame. -/
theorem stepNames_not (m : File) (c : Ctx) (hcf : ∀ x, c.find x = findDecl [m] x)
    (hN : m.allNames.Nodup) (pr : Property) (hpr : pr ∈ m.props)
    (hs : pr.body.s1 (okS c) [] = true) (hp : pr.body.hasPrime = false) :
    pr.name ∉ stepNames true (bpFile m) := by
  have hstate : ∀ acc : List String, (∀ x, x ∈ acc →
      (∃ a, a ∈ m.actions ∧ a.name = x) ∨ (∃ q, q ∈ m.props ∧ q.name = x)) →
      ∀ x, okS c [] x = true → x ∉ acc := by
    intro acc hacc x hx hmem
    obtain ⟨d, hd⟩ := okS_state hx
    rw [hcf] at hd
    rcases hacc x hmem with ⟨a, ha, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [find_of_mem m a.name (.action a) hN (kinds_action m a ha)] at hd
      cases hd
    · rw [find_of_mem m q.name (.prop q) hN (kinds_prop m q hq)] at hd
      cases hd
  have hfold : ∀ (qs : List Property), (∀ q, q ∈ qs → q ∈ m.props) → ∀ acc,
      StepInv m pr.name acc →
      StepInv m pr.name ((qs.map (bpProp (bName m.declNames))).foldl (fun acc q =>
        if q.kind == .invariant && !acc.contains q.name && stepT true acc [] q.body
        then acc ++ [q.name] else acc) acc) := by
    intro qs
    induction qs with
    | nil => intro _ acc h; exact h
    | cons q qs ih =>
      intro hq acc hacc
      simp only [List.map_cons, List.foldl_cons]
      refine ih (fun x hx => hq x (by simp [hx])) _ ?_
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        have hqm : q ∈ m.props := hq q (by simp)
        have hne : q.name ≠ pr.name := by
          intro hqn
          have e1 := find_of_mem m q.name (.prop q) hN (kinds_prop m q hqm)
          have e2 := find_of_mem m pr.name (.prop pr) hN (kinds_prop m pr hpr)
          rw [hqn, e2] at e1
          have hqp : pr = q := by
            cases e1
            rfl
          subst hqp
          have h0 := stepT_s1 c (bName m.declNames) acc (hstate acc hacc.2) pr.body [] hs hp
          have h1 : stepT true acc [] (pr.body.bp (bName m.declNames) []) = true := hcond.2
          simp only [List.map_nil] at h0
          rw [h0] at h1
          cases h1
        refine ⟨fun hmem => ?_, fun x hx => ?_⟩
        · rcases List.mem_append.mp hmem with h | h
          · exact hacc.1 h
          · have h' : pr.name = q.name := by simpa [bpProp] using h
            exact hne h'.symm
        · rcases List.mem_append.mp hx with h | h
          · exact hacc.2 x h
          · have h' : x = q.name := by simpa [bpProp] using h
            exact Or.inr ⟨q, hqm, h'.symm⟩
      · exact hacc
  have hiter : ∀ (n : Nat) acc, StepInv m pr.name acc →
      StepInv m pr.name (iter (stepRound true (bpFile m).props) n acc) := by
    intro n
    induction n with
    | zero => intro acc h; exact h
    | succ n ih =>
      intro acc h
      exact ih _ (hfold m.props (fun q hq => hq) acc h)
  have h0 : StepInv m pr.name ((bpFile m).actions.map (·.name)) := by
    refine ⟨fun hmem => ?_, fun x hx => ?_⟩
    · obtain ⟨a', ha', hn'⟩ := List.mem_map.mp hmem
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
      have e1 := find_of_mem m a.name (.action a) hN (kinds_action m a ha)
      have e2 := find_of_mem m pr.name (.prop pr) hN (kinds_prop m pr hpr)
      have hn'' : a.name = pr.name := hn'
      rw [hn'', e2] at e1
      cases e1
    · obtain ⟨a', ha', hn'⟩ := List.mem_map.mp hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
      exact Or.inl ⟨a, ha, hn'⟩
  exact (hiter _ _ h0).1

/-- S1, A FORMULA THAT READS NO STEP (the body of a state invariant or of a `reach`). For a
project of stage S1 that `flatten` accepts, and a formula of the entry or of a copy with no
primed name: the flat formula has no primed name (so the flat property is a state
invariant, not a step invariant), and in each state it has the truth of the formula in the
copy. -/
theorem s1_state_formula {p q : Project} (h : flatten p = .ok q) :
    ∃ e plans, p.files.filter (·.name == p.entry) = [e] ∧ plan p e = .ok plans ∧
      q = { files := [flatOf true {} p e plans], entry := e.name } ∧
      (stageS1 e plans = true →
        ∀ (c : Ctx) (π : Pass), Known e plans c π →
          ∀ (tm : Term), (∀ z, z ∈ tm.binders → π.B z) → tm.s1 (okW c π.oki) [] = true →
            tm.hasPrime = false →
            isStep p c.files tm = false ∧
            isStep q [flatOf true {} p e plans] ((tm.bp π.β []).fl π.r []) = false ∧
            ∀ (n : Nat) (m : Mode) (s t : St),
              Agree ((reading (refWorld p e plans) n c [] tm).rd m s t)
                ((reading (flatWorld p e plans) n (flatCtx [flatOf true {} p e plans]) []
                  ((tm.bp π.β []).fl π.r [])).rd m s t)) := by
  obtain ⟨e, plans, he, hp, hn, hq⟩ := flatten_parts h
  subst hq
  exact ⟨e, plans, he, hp, rfl, fun hS c π hk tm hb hs hpr =>
    state_formula_copy (flatten_copy hp hn hS (plan_closed hp) c π hk) tm hb hs hpr⟩

/-- A state invariant or a `reach` of the module of an instance is in the flat file the
property after the two passes, with no frame. -/
theorem flat_prop_inst (p : Project) (e : File) (plans : List Plan) (pl : Plan)
    (hpl : pl ∈ plans) (hargs : pl.args = []) (pr : Property) (hpr : pr ∈ pl.file.props)
    (hk : pr.kind = .invariant ∨ pr.kind = .reach)
    (hnot : pr.name ∉ stepNames true (bpFile pl.file)) :
    ({ name := flatName pl.inst.name pr.name, kind := pr.kind,
       body := (pr.body.bp (instPass pl).β []).fl (instPass pl).r [],
       goal := (pr.goal.bp (instPass pl).β []).fl (instPass pl).r [] } : Property) ∈
      (flatOf true {} p e plans).props := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨instFile true {} pl.inst.name pl.args pl.file, List.mem_map.mpr ⟨pl, hpl, rfl⟩, ?_⟩)
  rw [hargs]
  refine List.mem_map.mpr ⟨bpProp (bName pl.file.declNames) pr,
    List.mem_map.mpr ⟨pr, hpr, rfl⟩, ?_⟩
  rcases hk with hk | hk <;> simp [frameProp, bpProp, hnot, hk, instPass]

/-- WHAT STAGE S1 SAYS OF A STATE INVARIANT OF A COPY, for a rewrite `F`: the flat project
has under the flat name a property of the same kind whose body reads no step (the checker
judges it in each state, not on each step), and in each state the flat body has the truth
of the body in the copy. -/
def StatePropertyOk (F : Project → Except Refusal Project) : Prop :=
  ∀ p q, F p = .ok q → ∀ e plans, p.files.filter (·.name == p.entry) = [e] →
    plan p e = .ok plans → stageS1 e plans = true →
    ∀ pl, pl ∈ plans → ∀ pr, pr ∈ pl.file.props →
      (pr.kind = .invariant ∨ pr.kind = .reach) →
      (∀ z, z ∈ pr.body.binders → z ∈ pl.file.binders) →
      pr.body.s1 (okS (copyCtx e pl)) [] = true → pr.body.hasPrime = false →
      ∃ pr', findDecl q.files (flatName pl.inst.name pr.name) = .prop pr' ∧
        pr'.kind = pr.kind ∧ isStep q q.files pr'.body = false ∧
        ∀ (n : Nat) (m : Mode) (s t : St),
          Agree ((reading (refWorld p e plans) n (copyCtx e pl) [] pr.body).rd m s t)
            ((reading ⟨q, (layS1 e plans).map slotMap⟩ n (flatCtx q.files) [] pr'.body).rd m s t)

/-- S1, A STATE INVARIANT AND A `reach` OF A COPY: `flatten` satisfies `StatePropertyOk`.
The faulty rewrite does not (`Bad.lean`, `bad_scope_refuted`). -/
theorem s1_state_property : StatePropertyOk flatten := by
  intro p q h e plans he hplan hS pl hpl pr hpr hk hb hs hp
  obtain ⟨e', plans', he', hp', hn, hq⟩ := flatten_parts h
  have hee : e' = e := by
    rw [he] at he'
    exact (List.cons.inj he').1.symm
  subst hee
  have hpp : plans' = plans := by
    rw [hplan] at hp'
    exact (Except.ok.inj hp').symm
  subst hpp
  subst hq
  have hcopy := flatten_copy hplan hn hS (plan_closed hplan) (copyCtx e' pl) (instPass pl)
    (Or.inr ⟨pl, hpl, rfl, rfl⟩)
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨hfN, _⟩, hpls⟩, _⟩, _⟩ := hn'
  have hplN := (hpls pl hpl).1.1
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  have hargs := (hS'.1.2 pl hpl).1.1.1
  have hnot := stepNames_not pl.file (copyCtx e' pl) (fun _ => rfl) hplN pr hpr hs hp
  have hmem := flat_prop_inst p e' plans' pl hpl hargs pr hpr hk hnot
  have hfind := find_of_mem _ _ _ hfN (kinds_prop _ _ hmem)
  obtain ⟨_, h2, h3⟩ := state_formula_copy hcopy pr.body hb (s1_wide hs) hp
  exact ⟨_, hfind, rfl, h2, h3⟩

end Talia.Ref
