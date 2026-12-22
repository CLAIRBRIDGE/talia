import Talia.Ref.Steps

/-!
# Stage S2: a test of an action of the own module by name

Limit first. This file widens the names of the stage by ONE class: an action with no
parameter of the own module, read as a value (`go`). It does not cover a test with arguments
(`add(2)`), a test of an action of an instance (`a.go`) or a read of a step invariant by name.

- `okAct`, `okX`: the names. `Term.s1` stays as it is: `eval_sim` holds for each class of names
  with `RenOk` and one read lemma per name.
- `Term.stepC`: "reads a step": a primed name, or a free name that is an action of the
  context. A bound name is no action (fault 4).
- `exec_sim2`: `exec_sim` with one depth for each side.
- `CopyA`: what links a copy to the flat module, with the facts on its actions as names.
- `act_read_sim`: the test of an action in the copy agrees with the test of the flat action:
  the same paths (`exec_sim2`), the same next state (`applyLoop_agree`).
- `eval_ctxA`, `whole_simA`, `tr_x`, `s1_down`, `stepT_x`: what `tw_reading` needs.
-/

namespace Talia.Ref

/-! ## The names of the stage with the actions -/

/-- A name is an action of the template of a context. -/
def isAct (c : Ctx) (x : String) : Bool :=
  match c.find x with
  | .action _ => true
  | _ => false

/-- AN ACTION WITH NO PARAMETER OF THE OWN MODULE, read by its name: a test of the action. -/
def okAct (c : Ctx) : Path → String → Bool := fun path x =>
  path.isEmpty && (match c.find x with
    | .action a => a.params.isEmpty
    | _ => false)

/-- THE NAMES THAT A TERM OF A CONTEXT MAY READ, WITH THE TESTS OF ACTIONS: a state of its
own module, a state of one of its instances by a path (`okW`), or an action with no parameter
of its own module (`okAct`). -/
def okX (c : Ctx) (oki : Path → String → Bool) : Path → String → Bool := fun path x =>
  okW c oki path x || okAct c path x

/-- The names of the flat module: its states and its actions with no parameter. -/
abbrev okF (fs : List File) : Path → String → Bool := okX (flatCtx fs) (fun _ _ => false)

/-- A name of the wider stage is a name of stage S1 or an action. -/
theorem okX_cases {c : Ctx} {oki : Path → String → Bool} {path : Path} {x : String}
    (h : okX c oki path x = true) : okW c oki path x = true ∨ okAct c path x = true := by
  simpa [okX] using h

/-- A name of stage S1 is a name of the wider stage. -/
theorem okX_of_W {c : Ctx} {oki : Path → String → Bool} {path : Path} {x : String}
    (h : okW c oki path x = true) : okX c oki path x = true := by
  simp [okX, h]

/-- An action with no parameter is a name of the wider stage. -/
theorem okX_of_act {c : Ctx} {oki : Path → String → Bool} {path : Path} {x : String}
    (h : okAct c path x = true) : okX c oki path x = true := by
  simp [okX, h]

/-- An action is read with no path. -/
theorem okAct_nil {c : Ctx} {path : Path} {x : String} (h : okAct c path x = true) :
    path = [] := by
  simp only [okAct, Bool.and_eq_true] at h
  exact List.isEmpty_iff.mp h.1

/-- A name of the wider stage of a context that reads no instance has no path. -/
theorem okX_nil {c : Ctx} {path : Path} {x : String}
    (h : okX c (fun _ _ => false) path x = true) : path = [] := by
  simp only [okX, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact okS_nil (okW_none h1)
  · exact okAct_nil h2

/-- An action of the stage, by its declaration. -/
theorem okAct_action {c : Ctx} {x : String} (h : okAct c [] x = true) :
    ∃ a, c.find x = .action a ∧ a.params = [] := by
  cases hf : c.find x with
  | action a =>
    refine ⟨a, rfl, ?_⟩
    simpa [okAct, hf] using h
  | _ => simp [okAct, hf] at h

/-- A term of stage S1 is a term of the wider stage. -/
theorem s1_wideX {c : Ctx} {oki : Path → String → Bool} {tm : Term} {bs : List String}
    (h : tm.s1 (okW c oki) bs = true) : tm.s1 (okX c oki) bs = true :=
  s1_mono (fun _ _ hx => okX_of_W hx) tm bs h

/-- A TERM READS A STEP, by the declarations of its context alone: it reads a primed name, or
a free name that is an action of the context. `bs` holds the bound names: a bound name is a
value, no action. For a term of the
stage this is `primT` of the reference (`primT_x`). -/
def Term.stepC (c : Ctx) : List String → Term → Bool
  | bs, .ref path x primed => primed || (path.isEmpty && !bs.contains x && isAct c x)
  | bs, .un _ a => a.stepC c bs
  | bs, .bin _ a b => a.stepC c bs || b.stepC c bs
  | bs, .ite cnd a b => cnd.stepC c bs || a.stepC c bs || b.stepC c bs
  | bs, .letE x v b => v.stepC c bs || b.stepC c (x :: bs)
  | bs, .range lo hi => lo.stepC c bs || hi.stepC c bs
  | bs, .setCons e r => e.stepC c bs || r.stepC c bs
  | bs, .quant _ x dom body => dom.stepC c bs || body.stepC c (x :: bs)
  | _, _ => false

/-- EACH NAME THAT THE WIDER STAGE READS IS A STATE OR AN ACTION, by the templates alone. -/
def StaticOk2 (p : Project) (files : List File) (ok : Path → String → Bool) : Prop :=
  ∀ path x, ok path x = true →
    (∃ d, lookupStatic p files path x = .state d) ∨ (∃ a, lookupStatic p files path x = .action a)

/-- A context whose names are states by the templates alone. -/
theorem static2_of {p : Project} {files : List File} {ok : Path → String → Bool}
    (h : StaticOk p files ok) : StaticOk2 p files ok := fun path x hok => Or.inl (h path x hok)

/-- The own states and the own actions of a context, by the templates alone. -/
theorem static2_own (p : Project) (c : Ctx) : StaticOk2 p c.files (okX c (fun _ _ => false)) := by
  intro path x hok
  rcases okX_cases hok with h1 | h2
  · exact Or.inl (static_own p c path x (okW_none h1))
  · have hp := okAct_nil h2
    subst hp
    obtain ⟨a, ha, _⟩ := okAct_action h2
    refine Or.inr ⟨a, ?_⟩
    simp only [lookupStatic, List.map_nil, tmplAt]
    exact ha

/-- Each name that a linked copy reads at the wider stage, by the templates alone. -/
theorem static2_copy {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hc : Copy K w w' fs c π) : StaticOk2 w.proj c.files (okX c π.oki) := by
  intro path x hok
  rcases okX_cases hok with h1 | h2
  · exact Or.inl (static_copy hc path x h1)
  · have hp := okAct_nil h2
    subst hp
    obtain ⟨a, ha, _⟩ := okAct_action h2
    refine Or.inr ⟨a, ?_⟩
    simp only [lookupStatic, List.map_nil, tmplAt]
    exact ha

/-- FOR A TERM OF THE WIDER STAGE whose names have no path, "reads a step in its own text"
(`primT` of the reference) is `Term.stepC`. -/
theorem primT_x (p : Project) (c : Ctx) (ok : Path → String → Bool)
    (hnil : ∀ path x, ok path x = true → path = []) : ∀ (tm : Term) (bs : List String),
    tm.s1 ok bs = true → primT p c.files bs tm = tm.stepC c bs := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs
    have hpath : path = [] := by
      simp only [Term.s1, Bool.or_eq_true, Bool.and_eq_true] at hs
      rcases hs with h | h
      · exact List.isEmpty_iff.mp h.1.1
      · exact hnil path x h
    subst hpath
    by_cases hm : x ∈ bs
    · cases primed <;> cases hq : findDecl c.files x <;>
        simp [primT, Term.stepC, isAct, Ctx.find, hm, hq]
    · cases primed <;> cases hq : findDecl c.files x <;>
        simp [primT, Term.stepC, isAct, lookupStatic, tmplAt, Ctx.find, hm, hq]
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
    simp only [primT, Term.stepC, ih bs hs]
  | bin op a b iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, iha bs hs.1, ihb bs hs.2]
  | ite c0 a b ihc iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, ihc bs hs.1.1, iha bs hs.1.2, ihb bs hs.2]
  | letE x v b ihv ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, ihv bs hs.1, ihb (x :: bs) hs.2]
  | range lo hi iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, iha bs hs.1, ihb bs hs.2]
  | setCons e r iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, iha bs hs.1, ihb bs hs.2]
  | quant all x dom body iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, iha bs hs.1, ihb (x :: bs) hs.2]

/-- A PART THAT READS NO STEP IS A TERM OF STAGE S1 with no primed name: in a term of the
wider stage that reads no step, each name of an action is bound. -/
theorem s1_down (c : Ctx) (oki : Path → String → Bool) : ∀ (tm : Term) (bs : List String),
    tm.s1 (okX c oki) bs = true → tm.stepC c bs = false →
    tm.s1 (okW c oki) bs = true ∧ tm.hasPrime = false := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs hp
    simp only [Term.stepC, Bool.or_eq_false_iff] at hp
    obtain ⟨hpr, hp2⟩ := hp
    subst hpr
    refine ⟨?_, rfl⟩
    simp only [Term.s1, Bool.or_eq_true] at hs ⊢
    rcases hs with h | h
    · exact Or.inl h
    · rcases okX_cases h with h1 | h2
      · exact Or.inr h1
      · refine Or.inl ?_
        have hpth := okAct_nil h2
        subst hpth
        obtain ⟨a, ha, _⟩ := okAct_action h2
        by_cases hm : x ∈ bs
        · simp [hm]
        · simp [isAct, ha, hm] at hp2
  | call path x args => intro bs hs; simp [Term.s1] at hs
  | enabled path x args => intro bs hs; simp [Term.s1] at hs
  | refuse r => intro bs hs; simp [Term.s1] at hs
  | unreachable r => intro bs hs; simp [Term.s1] at hs
  | int v => intro bs _ _; exact ⟨rfl, rfl⟩
  | bool b => intro bs _ _; exact ⟨rfl, rfl⟩
  | setNil => intro bs _ _; exact ⟨rfl, rfl⟩
  | un op a ih =>
    intro bs hs hp
    simp only [Term.s1] at hs
    simp only [Term.stepC] at hp
    simpa only [Term.s1, Term.hasPrime] using ih bs hs hp
  | bin op a b iha ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Bool.or_eq_false_iff] at hp
    have h1 := iha bs hs.1 hp.1
    have h2 := ihb bs hs.2 hp.2
    simp only [Term.s1, Term.hasPrime, h1.1, h1.2, h2.1, h2.2, Bool.and_self, Bool.or_self,
      and_self]
  | ite c0 a b ihc iha ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Bool.or_eq_false_iff] at hp
    have h0 := ihc bs hs.1.1 hp.1.1
    have h1 := iha bs hs.1.2 hp.1.2
    have h2 := ihb bs hs.2 hp.2
    simp only [Term.s1, Term.hasPrime, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, Bool.and_self,
      Bool.or_self, and_self]
  | letE x v b ihv ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Bool.or_eq_false_iff] at hp
    have h1 := ihv bs hs.1 hp.1
    have h2 := ihb (x :: bs) hs.2 hp.2
    simp only [Term.s1, Term.hasPrime, h1.1, h1.2, h2.1, h2.2, Bool.and_self, Bool.or_self,
      and_self]
  | range lo hi iha ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Bool.or_eq_false_iff] at hp
    have h1 := iha bs hs.1 hp.1
    have h2 := ihb bs hs.2 hp.2
    simp only [Term.s1, Term.hasPrime, h1.1, h1.2, h2.1, h2.2, Bool.and_self, Bool.or_self,
      and_self]
  | setCons e r iha ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Bool.or_eq_false_iff] at hp
    have h1 := iha bs hs.1 hp.1
    have h2 := ihb bs hs.2 hp.2
    simp only [Term.s1, Term.hasPrime, h1.1, h1.2, h2.1, h2.2, Bool.and_self, Bool.or_self,
      and_self]
  | quant all x dom body iha ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Bool.or_eq_false_iff] at hp
    have h1 := iha bs hs.1 hp.1
    have h2 := ihb (x :: bs) hs.2 hp.2
    simp only [Term.s1, Term.hasPrime, h1.1, h1.2, h2.1, h2.2, Bool.and_self, Bool.or_self,
      and_self]

/-- A term of stage S1 reads a step exactly when it reads a primed name: no name of the
stage is an action. -/
theorem stepC_s1 (c : Ctx) : ∀ (tm : Term) (bs : List String), tm.s1 (okS c) bs = true →
    tm.stepC c bs = tm.hasPrime := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs
    simp only [Term.s1, Bool.or_eq_true, Bool.and_eq_true] at hs
    rcases hs with h | h
    · have hm : x ∈ bs := by simpa using h.2
      simp [Term.stepC, Term.hasPrime, hm]
    · have hp := okS_nil h
      subst hp
      obtain ⟨d, hd⟩ := okS_state h
      simp [Term.stepC, Term.hasPrime, isAct, hd]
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
    simp only [Term.stepC, Term.hasPrime, ih bs hs]
  | bin op a b iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Term.hasPrime, iha bs hs.1, ihb bs hs.2]
  | ite c0 a b ihc iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Term.hasPrime, ihc bs hs.1.1, iha bs hs.1.2, ihb bs hs.2]
  | letE x v b ihv ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Term.hasPrime, ihv bs hs.1, ihb (x :: bs) hs.2]
  | range lo hi iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Term.hasPrime, iha bs hs.1, ihb bs hs.2]
  | setCons e r iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Term.hasPrime, iha bs hs.1, ihb bs hs.2]
  | quant all x dom body iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.stepC, Term.hasPrime, iha bs hs.1, ihb (x :: bs) hs.2]

/-- A term whose names are states and actions reads no step invariant by name. -/
theorem namedT_g2 (p : Project) (files : List File) (ok : Path → String → Bool)
    (hst : StaticOk2 p files ok) : ∀ (n : Nat) (tm : Term) (bs : List String),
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
        rcases hst path x hok with ⟨d, hl⟩ | ⟨d, hl⟩ <;> simp [namedT, hl]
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

/-- A term whose names are states and actions passes the check on reads by name in the scope of
a binder of a step value: it reads no property by name. -/
theorem atomOk_g2 (p : Project) (files : List File) (ok : Path → String → Bool)
    (hst : StaticOk2 p files ok) : ∀ (tm : Term) (bs : List String),
    tm.s1 ok bs = true → atomOk p files bs tm = true := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs
    simp only [Term.s1] at hs
    cases hok : ok path x with
    | true =>
      rcases hst path x hok with ⟨d, hl⟩ | ⟨d, hl⟩ <;> simp [atomOk, hl]
    | false =>
      simp only [hok, Bool.or_false, Bool.and_eq_true] at hs
      obtain ⟨⟨hp, _⟩, hc⟩ := hs
      have hm : x ∈ bs := by simpa using hc
      simp [atomOk, hp, hm]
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
    simp only [atomOk, ih bs hs]
  | bin op a b iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [atomOk, iha bs hs.1, ihb bs hs.2, Bool.and_self]
  | ite c0 a b ihc iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [atomOk, ihc bs hs.1.1, iha bs hs.1.2, ihb bs hs.2, Bool.and_self]
  | letE x v b ihv ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [atomOk, ihv bs hs.1, ihb (x :: bs) hs.2, Bool.and_self]
  | range lo hi iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [atomOk, iha bs hs.1, ihb bs hs.2, Bool.and_self]
  | setCons e r iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [atomOk, iha bs hs.1, ihb bs hs.2, Bool.and_self]
  | quant all x dom body iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [atomOk, iha bs hs.1, ihb (x :: bs) hs.2, Bool.and_self]

/-- A name that is an action is an action of the file. -/
theorem find_action (f : File) (x : String) (d : Action) (h : findDecl [f] x = .action d) :
    d ∈ f.actions ∧ d.name = x := by
  have hmem : DeclKind.action d ∈ (f.kinds.filter (·.1 == x)).map (·.2) := by
    rw [← declsNamed_kinds]
    unfold findDecl at h
    split at h
    · cases h
    · rename_i d0 hd0
      rw [hd0, h]
      simp
    · cases h
  obtain ⟨q, hq, hq2⟩ := List.mem_map.mp hmem
  have hq' := List.mem_filter.mp hq
  have hk := hq'.1
  simp only [File.kinds, List.mem_append, List.mem_map] at hk
  rcases hk with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;>
    obtain ⟨d0, hd0, rfl⟩ := h
  all_goals cases hq2
  exact ⟨hd0, by simpa using hq'.2⟩


/-- `unchanged` of a list of states reads a step. -/
theorem unch_stepC (c : Ctx) (bs : List String) : ∀ ys : List String, ys ≠ [] →
    (unchOf ys).stepC c bs = true
  | [], h => absurd rfl h
  | [y], _ => by simp [unchOf, Term.stepC]
  | y :: y2 :: rest, _ => by
    rw [unchOf_cons]
    simp [Term.stepC]

/-- "Is a step formula" for a term of the wider stage whose names have no path. -/
theorem isStep_x (p : Project) (c : Ctx) (ok : Path → String → Bool)
    (hnil : ∀ path x, ok path x = true → path = []) (hst : StaticOk2 p c.files ok) (tm : Term)
    (hs : tm.s1 ok [] = true) : isStep p c.files tm = tm.stepC c [] := by
  simp only [isStep, primT_x p c ok hnil tm [] hs, namedT_g2 p c.files ok hst deepFuel tm [] hs,
    Bool.or_false]

/-! ## The shapes of `reading` -/

/-- THE READING OF A PART THAT READS NO STEP is one read of a state. -/
theorem reading_st (w : World) (n : Nat) (c : Ctx) (sc : Scope) (tm : Term)
    (h1 : primT w.proj c.files (keys sc) tm = false)
    (h2 : namedT w.proj deepFuel c.files (keys sc) tm = false) :
    reading w (n + 1) c sc tm =
      .st (fun s => eval .scopeFirst (decls w n c) termFuel sc s s tm >>= asBool) := by
  simp only [reading, h1, h2, Bool.not_false, Bool.and_self, ↓reduceIte]

/-- THE READING OF A NAME THAT READS A STEP (a primed name, or the name of an action: a test
of the action) is one step formula with the frame of the context. -/
theorem reading_ref (w : World) (n : Nat) (c : Ctx) (sc : Scope) (path : Path) (x : String)
    (primed : Bool) (h1 : primT w.proj c.files (keys sc) (.ref path x primed) = true)
    (h2 : namedT w.proj deepFuel c.files (keys sc) (.ref path x primed) = false) :
    reading w (n + 1) c sc (.ref path x primed) =
      .atom (frame w n c)
        (fun s t => eval .scopeFirst (decls w n c) termFuel sc s t (.ref path x primed) >>=
          asBool) := by
  cases primed with
  | true =>
    simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | false =>
    have hl : ∃ a, lookupStatic w.proj c.files path x = .action a := by
      cases hq : lookupStatic w.proj c.files path x with
      | action a => exact ⟨a, rfl⟩
      | _ => simp [primT, hq] at h1
    obtain ⟨a, hl⟩ := hl
    simp only [reading, h1, h2, hl, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]

/-! ## The statements, with one depth for each side -/

/-- A failure of `exec` for depth. -/
theorem deep_stmts : "depth: the statements are too deep" ∈ deepMsgs := by simp [deepMsgs]

/-- THE STATEMENTS of a copy after the two passes, in the flat module, WITH ONE DEPTH FOR EACH
SIDE: the same paths, with the writes on the flat states and the steps under their flat names
(`exec_sim` with two depths; a test of an action in a walked formula runs at two depths). -/
theorem exec_sim2 {K : Ctx → Pass → Prop} {w w' : World} {fs : List File}
    (hK : ∀ c π, K c π → Copy K w w' fs c π) :
    ∀ (n n' : Nat) (c : Ctx) (π : Pass), K c π → ∀ (stmts : List Stmt) (sc : Scope) (s : St)
      (p : Part), (∀ z, z ∈ keys sc → π.B z) → (∀ z, z ∈ stmtsBinders stmts → π.B z) →
      stmtsS1 (okW c π.oki) π.okc (keys sc) stmts = true →
      AgreeF (List.map mapPart) (exec w n c sc stmts s p)
        (exec w' n' (flatCtx fs) (mapSc π.β sc)
          (flStmts π.r (keys (mapSc π.β sc)) (bpStmts π.β (keys sc) stmts)) s (mapPart p)) := by
  intro n
  induction n with
  | zero =>
    intro n' c π _ stmts sc s p _ _ _
    simp only [exec]
    exact AgreeR.deepL deep_stmts _
  | succ n ih =>
    intro n' c π hk stmts sc s p hsc hb hs
    have hc := hK c π hk
    cases n' with
    | zero =>
      simp only [exec]
      exact AgreeR.deepR deep_stmts _
    | succ n' =>
      cases stmts with
      | nil =>
        simp only [exec, bpStmts, flStmts]
        exact AgreeR.ok rfl
      | cons st rest =>
        simp only [stmtsS1, Bool.and_eq_true] at hs
        have hbr : ∀ z, z ∈ stmtsBinders rest → π.B z :=
          fun z hz => hb z (by simp [stmtsBinders, hz])
        have hbs : ∀ z, z ∈ stmtBinders st → π.B z :=
          fun z hz => hb z (by simp [stmtsBinders, hz])
        cases st with
        | assert nm e => simp [stmtS1] at hs
        | refuse r' => simp [stmtS1] at hs
        | require e =>
          simp only [stmtS1, bindAfter] at hs
          simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter]
          refine alive_split p ?_
          exact Agree.bind (Agree.bind (eval_ctx2 hc n n' termFuel sc s s e hsc
              (fun z hz => hbs z (by simpa [stmtBinders] using hz)) hs.1) (fun _ => Agree.rfl))
            (fun b => AgreeR.cond b (ih n' c π hk rest sc s p hsc hbr hs.2) (AgreeR.ok rfl))
        | letS x e =>
          simp only [stmtS1, bindAfter] at hs
          simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter]
          refine alive_split p ?_
          exact Agree.bind (eval_ctx2 hc n n' termFuel sc s s e hsc
              (fun z hz => hbs z (by simp [stmtBinders, hz])) hs.1)
            (fun v => ih n' c π hk rest ((x, v) :: sc) s p
              (fun z hz => by
                rcases List.mem_cons.mp hz with h | h
                · exact h ▸ hbs x (by simp [stmtBinders])
                · exact hsc z h)
              hbr hs.2)
        | next ws =>
          simp only [stmtS1, bindAfter] at hs
          simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter, List.map_map]
          refine alive_split p ?_
          refine AgreeR.bind (mapM_agree _ mapWrite _ _ ws (fun wr hwr => ?_))
            (fun vals vals' hv => ?_)
          · have hw := List.all_eq_true.mp hs.1 wr hwr
            simp only [Bool.and_eq_true] at hw
            have hw1 := okW_own hw.1
            obtain ⟨d, hd⟩ := okS_state hw1
            obtain ⟨d', hd', hdk⟩ := hc.stateq wr.1 hw1
            simp only [Function.comp, hc.target, hd, hd']
            exact Agree.bind (by rw [hdk d hd]; exact Agree.rfl) (fun _ => Agree.bind (Agree.bind
              (eval_ctx2 hc n n' termFuel sc s s wr.2 hsc
                (fun z hz => hbs z (by
                  simp only [stmtBinders]
                  exact List.mem_flatMap.mpr ⟨wr, hwr, hz⟩)) hw.2)
              (fun _ => Agree.rfl)) (fun v => AgreeR.ok rfl))
          · subst hv
            have h := ih n' c π hk rest sc s { p with writes := p.writes ++ vals } hsc hbr hs.2
            simpa only [mapPart, List.map_append] using h
        | call path a args =>
          simp only [stmtS1, bindAfter, Bool.and_eq_true] at hs
          obtain ⟨hpl, c', π', act, hk', hdesc, hfa, hfq, hcal, hBp, hBb, hS⟩ :=
            hc.call path a hs.1.1
          simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter,
            path_bp_plain _ _ path hpl, hcal]
          refine alive_split p ?_
          rw [resolvePath_plain .scopeFirst _ sc s s path hpl,
            atomsInt_sim hc.renok.inj s s sc hsc args hs.1.2]
          simp only [resolvePath, pure_bind]
          refine Agree.bind Agree.rfl (fun argv => ?_)
          rcases hdesc n with hd | ⟨e, he, hd⟩
          · rw [hd]
            cases n with
            | zero =>
              simp only [descend] at hd
              cases hd
            | succ m =>
              cases n' with
              | zero =>
                simp only [descend]
                exact AgreeR.deepR deep_insts _
              | succ m' =>
                simp only [descend, pure_bind, hfa, hfq, List.length_map]
                cases hl : (act.params.length != argv.length) with
                | true =>
                  simp only [↓reduceIte]
                  exact AgreeR.err _ _
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hlen : act.params.length = argv.length := by simpa using hl
                  have hkeys := keys_zip act.params (argv.map Val.int) (by simpa using hlen)
                  have h := ih (m' + 1) c' π' hk' act.body (act.params.zip (argv.map Val.int)) s
                    { p with labels := p.labels ++ [(c'.path, a, argv)] }
                    (fun z hz => hBp z (hkeys ▸ hz)) hBb (by rw [hkeys]; exact hS)
                  rw [keys_mapSc, hkeys, mapSc_zip] at h
                  refine AgreeR.bind (by
                    simpa only [mapPart, List.map_append, List.map_cons, List.map_nil, mapLabel,
                      flatCtx_path] using h) (fun ps ps' hps => ?_)
                  subst hps
                  exact mapM_tail (fun q => ih (m' + 1) c π hk rest sc s q hsc hbr hs.2) ps
          · rw [hd]
            exact AgreeR.deepL he _
        | choose alts =>
          simp only [stmtS1, bindAfter] at hs
          simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter]
          refine alive_split p ?_
          refine flat_tail (fun q => ih n' c π hk rest sc s q hsc hbr hs.2) ?_
          have hb' : ∀ z, z ∈ stmtsBinders alts → π.B z :=
            fun z hz => hbs z (by simpa [stmtBinders] using hz)
          have hs' := hs.1
          clear hbs hs hb
          induction alts with
          | nil =>
            simp only [bpAlts, flAlts, List.mapM_nil]
            exact AgreeR.ok rfl
          | cons alt alts iha =>
            simp only [altsS1, Bool.and_eq_true] at hs'
            simp only [bpAlts, flAlts, List.mapM_cons]
            have h := ih n' c π hk [alt] sc s p hsc
              (fun z hz => hb' z (by simp [stmtsBinders] at hz ⊢; exact Or.inl hz))
              (by simp [stmtsS1, hs'.1])
            simp only [bpStmts, flStmts] at h
            exact AgreeR.bind h (fun b b' hbb =>
              AgreeR.bind (iha (fun z hz => hb' z (by simp [stmtsBinders, hz])) hs'.2)
                (fun bs bs' hbs' => by
                  subst hbb
                  subst hbs'
                  exact AgreeR.ok rfl))
        | chooseIn x dom body =>
          simp only [stmtS1, bindAfter, Bool.and_eq_true] at hs
          simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter]
          refine alive_split p ?_
          refine Agree.bind (Agree.bind (eval_ctx2 hc n n' termFuel sc s s dom hsc
            (fun z hz => hbs z (by simp [stmtBinders, hz])) hs.1.1) (fun _ => Agree.rfl))
            (fun vs => ?_)
          refine flat_tail (fun q => ih n' c π hk rest sc s q hsc hbr hs.2) ?_
          exact mapM_same _ _ _ vs (fun v => ih n' c π hk body ((x, Val.int v) :: sc) s p
            (fun z hz => by
              rcases List.mem_cons.mp hz with h | h
              · exact h ▸ hbs x (by simp [stmtBinders])
              · exact hsc z h)
            (fun z hz => hbs z (by simp [stmtBinders, hz])) hs.1.2)

/-! ## A copy with its actions as names -/

/-- WHAT LINKS A COPY TO THE FLAT MODULE, WITH ITS ACTIONS AS NAMES: `Copy` for the copy and
for each copy of `K`; an action with no parameter of the copy is a call of the stage (`okc`);
the rename gives its name the flat name (`ren`); the new name of a binder is no name of such
an action (`own`) and no flat name of one (`flat`). -/
structure CopyA (K : Ctx → Pass → Prop) (w w' : World) (fs : List File) (c : Ctx) (π : Pass) :
    Prop where
  base : Copy K w w' fs c π
  all : ∀ c π, K c π → Copy K w w' fs c π
  ren : ∀ x, okAct c [] x = true →
    ∀ primed, π.r.ref [] x primed = .ref [] (fl2 c.path x) primed
  own : ∀ x z, okAct c [] x = true → π.B z → π.β z = x → z = x
  flat : ∀ x z, okAct c [] x = true → π.B z → π.β z = fl2 c.path x → z = x
  okc : ∀ x, okAct c [] x = true → π.okc [] x = true

/-- The names of the wider stage satisfy `RenOk`. -/
theorem CopyA.renok {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (h : CopyA K w w' fs c π) : RenOk π.β π.r (sig c) (okX c π.oki) π.B :=
  { plain := fun path x hx seg hseg => by
      rcases okX_cases hx with h1 | h2
      · exact h.base.renok.plain path x h1 seg hseg
      · have hp := okAct_nil h2
        subst hp
        simp at hseg
    ren := fun path x primed hx => by
      rcases okX_cases hx with h1 | h2
      · exact h.base.renok.ren path x primed h1
      · have hp := okAct_nil h2
        subst hp
        exact h.ren x h2 primed
    inj := h.base.renok.inj
    own := fun x z hx hz hzx => by
      rcases okX_cases hx with h1 | h2
      · exact h.base.renok.own x z h1 hz hzx
      · exact h.own x z h2 hz hzx
    flat := fun path x z hx hz hzx => by
      rcases okX_cases hx with h1 | h2
      · exact h.base.renok.flat path x z h1 hz hzx
      · have hp := okAct_nil h2
        subst hp
        exact ⟨rfl, h.flat x z h2 hz hzx⟩ }

/-- AN ACTION OF THE STAGE AND ITS FLAT ACTION: the action has no parameter; the flat module
has under the flat name the action whose body is the body after the two passes; the body is a
list of statements of stage S1. -/
theorem CopyA.act {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (h : CopyA K w w' fs c π) (x : String) (hx : okAct c [] x = true) :
    ∃ π' act, K c π' ∧ c.find x = .action act ∧ act.params = [] ∧
      (flatCtx fs).find (fl2 c.path x) = .action
        ⟨fl2 c.path x, [], flStmts π'.r [] (bpStmts π'.β [] act.body)⟩ ∧
      (∀ z, z ∈ stmtsBinders act.body → π'.B z) ∧
      stmtsS1 (okW c π'.oki) π'.okc [] act.body = true := by
  obtain ⟨_, c', π', act, hk', hdesc, hfa, hfq, _, _, hBb, hS⟩ := h.base.call [] x (h.okc x hx)
  have hcc : c' = c := by
    rcases hdesc 1 with hd | ⟨e, _, hd⟩
    · have hd' : (Except.ok c : Res Ctx) = Except.ok c' := hd
      exact (Except.ok.inj hd').symm
    · have hd' : (Except.ok c : Res Ctx) = Except.error e := hd
      cases hd'
  subst hcc
  obtain ⟨a, ha, hpar⟩ := okAct_action hx
  have hae : a = act := by
    rw [hfa] at ha
    cases ha
    rfl
  subst hae
  rw [hpar] at hfq hS
  exact ⟨π', a, hk', hfa, hpar, hfq, hBb, hS⟩

/-- A TEST OF AN ACTION BY ITS NAME, in the copy and in the flat module, with one depth for
each side: the paths of the body are the same on the two sides (`exec_sim2`), and each path
gives one next state on the two sides (`applyLoop_agree`), so "one path gives the step" has
one truth. A name of an action with a prime is refused on the two sides. -/
theorem act_read_sim {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (h : CopyA K w w' fs c π) (n n' : Nat) (x : String) (primed : Bool) (s t : St)
    (hx : okAct c [] x = true) :
    Agree (readName w n c [] x primed s t)
      (readName w' n' (flatCtx fs) [] (fl2 c.path x) primed s t) := by
  obtain ⟨π', act, hk', hfa, hpar, hfq, hBb, hS⟩ := h.act x hx
  have hfm : (flatCtx fs).maps = none := rfl
  have hl2 : (([] : List String).length != ([] : List Int).length) = false := rfl
  have hemp : act.params.isEmpty = true := by
    rw [hpar]
    rfl
  cases n with
  | zero => exact AgreeR.deepL deep_names _
  | succ n =>
    cases n' with
    | zero => exact AgreeR.deepR deep_names _
    | succ n' =>
      cases primed with
      | true =>
        simp only [readName, hfa, hfq, ↓reduceIte]
        exact AgreeR.err _ _
      | false =>
        simp only [readName, hfa, hfq, hemp, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte]
        refine Agree.bind ?_ (fun _ => Agree.rfl)
        cases n with
        | zero => exact AgreeR.deepL deep_names _
        | succ n =>
          cases n' with
          | zero => exact AgreeR.deepR deep_names _
          | succ n' =>
            cases n with
            | zero =>
              simp only [actionTest, descend]
              exact AgreeR.deepL deep_insts _
            | succ n =>
              cases n' with
              | zero =>
                simp only [actionTest, descend]
                exact AgreeR.deepR deep_insts _
              | succ n' =>
                have hnil : ∀ z, z ∈ keys ([] : Scope) → π'.B z := fun z hz => by
                  simp [keys] at hz
                have hE := exec_sim2 h.all (n + 1) (n' + 1) c π' hk' act.body [] s {} hnil hBb hS
                have hI := exec_inv h.all (n + 1) c π' hk' act.body [] s {} hS
                  (fun wr hwr => by simp at hwr)
                simp only [actionTest, descend, pure_bind, hfa, hfq, hl2, hpar,
                  Bool.false_eq_true, ↓reduceIte]
                refine AgreeR.bind (AgreeR.with hE hI) (fun ps ps' hps => ?_)
                obtain ⟨hmap, hgood⟩ := hps
                subst hmap
                rw [filter_alive]
                refine anyM_agree mapPart _ _ _ (fun q hq => ?_)
                have hq' : GoodPart K q := hgood q (List.mem_filter.mp hq).1
                simp only [stepMatches, h.base.nomaps, hfm, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte]
                exact Agree.bind (applyLoop_agree w.lay w'.lay q.writes s []
                  (fun wr hwr => good_slot h.all wr (hq' wr hwr))) (fun _ => Agree.rfl)

/-- A TERM of a copy at the wider stage has the value of the term after the two passes, with
one depth of the names for each side. -/
theorem eval_ctxA {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (h : CopyA K w w' fs c π) (n n' k : Nat) (sc : Scope) (s t : St) (tm : Term)
    (hsc : ∀ z, z ∈ keys sc → π.B z) (hb : ∀ z, z ∈ tm.binders → π.B z)
    (hs : tm.s1 (okX c π.oki) (keys sc) = true) :
    Agree (eval .scopeFirst (decls w n c) k sc s t tm)
      (eval .scopeFirst (decls w' n' (flatCtx fs)) k (mapSc π.β sc) s t
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))) := by
  refine eval_sim h.renok s t (fun path x primed hok => ?_) k sc tm hsc hb hs
  cases n with
  | zero => exact AgreeR.deepL deep_names _
  | succ n =>
    cases n' with
    | zero => exact AgreeR.deepR deep_names _
    | succ n' =>
      rcases okX_cases hok with hW | hA
      · rcases okW_cases hW with hown | hin
        · have hp : path = [] := okS_nil hown
          subst hp
          simp only [decls, plainPath, List.map_nil]
          exact read_sim2 h.base n n' x primed s t hown
        · simp only [decls]
          exact read_inst h.base n n' path x primed s t hin
      · have hp : path = [] := okAct_nil hA
        subst hp
        simp only [decls, plainPath, List.map_nil]
        exact act_read_sim h n n' x primed s t hA

/-- A step formula as one read, at the wider stage: the two sides agree where one read
agrees. -/
theorem whole_simA {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (h : CopyA K w w' fs c π) (s t : St) (hat : AtomOk w w' fs c s t) (n n' : Nat) (tm : Term)
    (sc : Scope) (m : Mode) (hsc : ∀ z, z ∈ keys sc → π.B z) (hb : ∀ z, z ∈ tm.binders → π.B z)
    (hs : tm.s1 (okX c π.oki) (keys sc) = true) :
    Agree ((RF.atom (frame w n c)
        (fun s t => eval .scopeFirst (decls w n c) termFuel sc s t tm >>= asBool)).rd m s t)
      ((RF.atom (frame w' n' (flatCtx fs))
        (fun s t => eval .scopeFirst (decls w' n' (flatCtx fs)) termFuel (mapSc π.β sc) s t
          ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))) >>= asBool)).rd m s t) := by
  simp only [RF.rd]
  exact hat n n' m _ _ (Agree.bind (eval_ctxA h n n' termFuel sc s t tm hsc hb hs)
    (fun _ => Agree.rfl))

/-! ## A term of the wider stage after the two passes -/

/-- A NAME after the two passes, in two cases that exclude each other: a bound name has its
new name; a declared name has its flat name, and with no prime its flat name is no bound
name. -/
theorem ref_tr2 {β : String → String} {r : Ren} {σ : Path → String → String}
    {ok : Path → String → Bool} {B : String → Prop} (hst : RenOk β r σ ok B) (sc : Scope)
    (hsc : ∀ z, z ∈ keys sc → B z) (path : Path) (x : String) (primed : Bool)
    (hs : ((path.isEmpty && !primed && (keys sc).contains x) || ok path x) = true) :
    (path = [] ∧ primed = false ∧ x ∈ keys sc ∧ β x ∈ keys (mapSc β sc) ∧
        ((Term.ref path x primed).bp β (keys sc)).fl r (keys (mapSc β sc)) =
          .ref [] (β x) false) ∨
      (ok path x = true ∧ ¬ ((path.isEmpty && !primed && (keys sc).contains x) = true) ∧
        ((Term.ref path x primed).bp β (keys sc)).fl r (keys (mapSc β sc)) =
          .ref [] (σ path x) primed ∧
        (primed = false → σ path x ∉ keys (mapSc β sc))) := by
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
    exact Or.inl ⟨rfl, rfl, hmem, hmem', by simp [Term.bp, Term.fl, hmem, hmem']⟩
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
    refine Or.inr ⟨hok, hA, ?_, ?_⟩
    · simp only [Term.bp, hAf, Bool.false_eq_true, ↓reduceIte, hbp, Term.fl, hfl,
        hst.ren path x primed hok]
    · intro hpr hm
      subst hpr
      rw [keys_mapSc] at hm
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hm
      obtain ⟨hp, hzx⟩ := hst.flat path x z hok (hsc z hz) hzy
      subst hp
      subst hzx
      apply hA
      simp [hz]

/-- A TERM OF THE WIDER STAGE IS AFTER THE TWO PASSES A TERM OF THE WIDER STAGE of the flat
module (its names are flat states and flat actions with no parameter), and it reads a step
when the term does. -/
theorem tr_x {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (h : CopyA K w w' fs c π) : ∀ (tm : Term) (sc : Scope), (∀ z, z ∈ keys sc → π.B z) →
      (∀ z, z ∈ tm.binders → π.B z) → tm.s1 (okX c π.oki) (keys sc) = true →
      ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))).s1 (okF fs)
          (keys (mapSc π.β sc)) = true ∧
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))).stepC (flatCtx fs)
          (keys (mapSc π.β sc)) = tm.stepC c (keys sc) := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro sc hsc _ hs
    simp only [Term.s1] at hs
    rcases ref_tr2 h.renok sc hsc path x primed hs with ⟨hp, hq, hm, hm', ht⟩ |
      ⟨hok, hA, ht, hn⟩
    · subst hp
      subst hq
      rw [ht]
      simp [Term.s1, Term.stepC, hm, hm']
    · rcases okX_cases hok with hW | hAct
      · rcases okW_cases hW with hown | hin
        · have hp := okS_nil hown
          subst hp
          obtain ⟨d, hd⟩ := okS_state hown
          obtain ⟨d', hd', hdk⟩ := h.base.stateq x hown
          rw [ht]
          simp [Term.s1, Term.stepC, okX, okW, okS, okAct, isAct, sig, hd, hd']
        · obtain ⟨seg, _, _, d', hp, _, _, _, _, hfd', _, _, _⟩ := h.base.inst path x hin
          subst hp
          rw [ht]
          simp [Term.s1, Term.stepC, okX, okW, okS, okAct, isAct, sig, hfd']
      · have hp := okAct_nil hAct
        subst hp
        obtain ⟨π', act, _, hfa, _, hfq, _, _⟩ := h.act x hAct
        rw [ht]
        cases primed with
        | true => simp [Term.s1, Term.stepC, okX, okW, okS, okAct, isAct, sig, hfq]
        | false =>
          have hxs : x ∉ keys sc := fun hm => hA (by simp [hm])
          have hn' : fl2 c.path x ∉ keys (mapSc π.β sc) := hn rfl
          simp [Term.s1, Term.stepC, okX, okW, okS, okAct, isAct, sig, hfq, hfa, hxs, hn']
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
    simp only [Term.bp, Term.fl, Term.s1, Term.stepC]
    exact h
  | bin op a b iha ihb =>
    intro sc hsc hb hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have h1 := iha sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
    have h2 := ihb sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
    simp only [Term.bp, Term.fl, Term.s1, Term.stepC, h1.1, h1.2, h2.1, h2.2, Bool.and_self,
      and_self]
  | ite c0 a b ihc iha ihb =>
    intro sc hsc hb hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have h0 := ihc sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1.1
    have h1 := iha sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1.2
    have h2 := ihb sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
    simp only [Term.bp, Term.fl, Term.s1, Term.stepC, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2,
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
    simp only [Term.bp, Term.fl, Term.s1, Term.stepC, h1.1, h1.2, Bool.true_and]
    exact ⟨h2.1, congrArg (fun y => v.stepC c (keys sc) || y) h2.2⟩
  | range lo hi iha ihb =>
    intro sc hsc hb hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have h1 := iha sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
    have h2 := ihb sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
    simp only [Term.bp, Term.fl, Term.s1, Term.stepC, h1.1, h1.2, h2.1, h2.2, Bool.and_self,
      and_self]
  | setCons e r iha ihb =>
    intro sc hsc hb hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have h1 := iha sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
    have h2 := ihb sc hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
    simp only [Term.bp, Term.fl, Term.s1, Term.stepC, h1.1, h1.2, h2.1, h2.2, Bool.and_self,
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
    simp only [Term.bp, Term.fl, Term.s1, Term.stepC, h1.1, h1.2, Bool.true_and]
    exact ⟨h2.1, congrArg (fun y => dom.stepC c (keys sc) || y) h2.2⟩

/-! ## The walk of `step_names` on a term of the wider stage -/

/-- THE TWO PASSES KEEP "A LATER `let` OF THE CHAIN BINDS A STEP VALUE" (`letStep`, the test of
`reading` at a `let`), for a term of the wider stage of a linked copy. `hp`: "reads a step in its
own text" is `Term.stepC` in the copy. -/
theorem letStep_trA {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (h : CopyA K w w' fs c π)
    (hp : ∀ (tm : Term) (bs : List String), tm.s1 (okX c π.oki) bs = true →
      primT w.proj c.files bs tm = tm.stepC c bs) :
    ∀ (tm : Term) (sc : Scope), (∀ z, z ∈ keys sc → π.B z) →
      (∀ z, z ∈ tm.binders → π.B z) → tm.s1 (okX c π.oki) (keys sc) = true →
      letStep w'.proj (flatCtx fs).files (keys (mapSc π.β sc))
          ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))) =
        letStep w.proj c.files (keys sc) tm := by
  intro tm
  induction tm with
  | letE x v b _ ihb =>
    intro sc hsc hb hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have hbv : ∀ z, z ∈ v.binders → π.B z := fun z hz => hb z (by simp [Term.binders, hz])
    have hbb : ∀ z, z ∈ b.binders → π.B z := fun z hz => hb z (by simp [Term.binders, hz])
    have hx : π.B x := hb x (by simp [Term.binders])
    have htc := tr_x h v sc hsc hbv hs.1
    have hc1 := hp v (keys sc) hs.1
    have hc2 := namedT_g2 w.proj c.files _ (static2_copy h.base) deepFuel v (keys sc) hs.1
    have hc1' := primT_x w'.proj (flatCtx fs) (okF fs) (fun _ _ h0 => okX_nil h0) _
      (keys (mapSc π.β sc)) htc.1
    have hc2' := namedT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) deepFuel _
      (keys (mapSc π.β sc)) htc.1
    rw [htc.2] at hc1'
    have ih : letStep w'.proj (flatCtx fs).files (π.β x :: keys (mapSc π.β sc))
        ((b.bp π.β (x :: keys sc)).fl π.r (π.β x :: keys (mapSc π.β sc))) =
          letStep w.proj c.files (x :: keys sc) b :=
      ihb ((x, .int 0) :: sc)
        (fun z hz => by
          rcases List.mem_cons.mp hz with h' | h'
          · exact h' ▸ hx
          · exact hsc z h')
        hbb hs.2
    simp only [Term.bp, Term.fl, letStep]
    rw [ih, hc1, hc2, hc1', hc2']
  | ref path x primed =>
    intro sc hsc _ hs
    simp only [Term.s1] at hs
    rcases ref_tr2 h.renok sc hsc path x primed hs with ⟨_, _, _, _, hT⟩ | ⟨_, _, hT, _⟩
    · rw [hT]
      rfl
    · rw [hT]
      rfl
  | call path x args => intro sc _ _ hs; simp [Term.s1] at hs
  | enabled path x args => intro sc _ _ hs; simp [Term.s1] at hs
  | refuse r => intro sc _ _ hs; simp [Term.s1] at hs
  | _ => intro sc _ _ _; rfl

/-- THE WALK OF THE CHECKER READS A STEP WHERE THE REFERENCE DOES, for a term of the wider
stage after the binder pass: `stepT` with the actions of the template is `Term.stepC`. A
bound name is no action on either side: the binder pass gave it a new name that is no name of
an action (`hown`; without the pass or without the bound names of the walk this is false:
fault 4). -/
theorem stepT_x (c : Ctx) (β : String → String) (acts : List String)
    (ok : Path → String → Bool) (B : String → Prop)
    (hnil : ∀ path x, ok path x = true → path = [])
    (hact : ∀ x, ok [] x = true → acts.contains x = isAct c x)
    (hown : ∀ x z, ok [] x = true → B z → β z = x → z = x) :
    ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true → (∀ z, z ∈ bs → B z) →
      (∀ z, z ∈ tm.binders → B z) →
      stepT true acts (bs.map β) (tm.bp β bs) = tm.stepC c bs := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs hB _
    by_cases hA : (path.isEmpty && !primed && bs.contains x) = true
    · have hA' := hA
      simp only [Bool.and_eq_true] at hA'
      obtain ⟨⟨hp, hpr⟩, hc⟩ := hA'
      have hpath : path = [] := List.isEmpty_iff.mp hp
      have hprf : primed = false := by simpa using hpr
      subst hpath
      subst hprf
      have hm : x ∈ bs := by simpa using hc
      have hm' : β x ∈ bs.map β := List.mem_map.mpr ⟨x, hm, rfl⟩
      simp [Term.bp, stepT, Term.stepC, hm, hm']
    · have hok : ok path x = true := by
        simp only [Term.s1, Bool.or_eq_true] at hs
        rcases hs with h | h
        · exact absurd h hA
        · exact h
      have hpath := hnil path x hok
      subst hpath
      have hAf : (([] : Path).isEmpty && !primed && bs.contains x) = false := by simpa using hA
      have hbp : (Term.ref [] x primed).bp β bs = .ref [] x primed := by
        simp only [Term.bp, hAf, Bool.false_eq_true, ↓reduceIte, List.map_nil]
      rw [hbp]
      cases primed with
      | true => simp [stepT, Term.stepC]
      | false =>
        have hxb : x ∉ bs := fun hm => hA (by simp [hm])
        have hxb' : x ∉ bs.map β := by
          intro hm
          obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hm
          have hzz := hown x z hok (hB z hz) hzx
          subst hzz
          exact hxb hz
        have hc1 : (bs.map β).contains x = false := by simpa using hxb'
        have hc2 : bs.contains x = false := by simpa using hxb
        have e1 : stepT true acts (bs.map β) (.ref [] x false) = acts.contains x := by
          simp only [stepT, hc1]
          simp
        have e2 : (Term.ref [] x false).stepC c bs = isAct c x := by
          simp only [Term.stepC, hc2]
          simp
        rw [e1, e2]
        exact hact x hok
  | call path x args => intro bs hs; simp [Term.s1] at hs
  | enabled path x args => intro bs hs; simp [Term.s1] at hs
  | refuse r => intro bs hs; simp [Term.s1] at hs
  | unreachable r => intro bs hs; simp [Term.s1] at hs
  | int v => intro bs _ _ _; rfl
  | bool b => intro bs _ _ _; rfl
  | setNil => intro bs _ _ _; rfl
  | un op a ih =>
    intro bs hs hB hb
    simp only [Term.s1] at hs
    simp only [Term.bp, stepT, Term.stepC,
      ih bs hs hB (fun z hz => hb z (by simpa [Term.binders] using hz))]
  | bin op a b iha ihb =>
    intro bs hs hB hb
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.bp, stepT, Term.stepC,
      iha bs hs.1 hB (fun z hz => hb z (by simp [Term.binders, hz])),
      ihb bs hs.2 hB (fun z hz => hb z (by simp [Term.binders, hz]))]
  | ite c0 a b ihc iha ihb =>
    intro bs hs hB hb
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.bp, stepT, Term.stepC,
      ihc bs hs.1.1 hB (fun z hz => hb z (by simp [Term.binders, hz])),
      iha bs hs.1.2 hB (fun z hz => hb z (by simp [Term.binders, hz])),
      ihb bs hs.2 hB (fun z hz => hb z (by simp [Term.binders, hz]))]
  | letE x v b ihv ihb =>
    intro bs hs hB hb
    simp only [Term.s1, Bool.and_eq_true] at hs
    have hx : B x := hb x (by simp [Term.binders])
    have h2 := ihb (x :: bs) hs.2
      (fun z hz => by
        rcases List.mem_cons.mp hz with h | h
        · exact h ▸ hx
        · exact hB z h)
      (fun z hz => hb z (by simp [Term.binders, hz]))
    simp only [List.map_cons] at h2
    simp only [Term.bp, stepT, Term.stepC,
      ihv bs hs.1 hB (fun z hz => hb z (by simp [Term.binders, hz])), h2]
  | range lo hi iha ihb =>
    intro bs hs hB hb
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.bp, stepT, Term.stepC,
      iha bs hs.1 hB (fun z hz => hb z (by simp [Term.binders, hz])),
      ihb bs hs.2 hB (fun z hz => hb z (by simp [Term.binders, hz]))]
  | setCons e r iha ihb =>
    intro bs hs hB hb
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.bp, stepT, Term.stepC,
      iha bs hs.1 hB (fun z hz => hb z (by simp [Term.binders, hz])),
      ihb bs hs.2 hB (fun z hz => hb z (by simp [Term.binders, hz]))]
  | quant all x dom body iha ihb =>
    intro bs hs hB hb
    simp only [Term.s1, Bool.and_eq_true] at hs
    have hx : B x := hb x (by simp [Term.binders])
    have h2 := ihb (x :: bs) hs.2
      (fun z hz => by
        rcases List.mem_cons.mp hz with h | h
        · exact h ▸ hx
        · exact hB z h)
      (fun z hz => hb z (by simp [Term.binders, hz]))
    simp only [List.map_cons] at h2
    simp only [Term.bp, stepT, Term.stepC,
      iha bs hs.1 hB (fun z hz => hb z (by simp [Term.binders, hz])), h2]

/-! ## The result of `flatten` is linked, with its actions as names -/

/-- An action of a file is a declared name of the file. -/
theorem action_declName (f : File) (a : Action) (h : a ∈ f.actions) : a.name ∈ f.declNames :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨a, h, rfl⟩))))))

/-- THE RESULT OF `flatten` IS LINKED, WITH ITS ACTIONS AS NAMES: for a project of stage S1
that `flatten` accepts, the entry and each copy satisfy `CopyA`. The binder pass gives a
binder with the name of an action the name `$local_x`, which is no name of the template and
no name of the flat file (`namesOk`). -/
theorem flatten_copyA {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hcl : Closed p plans) :
    ∀ c π, Known e plans c π →
      CopyA (Known e plans) (refWorld p e plans) (flatWorld p e plans)
        [flatOf true {} p e plans] c π := by
  have hK := flatten_copy hplan hn hS hcl
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨hfN, heN⟩, hpls⟩, hEB⟩, hiN⟩ := hn'
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  obtain ⟨⟨hSe, hSp⟩, -⟩ := hS'
  intro c π hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨pl, hpl, rfl, rfl⟩
  · refine { base := hK _ _ (Or.inl ⟨rfl, rfl⟩), all := hK, ren := fun x _ primed => rfl,
             own := fun x z _ _ h => h, flat := fun x z _ _ h => h, okc := fun x hx => ?_ }
    obtain ⟨a, ha, _⟩ := okAct_action hx
    obtain ⟨hm, hnm⟩ := find_action e x a ha
    show e.actions.any (·.name == x) = true
    exact List.any_eq_true.mpr ⟨a, hm, by simp [hnm]⟩
  · obtain ⟨⟨hplN, hloc⟩, hfresh⟩ := hpls pl hpl
    obtain ⟨⟨⟨hargs, _⟩, _⟩, _⟩ := hSp pl hpl
    have hact : ∀ x, okAct (copyCtx e pl) [] x = true →
        ∃ a, a ∈ pl.file.actions ∧ a.name = x := fun x hx => by
      obtain ⟨a, ha, _⟩ := okAct_action hx
      exact ⟨a, find_action pl.file x a ha⟩
    have hds : ∀ x, okAct (copyCtx e pl) [] x = true → x ∈ pl.file.declNames := fun x hx => by
      obtain ⟨a, ha, hname⟩ := hact x hx
      exact hname ▸ action_declName pl.file a ha
    refine { base := hK _ _ (Or.inr ⟨pl, hpl, rfl, rfl⟩), all := hK,
             ren := fun x hx primed => ?_, own := fun x z hx hz h => ?_,
             flat := fun x z hx hz h => ?_, okc := fun x hx => ?_ }
    · simp [instPass, tmplRen, hds x hx, copyCtx, Ctx.path, fl2]
    · have hx' := not_contains (hloc x (List.mem_append_right _ (hds x hx)))
      simp only [instPass, bName] at h
      by_cases cz : pl.file.declNames.contains z = true
      · rw [if_pos cz] at h
        exact absurd (List.mem_map.mpr ⟨z, by simpa using cz, h⟩) hx'
      · rw [if_neg cz] at h
        exact h
    · obtain ⟨a, ha, hname⟩ := hact x hx
      have h1 := not_contains (hfresh z hz)
      have h2 : flatName pl.inst.name a.name ∈ (flatOf true {} p e plans).allNames :=
        kinds_mem_names _ _ _ (kinds_action _ _ (flat_action_inst p e plans pl hpl hargs a ha))
      rw [hname] at h2
      have h' : bName pl.file.declNames z = flatName pl.inst.name x := h
      rw [← h'] at h2
      exact absurd h2 h1
    · obtain ⟨a, ha, hname⟩ := hact x hx
      show instOkc pl.file [] x = true
      simp only [instOkc, List.isEmpty_nil, Bool.true_and]
      exact List.any_eq_true.mpr ⟨a, ha, by simp [hname]⟩

/-! ## The static refusal of a read with no sign -/

/-- A FORMULA THAT READS NO STEP INVARIANT BY NAME HAS NO READ WITH NO SIGN. -/
theorem signErr_plain (p : Project) (files : List File) : ∀ (tm : Term) (bs : List String),
    (∀ n, namedT p n files bs tm = false) → signErr p files bs tm = none := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs _
    rfl
  | call path x args =>
    intro bs _
    rfl
  | un op a ih =>
    intro bs h
    cases op with
    | not =>
      simp only [signErr]
      exact ih bs (fun n => h (n + 1))
    | neg => simp only [signErr, h deepFuel, Bool.false_eq_true, ↓reduceIte]
  | bin op a b iha ihb =>
    intro bs h
    have h1 : ∀ n, (namedT p n files bs a || namedT p n files bs b) = false := fun n => h (n + 1)
    have ha : ∀ n, namedT p n files bs a = false := fun n => (Bool.or_eq_false_iff.mp (h1 n)).1
    have hb : ∀ n, namedT p n files bs b = false := fun n => (Bool.or_eq_false_iff.mp (h1 n)).2
    cases op <;>
      first
      | (simp only [signErr, iha bs ha, ihb bs hb]; done)
      | simp only [signErr, h deepFuel, Bool.false_eq_true, ↓reduceIte]
  | ite c a b ihc iha ihb =>
    intro bs h
    have h1 : ∀ n, (namedT p n files bs c || namedT p n files bs a ||
        namedT p n files bs b) = false := fun n => h (n + 1)
    have hc : ∀ n, namedT p n files bs c = false := fun n =>
      (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (h1 n)).1).1
    have ha : ∀ n, namedT p n files bs a = false := fun n =>
      (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (h1 n)).1).2
    have hb : ∀ n, namedT p n files bs b = false := fun n => (Bool.or_eq_false_iff.mp (h1 n)).2
    simp only [signErr, hc deepFuel, iha bs ha, ihb bs hb, Bool.false_eq_true, ↓reduceIte,
      ite_self]
  | letE x v b ihv ihb =>
    intro bs h
    have h1 : ∀ n, (namedT p n files bs v || namedT p n files (x :: bs) b) = false :=
      fun n => h (n + 1)
    have hv : ∀ n, namedT p n files bs v = false := fun n => (Bool.or_eq_false_iff.mp (h1 n)).1
    have hb : ∀ n, namedT p n files (x :: bs) b = false :=
      fun n => (Bool.or_eq_false_iff.mp (h1 n)).2
    simp only [signErr, hv deepFuel, ihb (x :: bs) hb, Bool.false_eq_true, ↓reduceIte, ite_self]
  | quant all x dom body ihd ihb =>
    intro bs h
    have h1 : ∀ n, (namedT p n files bs dom || namedT p n files (x :: bs) body) = false :=
      fun n => h (n + 1)
    have hd : ∀ n, namedT p n files bs dom = false :=
      fun n => (Bool.or_eq_false_iff.mp (h1 n)).1
    have hb : ∀ n, namedT p n files (x :: bs) body = false :=
      fun n => (Bool.or_eq_false_iff.mp (h1 n)).2
    simp only [signErr, hd deepFuel, ihb (x :: bs) hb, Bool.false_eq_true, ↓reduceIte, ite_self]
  | _ =>
    intro bs h
    simp only [signErr, h deepFuel, Bool.false_eq_true, ↓reduceIte]

/-- A term whose names are states and actions has no read with no sign. -/
theorem signErr_s1 (p : Project) (files : List File) (ok : Path → String → Bool)
    (hst : StaticOk2 p files ok) (tm : Term) (bs : List String) (h : tm.s1 ok bs = true) :
    signErr p files bs tm = none :=
  signErr_plain p files tm bs (fun n => namedT_g2 p files ok hst n tm bs h)

/-- The static test follows a negation. -/
theorem signErr_not (p : Project) (files : List File) (bs : List String) (a : Term) :
    signErr p files bs (.un .not a) = signErr p files bs a := by
  simp only [signErr]

/-- The static test follows `&&`, `||` and `=>`. -/
theorem signErr_conn (p : Project) (files : List File) (bs : List String) (op : Op2)
    (hop : op = .and ∨ op = .or ∨ op = .imp) (a b : Term)
    (ha : signErr p files bs a = none) (hb : signErr p files bs b = none) :
    signErr p files bs (.bin op a b) = none := by
  rcases hop with h | h | h <;> subst h <;> simp only [signErr, ha, hb]

end Talia.Ref
