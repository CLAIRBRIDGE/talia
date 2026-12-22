import Talia.Ref.Flatten

/-!
# Two results agree; the evaluator after the rewrite of a term

The reference bounds each recursion by a depth (`deepFuel`, `termFuel`), and it reads `a.n`
through the instance `a` while the flat module reads `a__n` at once. So the two sides do
not use the same depth, and a text of a fault names `a.n` on one side and `a__n` on the
other. `AgreeR` is the equality that holds: the two results are related values, or both
are a fault or a refusal, or one side is a refusal for depth.

`eval_sim` is the theorem on terms: the binder pass and then the rename of the declared
names change no value, when each declared name that the term reads has in the flat
declarations the value that it has in the declarations of the copy.
-/

namespace Talia.Ref

/-- TWO RESULTS AGREE: related values, or two failures (a fault or a refusal on both
sides; the texts may name `a.n` and `a__n`), or a refusal for depth on one side. -/
def AgreeR {α β : Type} (R : α → β → Prop) (x : Res α) (y : Res β) : Prop :=
  (∃ a b, x = .ok a ∧ y = .ok b ∧ R a b) ∨ (∃ e e', x = .error e ∧ y = .error e') ∨
    (∃ e, e ∈ deepMsgs ∧ (x = .error e ∨ y = .error e))

/-- Two results of one type agree: equal values. -/
abbrev Agree {α : Type} (x y : Res α) : Prop := AgreeR Eq x y

/-- The second result is the image of the first. -/
abbrev AgreeF {α β : Type} (φ : α → β) (x : Res α) (y : Res β) : Prop :=
  AgreeR (fun a b => b = φ a) x y

/-- Related values agree. -/
theorem AgreeR.ok {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    AgreeR R (.ok a) (.ok b) := Or.inl ⟨a, b, rfl, rfl, h⟩

/-- Two failures agree. -/
theorem AgreeR.err {α β : Type} {R : α → β → Prop} (e e' : String) :
    AgreeR R (.error e : Res α) (.error e' : Res β) := Or.inr (Or.inl ⟨e, e', rfl, rfl⟩)

/-- A refusal for depth on the left agrees with each result. -/
theorem AgreeR.deepL {α β : Type} {R : α → β → Prop} {e : String} (h : e ∈ deepMsgs)
    (y : Res β) : AgreeR R (.error e : Res α) y := Or.inr (Or.inr ⟨e, h, Or.inl rfl⟩)

/-- A refusal for depth on the right agrees with each result. -/
theorem AgreeR.deepR {α β : Type} {R : α → β → Prop} {e : String} (h : e ∈ deepMsgs)
    (x : Res α) : AgreeR R x (.error e : Res β) := Or.inr (Or.inr ⟨e, h, Or.inr rfl⟩)

/-- A result agrees with itself. -/
theorem Agree.rfl {α : Type} {x : Res α} : Agree x x := by
  cases x with
  | ok a => exact AgreeR.ok (Eq.refl a)
  | error e => exact AgreeR.err e e

/-- Equal results agree. -/
theorem Agree.of_eq {α : Type} {x y : Res α} (h : x = y) : Agree x y := h ▸ Agree.rfl

/-- AGREEMENT PASSES THROUGH A SEQUENCE: when the first results agree and the rest agrees
on related values, the two sequences agree. -/
theorem AgreeR.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {x : Res α}
    {y : Res β} {f : α → Res γ} {g : β → Res δ} (h : AgreeR R x y)
    (hf : ∀ a b, R a b → AgreeR S (f a) (g b)) : AgreeR S (x >>= f) (y >>= g) := by
  rcases h with ⟨a, b, rfl, rfl, r⟩ | ⟨e, e', rfl, rfl⟩ | ⟨e, he, rfl | rfl⟩
  · exact hf a b r
  · exact AgreeR.err e e'
  · exact AgreeR.deepL he _
  · exact AgreeR.deepR he _

/-- The same for equal values. -/
theorem Agree.bind {α γ δ : Type} {S : γ → δ → Prop} {x y : Res α} {f : α → Res γ}
    {g : α → Res δ} (h : Agree x y) (hf : ∀ a, AgreeR S (f a) (g a)) :
    AgreeR S (x >>= f) (y >>= g) :=
  AgreeR.bind h (fun a _ r => r ▸ hf a)

/-- Agreement passes through a choice on one Boolean. -/
theorem AgreeR.cond {α β : Type} {R : α → β → Prop} {a a' : Res α} {b b' : Res β} (c : Bool)
    (h : AgreeR R a b) (h' : AgreeR R a' b') :
    AgreeR R (if c = true then a else a') (if c = true then b else b') := by
  cases c
  · simpa using h'
  · simpa using h

/-- `forallInts` of two bodies that agree. -/
theorem forallInts_agree {f g : Int → Res Bool} (h : ∀ v, Agree (f v) (g v)) (vs : List Int) :
    Agree (forallInts f vs) (forallInts g vs) := by
  induction vs with
  | nil => exact Agree.rfl
  | cons v vs ih =>
    simp only [forallInts]
    exact Agree.bind (h v) (fun b => AgreeR.cond b ih Agree.rfl)

/-- `existsInts` of two bodies that agree. -/
theorem existsInts_agree {f g : Int → Res Bool} (h : ∀ v, Agree (f v) (g v)) (vs : List Int) :
    Agree (existsInts f vs) (existsInts g vs) := by
  induction vs with
  | nil => exact Agree.rfl
  | cons v vs ih =>
    simp only [existsInts]
    exact Agree.bind (h v) (fun b => AgreeR.cond b Agree.rfl ih)

/-! ## The scope after the binder pass -/

/-- The scope with the new name of each binder. -/
def mapSc (β : String → String) (sc : Scope) : Scope := sc.map (fun p => (β p.1, p.2))

/-- The names of a scope. -/
abbrev keys (sc : Scope) : List String := sc.map (·.1)

/-- A name of the scope has a value. -/
theorem lookup_of_mem (sc : Scope) (x : String) (h : x ∈ keys sc) : ∃ v, sc.lookup x = some v := by
  induction sc with
  | nil => simp [keys] at h
  | cons p sc ih =>
    obtain ⟨k, v⟩ := p
    by_cases hx : x = k
    · exact ⟨v, by simp [hx]⟩
    · have hm : x ∈ keys sc := by
        simp only [keys, List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h hx
        · exact h
      obtain ⟨u, hu⟩ := ih hm
      refine ⟨u, ?_⟩
      have e : (x == k) = false := by simpa using hx
      simp [List.lookup_cons, e, hu]

/-- A name that is no name of the scope has no value. -/
theorem lookup_none_of_not_mem (sc : Scope) (x : String) (h : x ∉ keys sc) : sc.lookup x = none := by
  induction sc with
  | nil => rfl
  | cons p sc ih =>
    obtain ⟨k, v⟩ := p
    simp only [keys, List.map_cons, List.mem_cons, not_or] at h
    have e : (x == k) = false := by simpa using h.1
    simp only [List.lookup_cons, e]
    exact ih h.2

/-- The names of the scope after the pass. -/
theorem keys_mapSc (β : String → String) (sc : Scope) : keys (mapSc β sc) = (keys sc).map β := by
  simp [keys, mapSc, List.map_map, Function.comp_def]

/-- A binder has after the pass the value that it had: the new names of two binders are
two names. -/
theorem lookup_mapSc (β : String → String) (B : String → Prop)
    (hinj : ∀ x z, B x → B z → β x = β z → x = z) (sc : Scope) (x : String)
    (hsc : ∀ z, z ∈ keys sc → B z) (hx : B x) : (mapSc β sc).lookup (β x) = sc.lookup x := by
  induction sc with
  | nil => rfl
  | cons p sc ih =>
    obtain ⟨k, v⟩ := p
    have hk : B k := hsc k (by simp [keys])
    have ih' := ih (fun z hz => hsc z (by simp [keys] at hz ⊢; exact Or.inr hz))
    by_cases hxk : x = k
    · simp [mapSc, hxk]
    · have e1 : (x == k) = false := by simpa using hxk
      have e2 : (β x == β k) = false := by
        simpa using fun h => hxk (hinj x k hx hk h)
      simp only [mapSc, List.map_cons, List.lookup_cons, e1, e2]
      exact ih'

/-! ## The evaluator after the two passes -/

/-- THE TERMS OF STAGE S1: each free name is a declared name that `ok` accepts (a state),
and the term holds no call, no `enabled` and no refused form. `bs` holds the bound names. -/
def Term.s1 (ok : Path → String → Bool) : List String → Term → Bool
  | bs, .ref path x primed => (path.isEmpty && !primed && bs.contains x) || ok path x
  | _, .int _ => true
  | _, .bool _ => true
  | _, .setNil => true
  | bs, .un _ a => a.s1 ok bs
  | bs, .bin _ a b => a.s1 ok bs && b.s1 ok bs
  | bs, .ite c a b => c.s1 ok bs && a.s1 ok bs && b.s1 ok bs
  | bs, .letE x v b => v.s1 ok bs && b.s1 ok (x :: bs)
  | bs, .range lo hi => lo.s1 ok bs && hi.s1 ok bs
  | bs, .setCons e r => e.s1 ok bs && r.s1 ok bs
  | bs, .quant _ x dom body => dom.s1 ok bs && body.s1 ok (x :: bs)
  | _, _ => false

/-- WHAT THE NAMES MUST SATISFY (`flatten` checks it on its result, `namesOk`): a name that
`ok` accepts has a plain path and becomes the flat name `σ`; the new names of two binders
are two names (`inj`); the new name of a binder is no declared name that the term reads
(`own`) and no flat name, the binder itself apart (`flat`). `B` holds the binders. -/
structure RenOk (β : String → String) (r : Ren) (σ : Path → String → String)
    (ok : Path → String → Bool) (B : String → Prop) : Prop where
  plain : ∀ path x, ok path x = true → ∀ seg, seg ∈ path → seg.index = none
  ren : ∀ path x primed, ok path x = true → r.ref path x primed = .ref [] (σ path x) primed
  inj : ∀ x z, B x → B z → β x = β z → x = z
  own : ∀ x z, ok [] x = true → B z → β z = x → z = x
  flat : ∀ path x z, ok path x = true → B z → β z = σ path x → path = [] ∧ z = x

/-- An instance path with no index, with its values. -/
abbrev plainPath (path : Path) : IPath := path.map (fun g => (g.name, none))

/-- The binder pass keeps a path with no index. -/
theorem path_bp_plain (β : String → String) (bs : List String) (path : Path)
    (h : ∀ seg, seg ∈ path → seg.index = none) : path.map (Seg.bp β bs) = path := by
  induction path with
  | nil => rfl
  | cons seg rest ih =>
    have h1 : seg.index = none := h seg (by simp)
    obtain ⟨nm, idx⟩ := seg
    simp only at h1
    subst h1
    simp only [List.map_cons, Seg.bp]
    rw [ih (fun g hg => h g (by simp [hg]))]

/-- A path with no index has its values with no state read. -/
theorem resolvePath_plain (o : Order) (D : Decls) (sc : Scope) (s t : St) (path : Path)
    (h : ∀ seg, seg ∈ path → seg.index = none) :
    resolvePath o D sc s t path = pure (plainPath path) := by
  induction path with
  | nil => rfl
  | cons seg rest ih =>
    have h1 : seg.index = none := h seg (by simp)
    obtain ⟨nm, idx⟩ := seg
    simp only at h1
    subst h1
    simp [resolvePath, resolveSeg, ih (fun g hg => h g (by simp [hg])), plainPath]

/-- A NAME after the two passes: a bound name reads the scope under its new name; a
declared name reads the flat declaration. -/
theorem evalRef_sim {D D' : Decls} {β : String → String} {r : Ren} {σ : Path → String → String}
    {ok : Path → String → Bool} {B : String → Prop} (hst : RenOk β r σ ok B) (s t : St)
    (hread : ∀ path x primed, ok path x = true →
      Agree (D.read (plainPath path) x primed s t) (D'.read [] (σ path x) primed s t))
    (k : Nat) (sc : Scope) (hsc : ∀ z, z ∈ keys sc → B z) (path : Path) (x : String)
    (primed : Bool)
    (hs : ((path.isEmpty && !primed && (keys sc).contains x) || ok path x) = true) :
    Agree (evalRef .scopeFirst D sc s t path x primed)
      (eval .scopeFirst D' (k + 1) (mapSc β sc) s t
        (((Term.ref path x primed).bp β (keys sc)).fl r (keys (mapSc β sc)))) := by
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
    obtain ⟨v, hv⟩ := lookup_of_mem sc x hmem
    have hv' := lookup_mapSc β B hst.inj sc x hsc (hsc x hmem)
    have e1 : evalRef .scopeFirst D sc s t [] x false = pure v := by
      simp [evalRef, bound, hv]
    have e2 : eval .scopeFirst D' (k + 1) (mapSc β sc) s t
        (((Term.ref [] x false).bp β (keys sc)).fl r (keys (mapSc β sc))) = pure v := by
      simp [Term.bp, Term.fl, eval, evalRef, bound, hmem, hmem', hv', hv]
    rw [e1, e2]
    exact Agree.rfl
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
    have hterm : ((Term.ref path x primed).bp β (keys sc)).fl r (keys (mapSc β sc)) =
        .ref [] (σ path x) primed := by
      simp only [Term.bp, hAf, Bool.false_eq_true, ↓reduceIte, hbp, Term.fl, hfl,
        hst.ren path x primed hok]
    rw [hterm]
    simp only [eval]
    have hres := resolvePath_plain .scopeFirst D sc s t path hpl
    have eL : evalRef .scopeFirst D sc s t path x primed =
        D.read (plainPath path) x primed s t := by
      cases path with
      | nil =>
        cases primed with
        | false =>
          have hn : x ∉ keys sc := fun hm => hA (by simp [hm])
          simp [evalRef, bound, lookup_none_of_not_mem sc x hn, plainPath]
        | true => simp [evalRef, resolvePath, plainPath]
      | cons seg rest => simp [evalRef, hres]
    have eR : evalRef .scopeFirst D' (mapSc β sc) s t [] (σ path x) primed =
        D'.read [] (σ path x) primed s t := by
      cases primed with
      | true => simp [evalRef, resolvePath]
      | false =>
        have hn : σ path x ∉ keys (mapSc β sc) := by
          intro hm
          rw [keys_mapSc] at hm
          obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hm
          obtain ⟨hp, hzx⟩ := hst.flat path x z hok (hsc z hz) hzy
          subst hp
          subst hzx
          apply hA
          simp [hz]
        simp [evalRef, bound, lookup_none_of_not_mem _ _ hn]
    rw [eL, eR]
    exact hread path x primed hok

/-- THE EVALUATOR AFTER THE TWO PASSES. For a term of stage S1: the binder pass and then
the rename of the declared names give the value of the term, when each declared name that
the term reads has in the flat declarations `D'` the value that it has in `D`. The scope
of the flat side holds each binder under its new name. -/
theorem eval_sim {D D' : Decls} {β : String → String} {r : Ren} {σ : Path → String → String}
    {ok : Path → String → Bool} {B : String → Prop} (hst : RenOk β r σ ok B) (s t : St)
    (hread : ∀ path x primed, ok path x = true →
      Agree (D.read (plainPath path) x primed s t) (D'.read [] (σ path x) primed s t)) :
    ∀ (k : Nat) (sc : Scope) (tm : Term), (∀ z, z ∈ keys sc → B z) →
      (∀ z, z ∈ tm.binders → B z) → tm.s1 ok (keys sc) = true →
      Agree (eval .scopeFirst D k sc s t tm)
        (eval .scopeFirst D' k (mapSc β sc) s t
          ((tm.bp β (keys sc)).fl r (keys (mapSc β sc)))) := by
  intro k
  induction k with
  | zero =>
    intro sc tm _ _ _
    simp only [eval]
    exact AgreeR.err _ _
  | succ k ih =>
    intro sc tm hsc hb hs
    cases tm with
    | int v =>
      simp only [eval, Term.bp, Term.fl]
      exact Agree.rfl
    | bool b =>
      simp only [eval, Term.bp, Term.fl]
      exact Agree.rfl
    | setNil =>
      simp only [eval, Term.bp, Term.fl]
      exact Agree.rfl
    | refuse r' => simp [Term.s1] at hs
    | unreachable r' => simp [Term.s1] at hs
    | call path x args => simp [Term.s1] at hs
    | enabled path x args => simp [Term.s1] at hs
    | ref path x primed =>
      simp only [Term.s1] at hs
      have h := evalRef_sim hst s t hread k sc hsc path x primed hs
      simpa only [eval] using h
    | un op a =>
      simp only [Term.s1] at hs
      have ha := ih sc a hsc (fun z hz => hb z (by simpa [Term.binders] using hz)) hs
      simp only [eval, Term.bp, Term.fl]
      exact Agree.bind ha (fun _ => Agree.rfl)
    | bin op a b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have ha := ih sc a hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
      have hb' := ih sc b hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
      cases op <;> simp only [eval, Term.bp, Term.fl]
      case and =>
        exact Agree.bind (Agree.bind ha (fun _ => Agree.rfl)) (fun x => AgreeR.cond x
          (Agree.bind (Agree.bind hb' (fun _ => Agree.rfl)) (fun _ => Agree.rfl)) Agree.rfl)
      case or =>
        exact Agree.bind (Agree.bind ha (fun _ => Agree.rfl)) (fun x => AgreeR.cond x
          Agree.rfl (Agree.bind (Agree.bind hb' (fun _ => Agree.rfl)) (fun _ => Agree.rfl)))
      case imp =>
        exact Agree.bind (Agree.bind ha (fun _ => Agree.rfl)) (fun x => AgreeR.cond x
          (Agree.bind (Agree.bind hb' (fun _ => Agree.rfl)) (fun _ => Agree.rfl)) Agree.rfl)
      all_goals exact Agree.bind ha (fun _ => Agree.bind hb' (fun _ => Agree.rfl))
    | ite c a b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have h0 := ih sc c hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1.1
      have ha := ih sc a hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1.2
      have hb' := ih sc b hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
      simp only [eval, Term.bp, Term.fl]
      exact Agree.bind (Agree.bind h0 (fun _ => Agree.rfl)) (fun x => AgreeR.cond x ha hb')
    | letE x v b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hv := ih sc v hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
      have hx : B x := hb x (by simp [Term.binders])
      simp only [eval, Term.bp, Term.fl]
      refine Agree.bind hv (fun vv => ?_)
      exact ih ((x, vv) :: sc) b
        (fun z hz => by
          rcases List.mem_cons.mp hz with h | h
          · exact h ▸ hx
          · exact hsc z h)
        (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
    | range lo hi =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have ha := ih sc lo hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
      have hb' := ih sc hi hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
      simp only [eval, Term.bp, Term.fl]
      exact Agree.bind (Agree.bind ha (fun _ => Agree.rfl))
        (fun _ => Agree.bind (Agree.bind hb' (fun _ => Agree.rfl)) (fun _ => Agree.rfl))
    | setCons e r' =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have ha := ih sc e hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
      have hb' := ih sc r' hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.2
      simp only [eval, Term.bp, Term.fl]
      exact Agree.bind (Agree.bind ha (fun _ => Agree.rfl))
        (fun _ => Agree.bind (Agree.bind hb' (fun _ => Agree.rfl)) (fun _ => Agree.rfl))
    | quant all x dom body =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hd := ih sc dom hsc (fun z hz => hb z (by simp [Term.binders, hz])) hs.1
      have hx : B x := hb x (by simp [Term.binders])
      have hbody : ∀ v : Int,
          Agree (eval .scopeFirst D k ((x, Val.int v) :: sc) s t body >>= asBool)
            (eval .scopeFirst D' k ((β x, Val.int v) :: mapSc β sc) s t
              ((body.bp β (x :: keys sc)).fl r (β x :: keys (mapSc β sc))) >>= asBool) :=
        fun v => Agree.bind (ih ((x, Val.int v) :: sc) body
          (fun z hz => by
            rcases List.mem_cons.mp hz with h | h
            · exact h ▸ hx
            · exact hsc z h)
          (fun z hz => hb z (by simp [Term.binders, hz])) hs.2) (fun _ => Agree.rfl)
      cases all
      · simp only [eval, Term.bp, Term.fl, Bool.false_eq_true, ↓reduceIte]
        exact Agree.bind (Agree.bind hd (fun _ => Agree.rfl))
          (fun vs => Agree.bind (existsInts_agree hbody vs) (fun _ => Agree.rfl))
      · simp only [eval, Term.bp, Term.fl, ↓reduceIte]
        exact Agree.bind (Agree.bind hd (fun _ => Agree.rfl))
          (fun vs => Agree.bind (forallInts_agree hbody vs) (fun _ => Agree.rfl))

end Talia.Ref
