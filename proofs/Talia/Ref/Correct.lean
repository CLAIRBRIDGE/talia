import Talia.Ref.Agree

/-!
# The correctness of the rewrite, stage S1

Stage S1: plain instances of modules that load no file and hold no instance; states,
`init`, actions, the `step` block, a state invariant, a step invariant, `reach`.

The reference gives a copy its meaning in the context of the copy (`Ctx`, `Inst.lean`); the
flat project has one context, its entry. This file proves, for each context of the
reference and the flat entry:

1. `read_sim`: a state of the copy has the value of its flat state;
2. `eval_ctx`: a term of the copy has the value of the rewritten term;
3. `exec_sim`: the paths of the statements of the copy are the paths of the rewritten
   statements: the same writes, on the flat states, and the same steps.
-/

namespace Talia.Ref

/-- The flat name of the declaration `x` of the copy at a path. -/
def fl2 : IPath → String → String
  | [], x => x
  | [(a, _)], x => flatName a x
  | _, x => x

/-- A write of a copy as a write of the flat module. -/
def mapWrite (wr : IPath × String × Int) : IPath × String × Int := ([], fl2 wr.1 wr.2.1, wr.2.2)

/-- The name of a step of a copy as a step of the flat module. -/
def mapLabel (l : Label) : Label := ([], fl2 l.1 l.2.1, l.2.2)

/-- A path of the statements of a copy as a path of the flat module. -/
def mapPart (p : Part) : Part :=
  { alive := p.alive, writes := p.writes.map mapWrite, labels := p.labels.map mapLabel,
    events := p.events }

/-- Agreement passes through `mapM`. -/
theorem mapM_agree {α α' β β' : Type} (φ : α → α') (ψ : β → β') (f : α → Res β)
    (g : α' → Res β') : ∀ l : List α, (∀ a, a ∈ l → AgreeF ψ (f a) (g (φ a))) →
      AgreeF (List.map ψ) (l.mapM f) ((l.map φ).mapM g)
  | [], _ => by
    simp only [List.mapM_nil, List.map_nil]
    exact AgreeR.ok rfl
  | a :: l, h => by
    simp only [List.mapM_cons, List.map_cons]
    exact AgreeR.bind (h a (by simp)) (fun b b' hb =>
      AgreeR.bind (mapM_agree φ ψ f g l (fun x hx => h x (by simp [hx])))
        (fun bs bs' hbs => by
          subst hb
          subst hbs
          exact AgreeR.ok rfl))

/-- What a pass does to one copy: the new names of its binders, the rename of its declared
names, its binders, the calls that this stage reads (`okc`), and the states of its
instances that it reads by a path, `a.n` (`oki`). -/
structure Pass where
  β : String → String
  r : Ren
  B : String → Prop
  okc : Path → String → Bool
  oki : Path → String → Bool

/-- The names that a term of a copy may read at this stage: a state of its own module. -/
def okS (c : Ctx) : Path → String → Bool := fun path x =>
  path.isEmpty && (match c.find x with
    | .state _ => true
    | _ => false)

/-- THE NAMES THAT A TERM OF A CONTEXT MAY READ AT THIS STAGE: a state of its own module
(`okS`), or a state of one of its instances by a path, `a.n` (`oki`, the table of the pass). -/
def okW (c : Ctx) (oki : Path → String → Bool) : Path → String → Bool := fun path x =>
  okS c path x || (!path.isEmpty && oki path x)

/-- A name that the stage reads is a state of the module or a state of an instance. -/
theorem okW_cases {c : Ctx} {oki : Path → String → Bool} {path : Path} {x : String}
    (h : okW c oki path x = true) : okS c path x = true ∨ oki path x = true := by
  simp only [okW, Bool.or_eq_true, Bool.and_eq_true] at h
  exact h.imp id (fun h2 => h2.2)

/-- A name with no path that the stage reads is a state of the module. -/
theorem okW_own {c : Ctx} {oki : Path → String → Bool} {x : String}
    (h : okW c oki [] x = true) : okS c [] x = true := by
  simpa [okW] using h

/-- A state of the module is a name that the stage reads. -/
theorem okW_of_own {c : Ctx} {oki : Path → String → Bool} {path : Path} {x : String}
    (h : okS c path x = true) : okW c oki path x = true := by
  simp [okW, h]

/-- The flat name of a name that a context reads: its own name under the path of the copy,
or the name of the instance and the state. -/
def sig (c : Ctx) : Path → String → String := fun path x =>
  match path with
  | [] => fl2 c.path x
  | seg :: _ => flatName seg.name x

/-- A term of a stage is a term of each wider stage. -/
theorem s1_mono {ok ok' : Path → String → Bool}
    (h : ∀ path x, ok path x = true → ok' path x = true) :
    ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true → tm.s1 ok' bs = true := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs
    simp only [Term.s1, Bool.or_eq_true] at hs ⊢
    exact hs.imp id (h path x)
  | call path x args => intro bs hs; simp [Term.s1] at hs
  | enabled path x args => intro bs hs; simp [Term.s1] at hs
  | refuse r => intro bs hs; simp [Term.s1] at hs
  | unreachable r => intro bs hs; simp [Term.s1] at hs
  | int v => intro bs _; rfl
  | bool b => intro bs _; rfl
  | setNil => intro bs _; rfl
  | un op a ih =>
    intro bs hs
    simp only [Term.s1] at hs ⊢
    exact ih bs hs
  | bin op a b iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs ⊢
    exact ⟨iha bs hs.1, ihb bs hs.2⟩
  | ite c a b ihc iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨ihc bs hs.1.1, iha bs hs.1.2⟩, ihb bs hs.2⟩
  | letE x v b ihv ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs ⊢
    exact ⟨ihv bs hs.1, ihb (x :: bs) hs.2⟩
  | range lo hi ihl ihh =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs ⊢
    exact ⟨ihl bs hs.1, ihh bs hs.2⟩
  | setCons e r ihe ihr =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs ⊢
    exact ⟨ihe bs hs.1, ihr bs hs.2⟩
  | quant all x dom body ihd ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs ⊢
    exact ⟨ihd bs hs.1, ihb (x :: bs) hs.2⟩

/-- A term that reads only states of the module is a term of the stage. -/
theorem s1_wide {c : Ctx} {oki : Path → String → Bool} {tm : Term} {bs : List String}
    (h : tm.s1 (okS c) bs = true) : tm.s1 (okW c oki) bs = true :=
  s1_mono (fun _ _ hx => okW_of_own hx) tm bs h

/-- The arguments of a call at this stage: a literal or a bound name. -/
def atomsOk (bs : List String) : List Atom → Bool
  | [] => true
  | .int _ :: rest => atomsOk bs rest
  | .name x :: rest => bs.contains x && atomsOk bs rest

mutual

/-- THE STATEMENTS OF STAGE S1: `require`, `let`, `next` on states, a call that `okc`
accepts, `choose`; each term is a term of stage S1. An `assert` is of stage S5. -/
def stmtS1 (ok okc : Path → String → Bool) (bs : List String) : Stmt → Bool
  | .require e => e.s1 ok bs
  | .letS _ e => e.s1 ok bs
  | .next ws => ws.all (fun w => ok [] w.1 && w.2.s1 ok bs)
  | .call path a args => okc path a && atomsOk bs args
  | .choose alts => altsS1 ok okc bs alts
  | .chooseIn x dom body => dom.s1 ok bs && stmtsS1 ok okc (x :: bs) body
  | _ => false

/-- The alternatives of a `choose` at stage S1. -/
def altsS1 (ok okc : Path → String → Bool) (bs : List String) : List Stmt → Bool
  | [] => true
  | a :: rest => stmtS1 ok okc bs a && altsS1 ok okc bs rest

/-- A list of statements at stage S1. -/
def stmtsS1 (ok okc : Path → String → Bool) (bs : List String) : List Stmt → Bool
  | [] => true
  | st :: rest => stmtS1 ok okc bs st && stmtsS1 ok okc (bindAfter bs st) rest

end

/-- The entry of the flat project as a context. -/
def flatCtx (fs : List File) : Ctx := .mk [] fs [] none [] none

/-- The value at a place of the state, or the refusal that names the state. -/
def slotRead (o : Option Nat) (u : St) (nm : String) : Res Int :=
  match o with
  | some i =>
    match u[i]? with
    | some v => pure v
    | none => throw "refused: a state is read where no state exists"
  | none => throw s!"refused: {nm} is no state"

/-- Two reads of one place agree; the refusals name the state by its two names. -/
theorem slotRead_agree (o : Option Nat) (u : St) (nm nm' : String) :
    Agree (slotRead o u nm) (slotRead o u nm') := by
  cases o with
  | none => exact AgreeR.err _ _
  | some i => exact Agree.rfl

/-- A plain copy reads its own place. -/
theorem curState_plain (w : World) (n : Nat) (c : Ctx) (x : String) (u : St)
    (h : c.maps = none) :
    curState w (n + 1) c x u = slotRead (w.lay.findIdx? (· == (c.path, x))) u (fullName c.path x) := by
  obtain ⟨p, f, ps, o, sc, m⟩ := c
  simp only [Ctx.maps] at h
  subst h
  rfl

/-- WHAT LINKS A COPY TO THE FLAT MODULE. `K` holds the copies of the model. For the copy
`c` with the pass `π`: the names satisfy `RenOk`; each state of the copy is a state of the
flat module at the same place of the state; each call that the stage reads reaches a copy
`c'` of `K`, and the action of `c'` is in the flat module the action after the two passes
of `c'`; each state of an instance that the stage reads by a path (`a.n`) is a state of the
copy of that instance, and a state of the flat module at the same place. -/
structure Copy (K : Ctx → Pass → Prop) (w w' : World) (fs : List File) (c : Ctx) (π : Pass) :
    Prop where
  nomaps : c.maps = none
  renok : RenOk π.β π.r (sig c) (okW c π.oki) π.B
  target : ∀ x, π.r.target x = fl2 c.path x
  stateq : ∀ x, okS c [] x = true → ∃ d', (flatCtx fs).find (fl2 c.path x) = .state d' ∧
    ∀ d, c.find x = .state d → d'.kind = d.kind
  nobool : c.path ≠ [] → ∀ x d, c.find x = .state d → d.kind ≠ .bool
  slot : ∀ x, okS c [] x = true →
    w'.lay.findIdx? (· == ([], fl2 c.path x)) = w.lay.findIdx? (· == (c.path, x))
  call : ∀ path a, π.okc path a = true →
    (∀ seg, seg ∈ path → seg.index = none) ∧
    ∃ c' π' act, K c' π' ∧
      (∀ n, descend w n c (plainPath path) = pure c' ∨
        ∃ e, e ∈ deepMsgs ∧ descend w n c (plainPath path) = .error e) ∧
      c'.find a = .action act ∧
      (flatCtx fs).find (fl2 c'.path a) = .action
        ⟨fl2 c'.path a, act.params.map π'.β,
          flStmts π'.r (act.params.map π'.β) (bpStmts π'.β act.params act.body)⟩ ∧
      π.r.callee path a = some (fl2 c'.path a) ∧
      (∀ z, z ∈ act.params → π'.B z) ∧ (∀ z, z ∈ stmtsBinders act.body → π'.B z) ∧
      stmtsS1 (okW c' π'.oki) π'.okc act.params act.body = true
  inst : ∀ path x, π.oki path x = true → ∃ seg c' d d',
    path = [seg] ∧ seg.index = none ∧
    (∀ n, descend w n c [(seg.name, none)] = pure c' ∨
      ∃ e, e ∈ deepMsgs ∧ descend w n c [(seg.name, none)] = .error e) ∧
    c'.maps = none ∧ c'.find x = .state d ∧
    (flatCtx fs).find (flatName seg.name x) = .state d' ∧
    w'.lay.findIdx? (· == (([] : IPath), flatName seg.name x)) =
      w.lay.findIdx? (· == (c'.path, x)) ∧
    lookupStatic w.proj c.files path x = .state d ∧ d'.kind = d.kind

/-- A STATE of a copy has the value of its flat state. -/
theorem read_sim {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) (n : Nat) (x : String) (primed : Bool) (s t : St)
    (hx : okS c [] x = true) :
    Agree (readName w n c [] x primed s t)
      (readName w' n (flatCtx fs) [] (fl2 c.path x) primed s t) := by
  obtain ⟨d', hd', hdk⟩ := hc.stateq x hx
  cases n with
  | zero =>
    simp only [readName]
    exact AgreeR.err _ _
  | succ n =>
    cases hf : c.find x with
    | state d =>
      simp only [readName, hf, hd']
      refine Agree.bind ?_ (fun _ => by rw [hdk d hf]; exact Agree.rfl)
      cases n with
      | zero =>
        simp only [curState]
        exact AgreeR.err _ _
      | succ n =>
        rw [curState_plain w n c x _ hc.nomaps, curState_plain w' n (flatCtx fs) _ _ rfl]
        have hs : w'.lay.findIdx? (· == ((flatCtx fs).path, fl2 c.path x)) =
            w.lay.findIdx? (· == (c.path, x)) := hc.slot x hx
        rw [hs]
        exact slotRead_agree _ _ _ _
    | _ => simp [okS, hf] at hx

/-- A STATE OF AN INSTANCE, read by its owner through the path (`a.n`), has the value of its
flat state (`a__n`). The reference goes to the copy and reads there; the flat module reads at
once, so the two depths differ. -/
theorem read_inst {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) (n n' : Nat) (path : Path) (x : String) (primed : Bool)
    (s t : St) (hx : π.oki path x = true) :
    Agree (readName w n c (plainPath path) x primed s t)
      (readName w' n' (flatCtx fs) [] (sig c path x) primed s t) := by
  obtain ⟨seg, c', d, d', hp, _, hdesc, hmaps, hfd, hfd', hslot, _, hkd⟩ := hc.inst path x hx
  subst hp
  have hnames : "depth: the names are too deep" ∈ deepMsgs := by simp [deepMsgs]
  have hinsts : "depth: the instances are too deep" ∈ deepMsgs := by simp [deepMsgs]
  show Agree (readName w n c [(seg.name, none)] x primed s t)
    (readName w' n' (flatCtx fs) [] (flatName seg.name x) primed s t)
  cases n with
  | zero => exact AgreeR.deepL hnames _
  | succ m =>
    cases n' with
    | zero => exact AgreeR.deepR hnames _
    | succ m' =>
      simp only [readName, hfd']
      rcases hdesc m with hd | ⟨e, he, hd⟩
      · rw [hd]
        simp only [pure_bind]
        cases m with
        | zero => exact AgreeR.deepL hnames _
        | succ k =>
          simp only [readName, hfd]
          cases k with
          | zero => exact AgreeR.deepL hinsts _
          | succ j =>
            cases m' with
            | zero => exact AgreeR.deepR hinsts _
            | succ j' =>
              refine Agree.bind ?_ (fun _ => by rw [hkd]; exact Agree.rfl)
              rw [curState_plain w j c' x _ hmaps, curState_plain w' j' (flatCtx fs) _ _ rfl]
              have hs : w'.lay.findIdx? (· == ((flatCtx fs).path, flatName seg.name x)) =
                  w.lay.findIdx? (· == (c'.path, x)) := hslot
              rw [hs]
              exact slotRead_agree _ _ _ _
      · rw [hd]
        exact AgreeR.deepL he _

/-- A TERM of a copy has the value of the term after the two passes, in the flat module. -/
theorem eval_ctx {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) (n k : Nat) (sc : Scope) (s t : St) (tm : Term)
    (hsc : ∀ z, z ∈ keys sc → π.B z) (hb : ∀ z, z ∈ tm.binders → π.B z)
    (hs : tm.s1 (okW c π.oki) (keys sc) = true) :
    Agree (eval .scopeFirst (decls w n c) k sc s t tm)
      (eval .scopeFirst (decls w' n (flatCtx fs)) k (mapSc π.β sc) s t
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))) := by
  refine eval_sim hc.renok s t (fun path x primed hok => ?_) k sc tm hsc hb hs
  rcases okW_cases hok with hown | hin
  · have hp : path = [] := by
      simp only [okS, Bool.and_eq_true] at hown
      exact List.isEmpty_iff.mp hown.1
    subst hp
    cases n with
    | zero =>
      simp only [decls]
      exact AgreeR.err _ _
    | succ n =>
      simp only [decls, plainPath, List.map_nil]
      exact read_sim hc n x primed s t hown
  · cases n with
    | zero =>
      simp only [decls]
      exact AgreeR.err _ _
    | succ n =>
      simp only [decls]
      exact read_inst hc n n path x primed s t hin

/-! ## The statements -/

/-- The arguments of a call after the two passes: a bound name reads the scope under its
new name. -/
theorem atomsInt_sim {D D' : Decls} {β : String → String} {r : Ren} {B : String → Prop}
    (hinj : ∀ x z, B x → B z → β x = β z → x = z) (s t : St) (sc : Scope)
    (hsc : ∀ z, z ∈ keys sc → B z) :
    ∀ args : List Atom, atomsOk (keys sc) args = true →
      atomsInt .scopeFirst D' (mapSc β sc) s t
          ((args.map (Atom.bp β (keys sc))).map (Atom.fl r (keys (mapSc β sc)))) =
        atomsInt .scopeFirst D sc s t args
  | [], _ => rfl
  | .int v :: rest, h => by
    simp only [atomsOk] at h
    have ih := atomsInt_sim (D := D) (D' := D') (r := r) hinj s t sc hsc rest h
    simp only [List.map_cons, atomsInt]
    rw [ih]
    rfl
  | .name x :: rest, h => by
    simp only [atomsOk, Bool.and_eq_true] at h
    have hmem : x ∈ keys sc := by simpa using h.1
    have hmem' : β x ∈ keys (mapSc β sc) := by
      rw [keys_mapSc]
      exact List.mem_map.mpr ⟨x, hmem, rfl⟩
    obtain ⟨v, hv⟩ := lookup_of_mem sc x hmem
    have hv' := lookup_mapSc β B hinj sc x hsc (hsc x hmem)
    have ih := atomsInt_sim (D := D) (D' := D') (r := r) hinj s t sc hsc rest h.2
    have hh : atomInt .scopeFirst D' (mapSc β sc) s t
        (Atom.fl r (keys (mapSc β sc)) (Atom.bp β (keys sc) (.name x))) =
        atomInt .scopeFirst D sc s t (.name x) := by
      simp [Atom.bp, Atom.fl, atomInt, bound, hmem, hmem', hv, hv']
    simp only [List.map_cons, atomsInt]
    rw [ih, hh]

/-- The scope of the parameters of an action after the binder pass. -/
theorem mapSc_zip (β : String → String) : ∀ (xs : List String) (vs : List Val),
    mapSc β (xs.zip vs) = (xs.map β).zip vs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, v :: vs => by
    have ih := mapSc_zip β xs vs
    simp only [mapSc] at ih
    simp [mapSc, ih]

/-- The names of the scope of the parameters, when each parameter has an argument. -/
theorem keys_zip : ∀ (xs : List String) (vs : List Val), xs.length = vs.length →
    keys (xs.zip vs) = xs
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: xs, v :: vs, h => by
    have ih := keys_zip xs vs (by simpa using h)
    simp only [keys] at ih
    simp [keys, ih]

/-- A state of a copy, by its declaration. -/
theorem okS_state {c : Ctx} {x : String} (h : okS c [] x = true) : ∃ d, c.find x = .state d := by
  cases hf : c.find x with
  | state d => exact ⟨d, rfl⟩
  | _ => simp [okS, hf] at h

/-- The path of the flat entry. -/
theorem flatCtx_path (fs : List File) : (flatCtx fs).path = [] := rfl

/-- A path that is dead on one side is dead on the other. -/
theorem alive_split {X Y : Res (List Part)} (p : Part)
    (h : AgreeF (List.map mapPart) X Y) :
    AgreeF (List.map mapPart) (if (!p.alive) = true then pure [p] else X)
      (if (!(mapPart p).alive) = true then pure [mapPart p] else Y) := by
  by_cases ha : (!p.alive) = true
  · rw [if_pos ha, if_pos (by exact ha)]
    exact AgreeR.ok rfl
  · rw [if_neg ha, if_neg (by exact ha)]
    exact h

/-- The rest of a list of statements after a call: each path goes on. -/
theorem mapM_tail {F G : Part → Res (List Part)}
    (h : ∀ q, AgreeF (List.map mapPart) (F q) (G (mapPart q))) (ps : List Part) :
    AgreeF (List.map mapPart) (do let rs ← ps.mapM F; pure rs.flatten)
      (do let rs ← (ps.map mapPart).mapM G; pure rs.flatten) :=
  AgreeR.bind (mapM_agree mapPart (List.map mapPart) F G ps (fun q _ => h q))
    (fun rs rs' hrs => by
      subst hrs
      exact AgreeR.ok (by simp [List.map_flatten]))

/-- The rest of a list of statements after a `choose`: each path of each alternative goes
on. -/
theorem flat_tail {F G : Part → Res (List Part)}
    (h : ∀ q, AgreeF (List.map mapPart) (F q) (G (mapPart q))) {X Y : Res (List (List Part))}
    (hx : AgreeF (List.map (List.map mapPart)) X Y) :
    AgreeF (List.map mapPart) (do let pss ← X; let rs ← pss.flatten.mapM F; pure rs.flatten)
      (do let pss ← Y; let rs ← pss.flatten.mapM G; pure rs.flatten) :=
  AgreeR.bind hx (fun pss pss' hp => by
    subst hp
    rw [← List.map_flatten]
    exact mapM_tail h _)

/-- `mapM` of two functions that agree, on one list. -/
theorem mapM_same {α β β' : Type} (ψ : β → β') (f : α → Res β) (g : α → Res β') (l : List α)
    (h : ∀ a, AgreeF ψ (f a) (g a)) : AgreeF (List.map ψ) (l.mapM f) (l.mapM g) := by
  have := mapM_agree id ψ f g l (fun a _ => h a)
  simpa using this

/-- THE STATEMENTS of a copy after the two passes, in the flat module: the same paths, with
the writes on the flat states and the steps under their flat names. For each copy of `K`,
each scope and each list of statements of stage S1. -/
theorem exec_sim {K : Ctx → Pass → Prop} {w w' : World} {fs : List File}
    (hK : ∀ c π, K c π → Copy K w w' fs c π) :
    ∀ (n : Nat) (c : Ctx) (π : Pass), K c π → ∀ (stmts : List Stmt) (sc : Scope) (s : St)
      (p : Part), (∀ z, z ∈ keys sc → π.B z) → (∀ z, z ∈ stmtsBinders stmts → π.B z) →
      stmtsS1 (okW c π.oki) π.okc (keys sc) stmts = true →
      AgreeF (List.map mapPart) (exec w n c sc stmts s p)
        (exec w' n (flatCtx fs) (mapSc π.β sc)
          (flStmts π.r (keys (mapSc π.β sc)) (bpStmts π.β (keys sc) stmts)) s (mapPart p)) := by
  intro n
  induction n with
  | zero =>
    intro c π _ stmts sc s p _ _ _
    simp only [exec]
    exact AgreeR.err _ _
  | succ n ih =>
    intro c π hk stmts sc s p hsc hb hs
    have hc := hK c π hk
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
        exact Agree.bind (Agree.bind (eval_ctx hc n termFuel sc s s e hsc
            (fun z hz => hbs z (by simpa [stmtBinders] using hz)) hs.1) (fun _ => Agree.rfl))
          (fun b => AgreeR.cond b (ih c π hk rest sc s p hsc hbr hs.2) (AgreeR.ok rfl))
      | letS x e =>
        simp only [stmtS1, bindAfter] at hs
        simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter]
        refine alive_split p ?_
        exact Agree.bind (eval_ctx hc n termFuel sc s s e hsc
            (fun z hz => hbs z (by simp [stmtBinders, hz])) hs.1)
          (fun v => ih c π hk rest ((x, v) :: sc) s p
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
            (eval_ctx hc n termFuel sc s s wr.2 hsc
              (fun z hz => hbs z (by
                simp only [stmtBinders]
                exact List.mem_flatMap.mpr ⟨wr, hwr, hz⟩)) hw.2)
            (fun _ => Agree.rfl)) (fun v => AgreeR.ok rfl))
        · subst hv
          have h := ih c π hk rest sc s { p with writes := p.writes ++ vals } hsc hbr hs.2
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
            simp only [descend, pure_bind, hfa, hfq, List.length_map]
            cases hl : (act.params.length != argv.length) with
            | true =>
              simp only [↓reduceIte]
              exact AgreeR.err _ _
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hlen : act.params.length = argv.length := by simpa using hl
              have hkeys := keys_zip act.params (argv.map Val.int) (by simpa using hlen)
              have h := ih c' π' hk' act.body (act.params.zip (argv.map Val.int)) s
                { p with labels := p.labels ++ [(c'.path, a, argv)] }
                (fun z hz => hBp z (hkeys ▸ hz)) hBb (by rw [hkeys]; exact hS)
              rw [keys_mapSc, hkeys, mapSc_zip] at h
              refine AgreeR.bind (by
                simpa only [mapPart, List.map_append, List.map_cons, List.map_nil, mapLabel,
                  flatCtx_path] using h) (fun ps ps' hps => ?_)
              subst hps
              exact mapM_tail (fun q => ih c π hk rest sc s q hsc hbr hs.2) ps
        · rw [hd]
          exact AgreeR.deepL he _
      | choose alts =>
        simp only [stmtS1, bindAfter] at hs
        simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter]
        refine alive_split p ?_
        refine flat_tail (fun q => ih c π hk rest sc s q hsc hbr hs.2) ?_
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
          have h := ih c π hk [alt] sc s p hsc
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
        refine Agree.bind (Agree.bind (eval_ctx hc n termFuel sc s s dom hsc
          (fun z hz => hbs z (by simp [stmtBinders, hz])) hs.1.1) (fun _ => Agree.rfl))
          (fun vs => ?_)
        refine flat_tail (fun q => ih c π hk rest sc s q hsc hbr hs.2) ?_
        exact mapM_same _ _ _ vs (fun v => ih c π hk body ((x, Val.int v) :: sc) s p
          (fun z hz => by
            rcases List.mem_cons.mp hz with h | h
            · exact h ▸ hbs x (by simp [stmtBinders])
            · exact hsc z h)
          (fun z hz => hbs z (by simp [stmtBinders, hz])) hs.1.2)

end Talia.Ref
