import Talia.Ref.Frame
import Talia.Ref.Graph

/-!
# The steps of the flat module are the steps of the reference

`exec_sim` (`Correct.lean`) gives the paths of the `step` block on the two sides: the same
guards, the writes on the flat states, the steps under their flat names. This file goes from
the paths to the next states:

1. `exec_inv`: each write of a path of stage S1 is a write to a state of a known copy;
2. `applyLoop_agree`, `applyLoop_size`: the writes of a path give one next state on the two
   sides (the flat state of a copy is at the place of the state of the copy), and the next
   state has the size of the state;
3. `succ_sim`: the steps from a state (`succOf`) are related as `explore_agree` needs
   (`SuccRel`, `Graph.lean`).
-/

namespace Talia.Ref

/-- Each value that a result can hold satisfies `P`. -/
def AllOk {α : Type} (P : α → Prop) (x : Res α) : Prop := ∀ a, x = .ok a → P a

/-- A value that satisfies `P`. -/
theorem AllOk.ret {α : Type} {P : α → Prop} {a : α} (h : P a) : AllOk P (.ok a : Res α) := by
  intro b hb
  cases hb
  exact h

/-- A failure holds no value. -/
theorem AllOk.err {α : Type} {P : α → Prop} (e : String) : AllOk P (.error e : Res α) := by
  intro b hb
  cases hb

/-- Each value satisfies the true property. -/
theorem AllOk.any {α : Type} (x : Res α) : AllOk (fun _ => True) x := fun _ _ => trivial

/-- `AllOk` passes through a sequence. -/
theorem AllOk.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : Res α} {f : α → Res β}
    (hx : AllOk P x) (hf : ∀ a, P a → AllOk Q (f a)) : AllOk Q (x >>= f) := by
  cases x with
  | error e => exact AllOk.err e
  | ok a => exact hf a (hx a rfl)

/-- `AllOk` passes through `mapM`. -/
theorem AllOk.mapM {α β : Type} {P : β → Prop} (f : α → Res β) : ∀ l : List α,
    (∀ a, a ∈ l → AllOk P (f a)) → AllOk (fun bs => ∀ b, b ∈ bs → P b) (l.mapM f)
  | [], _ => by
    simp only [List.mapM_nil]
    exact AllOk.ret (by simp)
  | a :: l, h => by
    simp only [List.mapM_cons]
    exact AllOk.bind (h a (by simp)) (fun b hb =>
      AllOk.bind (AllOk.mapM f l (fun x hx => h x (by simp [hx]))) (fun bs hbs =>
        AllOk.ret (fun y hy => by
          rcases List.mem_cons.mp hy with h1 | h1
          · exact h1 ▸ hb
          · exact hbs y h1)))

/-- Agreement with a property of each value of the first result. -/
theorem AgreeR.with {α β : Type} {R : α → β → Prop} {P : α → Prop} {x : Res α} {y : Res β}
    (h : AgreeR R x y) (hp : AllOk P x) : AgreeR (fun a b => R a b ∧ P a) x y := by
  rcases h with ⟨a, b, h1, h2, hr⟩ | h
  · exact Or.inl ⟨a, b, h1, h2, hr, hp a h1⟩
  · exact Or.inr h

/-! ## The writes of a path -/

/-- A write to a state of a known copy. -/
def GoodWrite (K : Ctx → Pass → Prop) (wr : IPath × String × Int) : Prop :=
  ∃ c π, K c π ∧ wr.1 = c.path ∧ okS c [] wr.2.1 = true

/-- Each write of a path is a write to a state of a known copy. -/
def GoodPart (K : Ctx → Pass → Prop) (p : Part) : Prop := ∀ wr, wr ∈ p.writes → GoodWrite K wr

/-- Each path of a list. -/
abbrev GoodParts (K : Ctx → Pass → Prop) (ps : List Part) : Prop := ∀ q, q ∈ ps → GoodPart K q

/-- The rest of a list of statements keeps the property on each path. -/
theorem good_tail {K : Ctx → Pass → Prop} {F : Part → Res (List Part)}
    (hF : ∀ q, GoodPart K q → AllOk (GoodParts K) (F q)) (ps : List Part)
    (hps : GoodParts K ps) :
    AllOk (GoodParts K) (do let rs ← ps.mapM F; pure rs.flatten) :=
  AllOk.bind (AllOk.mapM F ps (fun q hq => hF q (hps q hq))) (fun rs hrs =>
    AllOk.ret (fun q hq => by
      obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
      exact hrs l hl q hql))

/-- An alternative of a `choose` of stage S1 is a statement of stage S1. -/
theorem altsS1_mem {ok okc : Path → String → Bool} {bs : List String} : ∀ alts : List Stmt,
    altsS1 ok okc bs alts = true → ∀ alt, alt ∈ alts → stmtS1 ok okc bs alt = true
  | [], _, alt, h => by simp at h
  | a :: r, hs, alt, h => by
    simp only [altsS1, Bool.and_eq_true] at hs
    rcases List.mem_cons.mp h with h1 | h1
    · exact h1 ▸ hs.1
    · exact altsS1_mem r hs.2 alt h1

/-- EACH WRITE OF A PATH OF STAGE S1 IS A WRITE TO A STATE OF A KNOWN COPY: a `next` writes
states of its own module, and a call runs an action of a known copy. -/
theorem exec_inv {K : Ctx → Pass → Prop} {w w' : World} {fs : List File}
    (hK : ∀ c π, K c π → Copy K w w' fs c π) :
    ∀ (n : Nat) (c : Ctx) (π : Pass), K c π → ∀ (stmts : List Stmt) (sc : Scope) (s : St)
      (p : Part), stmtsS1 (okW c π.oki) π.okc (keys sc) stmts = true → GoodPart K p →
      AllOk (GoodParts K) (exec w n c sc stmts s p) := by
  intro n
  induction n with
  | zero =>
    intro c π _ stmts sc s p _ _
    exact AllOk.err _
  | succ n ih =>
    intro c π hk stmts sc s p hs hp
    have hc := hK c π hk
    have hone : GoodParts K [p] := fun q hq => by
      rw [List.mem_singleton.mp hq]
      exact hp
    cases stmts with
    | nil =>
      simp only [exec]
      exact AllOk.ret hone
    | cons st rest =>
      simp only [stmtsS1, Bool.and_eq_true] at hs
      cases st with
      | assert nm e => simp [stmtS1] at hs
      | refuse r' => simp [stmtS1] at hs
      | require e =>
        simp only [stmtS1, bindAfter] at hs
        simp only [exec]
        split
        · exact AllOk.ret hone
        · exact AllOk.bind (AllOk.any _) (fun b _ => by
            cases b
            · exact AllOk.ret (fun q hq => by
                rw [List.mem_singleton.mp hq]
                exact hp)
            · exact ih c π hk rest sc s p hs.2 hp)
      | letS x e =>
        simp only [stmtS1, bindAfter] at hs
        simp only [exec]
        split
        · exact AllOk.ret hone
        · exact AllOk.bind (AllOk.any _) (fun v _ => ih c π hk rest ((x, v) :: sc) s p hs.2 hp)
      | next ws =>
        simp only [stmtS1, bindAfter] at hs
        simp only [exec]
        split
        · exact AllOk.ret hone
        · refine AllOk.bind (P := fun vals => ∀ v, v ∈ vals → GoodWrite K v)
            (AllOk.mapM _ ws (fun wr hwr => ?_)) (fun vals hvals => ?_)
          · have hw := List.all_eq_true.mp hs.1 wr hwr
            simp only [Bool.and_eq_true] at hw
            have hw1 := okW_own hw.1
            obtain ⟨d, hd⟩ := okS_state hw1
            simp only [hd]
            exact AllOk.bind (AllOk.any _) (fun _ _ => AllOk.bind (AllOk.any _) (fun v _ =>
              AllOk.ret (P := GoodWrite K) ⟨c, π, hk, rfl, hw1⟩))
          · exact ih c π hk rest sc s { p with writes := p.writes ++ vals } hs.2
              (fun wr hwr => by
                rcases List.mem_append.mp hwr with h | h
                · exact hp wr h
                · exact hvals wr h)
      | call path a args =>
        simp only [stmtS1, bindAfter, Bool.and_eq_true] at hs
        obtain ⟨hpl, c', π', act, hk', hdesc, hfa, _, _, _, _, hS⟩ := hc.call path a hs.1.1
        simp only [exec]
        split
        · exact AllOk.ret hone
        · rw [resolvePath_plain .scopeFirst _ sc s s path hpl]
          simp only [pure_bind]
          refine AllOk.bind (AllOk.any _) (fun argv _ => ?_)
          rcases hdesc n with hd | ⟨er, _, hd⟩
          · rw [hd]
            simp only [pure_bind, hfa]
            cases hl : (act.params.length != argv.length) with
            | true =>
              simp only [↓reduceIte]
              exact AllOk.err _
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hlen : act.params.length = argv.length := by simpa using hl
              have hkeys := keys_zip act.params (argv.map Val.int) (by simpa using hlen)
              exact AllOk.bind (ih c' π' hk' act.body _ s _ (by rw [hkeys]; exact hS) hp)
                (fun ps hps => good_tail (fun q hq => ih c π hk rest sc s q hs.2 hq) ps hps)
          · rw [hd]
            exact AllOk.err _
      | choose alts =>
        simp only [stmtS1, bindAfter] at hs
        simp only [exec]
        split
        · exact AllOk.ret hone
        · exact AllOk.bind (P := fun pss => ∀ ps, ps ∈ pss → GoodParts K ps)
            (AllOk.mapM _ alts (fun alt halt => ih c π hk [alt] sc s p
              (by simp [stmtsS1, altsS1_mem alts hs.1 alt halt]) hp))
            (fun pss hpss => good_tail (fun q hq => ih c π hk rest sc s q hs.2 hq) pss.flatten
              (fun q hq => by
                obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
                exact hpss l hl q hql))
      | chooseIn x dom body =>
        simp only [stmtS1, bindAfter, Bool.and_eq_true] at hs
        simp only [exec]
        split
        · exact AllOk.ret hone
        · exact AllOk.bind (AllOk.any _) (fun vs _ =>
            AllOk.bind (P := fun pss => ∀ ps, ps ∈ pss → GoodParts K ps)
              (AllOk.mapM _ vs (fun v _ => ih c π hk body ((x, Val.int v) :: sc) s p hs.1.2 hp))
              (fun pss hpss => good_tail (fun q hq => ih c π hk rest sc s q hs.2 hq) pss.flatten
                (fun q hq => by
                  obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
                  exact hpss l hl q hql)))

/-! ## The next state -/

/-- THE WRITES OF A PATH GIVE ONE NEXT STATE ON THE TWO SIDES, when each write has in the
flat layout the place that it has in the layout of the reference. -/
theorem applyLoop_agree (lay lay' : Layout) : ∀ (ws : List (IPath × String × Int)) (t : St)
    (done : List Nat),
    (∀ wr, wr ∈ ws → lay'.findIdx? (· == (([] : IPath), fl2 wr.1 wr.2.1)) =
      lay.findIdx? (· == (wr.1, wr.2.1))) →
    Agree (applyLoop lay ws t done) (applyLoop lay' (ws.map mapWrite) t done)
  | [], t, done, _ => Agree.rfl
  | wr :: rest, t, done, h => by
    have h0 := h wr (by simp)
    have ih := fun t' done' => applyLoop_agree lay lay' rest t' done'
      (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, applyLoop, mapWrite, h0]
    cases lay.findIdx? (· == (wr.1, wr.2.1)) with
    | none => exact AgreeR.err _ _
    | some i =>
      simp only
      split
      · exact AgreeR.err _ _
      · split
        · exact AgreeR.err _ _
        · exact ih _ _

/-- The next state has the size of the state. -/
theorem applyLoop_size (lay : Layout) : ∀ (ws : List (IPath × String × Int)) (t : St)
    (done : List Nat), AllOk (fun t' => t'.size = t.size) (applyLoop lay ws t done)
  | [], t, done => AllOk.ret rfl
  | wr :: rest, t, done => by
    simp only [applyLoop]
    cases lay.findIdx? (· == (wr.1, wr.2.1)) with
    | none => exact AllOk.err _
    | some i =>
      simp only
      split
      · exact AllOk.err _
      · split
        · exact AllOk.err _
        · intro t' ht'
          have h := applyLoop_size lay rest _ _ t' ht'
          simpa using h

/-- A write to a state of a known copy has one place on the two sides. -/
theorem good_slot {K : Ctx → Pass → Prop} {w w' : World} {fs : List File}
    (hK : ∀ c π, K c π → Copy K w w' fs c π) (wr : IPath × String × Int)
    (h : GoodWrite K wr) :
    w'.lay.findIdx? (· == (([] : IPath), fl2 wr.1 wr.2.1)) =
      w.lay.findIdx? (· == (wr.1, wr.2.1)) := by
  obtain ⟨c, π, hk, hp, hok⟩ := h
  rw [hp]
  exact (hK c π hk).slot wr.2.1 hok

/-- The flat steps of a list of paths. -/
theorem filter_alive (ps : List Part) :
    (ps.map mapPart).filter (·.alive) = (ps.filter (·.alive)).map mapPart := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.filter_cons, mapPart]
    split
    · simp only [List.map_cons, mapPart]
      rw [← ih]
    · exact ih

/-- The steps from a state, as `succOf` builds them from the paths of a list of statements. -/
def succFrom (w : World) (c : Ctx) (sc : Scope) (stmts : List Stmt) (s : St) : Res Succ := do
  let ps ← exec w deepFuel c sc stmts s {}
  let outs ← (ps.filter (·.alive)).mapM (fun p => do
    let t ← applyWrites w.lay s p.writes
    pure ({ next := t, labels := p.labels } : StepOut))
  pure { outs := outs, events := ps.flatMap (·.events) }

/-- `succOf` of a project with NO ACTION CONSTRAINT is `succFrom` in the context of the entry:
the steps of before (`succOf_eq` before the twenty-second part, with no hypothesis). -/
theorem succOf_plain (w : World) (stmts : List Stmt) (s : St)
    (hc : entryConstraints w.proj = []) :
    succOf w stmts s = succFrom w (entryCtx w.proj) [] stmts s := by
  unfold succOf succFrom
  rw [hc]
  rfl

/-- A bind that gives a result. -/
theorem bindOk_elim {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A bind of a result. -/
theorem bindOk_intro {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {a : α} {b : β}
    (hx : x = .ok a) (h : f a = .ok b) : x >>= f = .ok b := by
  rw [hx]
  exact h

/-- A `mapM` with a function that gives a result only where another one gives the same result. -/
theorem mapM_weaken {α β ε : Type} (f g : α → Except ε β)
    (hfg : ∀ a b, f a = .ok b → g a = .ok b) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → l.mapM g = .ok r
  | [], r, h => by
    simp only [List.mapM_nil] at h ⊢
    exact h
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h ⊢
    obtain ⟨b, hb, h1⟩ := bindOk_elim h
    obtain ⟨bs, hbs, h2⟩ := bindOk_elim h1
    exact bindOk_intro (hfg a b hb) (bindOk_intro (mapM_weaken f g hfg l bs hbs) h2)

/-- A `mapM` with a function that gives a result only where another one gives the image of
the result. -/
theorem mapM_weakenMap {α β ε : Type} (f g : α → Except ε β) (k : β → β)
    (hfg : ∀ a b, f a = .ok b → g a = .ok (k b)) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → l.mapM g = .ok (r.map k)
  | [], r, h => by
    simp only [List.mapM_nil] at h ⊢
    cases h
    rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h ⊢
    obtain ⟨b, hb, h1⟩ := bindOk_elim h
    obtain ⟨bs, hbs, h2⟩ := bindOk_elim h1
    cases h2
    exact bindOk_intro (hfg a b hb) (bindOk_intro (mapM_weakenMap f g k hfg l bs hbs) rfl)

/-- AN ACTION CONSTRAINT DROPS NO STEP: when `succOf` gives the steps from a state, they are
the steps with no constraint (`succFrom`), each with the flag `stop` (the step fails a
constraint: "a step that fails the action constraint is still taken"), and the
same asserts. -/
theorem succOf_sub (w : World) (stmts : List Stmt) (s : St) (r : Succ)
    (h : succOf w stmts s = .ok r) : succFrom w (entryCtx w.proj) [] stmts s =
      .ok { r with outs := r.outs.map (fun o => { o with stop := false }) } := by
  have hfg : ∀ (a : Part) (b : StepOut),
      (do
        let t ← applyWrites w.lay s a.writes
        let stop ← stepStops w (entryConstraints w.proj) s t
        pure ({ next := t, labels := a.labels, stop := stop } : StepOut) : Res StepOut) = .ok b →
      (do
        let t ← applyWrites w.lay s a.writes
        pure ({ next := t, labels := a.labels } : StepOut) : Res StepOut) =
        .ok { b with stop := false } := by
    intro a b hab
    obtain ⟨t, ht, h3⟩ := bindOk_elim hab
    obtain ⟨u, _, h4⟩ := bindOk_elim h3
    cases h4
    exact bindOk_intro ht rfl
  unfold succOf at h
  obtain ⟨ps, hx, h1⟩ := bindOk_elim h
  obtain ⟨outs, hm, h2⟩ := bindOk_elim h1
  cases h2
  unfold succFrom
  exact bindOk_intro hx (bindOk_intro (mapM_weakenMap _ _ _ hfg _ outs hm) rfl)

/-- A STEP THAT FAILS AN ACTION CONSTRAINT IS TAKEN AND STOPPED: when a constraint, read at the
framed place, is false on a step that changes a state, `stepStops` says true (the state that
the step reaches is checked and not expanded). -/
theorem stepStops_fails (w : World) (E : Term) (cs : List Term) (s t : St)
    (hst : (s == t) = false)
    (h : (reading w deepFuel (entryCtx w.proj) [] E).rd .framed s t = .ok false) :
    stepStops w (E :: cs) s t = .ok true := by
  unfold stepStops acHolds
  simp only [hst, Bool.false_eq_true, ↓reduceIte, h]
  rfl

/-- A constraint that holds passes the step to the next constraint. -/
theorem stepStops_holds (w : World) (E : Term) (cs : List Term) (s t : St)
    (h : acHolds w E s t = .ok true) : stepStops w (E :: cs) s t = stepStops w cs s t := by
  rw [stepStops.eq_2, h]
  rfl

/-- ON A STEP THAT CHANGES A STATE, AN ACTION CONSTRAINT is read at the framed place: the frame
of the entry is the whole state and it changed, so a step part of the entry is read as written,
and a read of an instance has the frame of the instance. -/
theorem acHolds_framed (w : World) (E : Term) (s t : St) (hst : (s == t) = false) :
    acHolds w E s t = (reading w deepFuel (entryCtx w.proj) [] E).rd .framed s t := by
  unfold acHolds
  simp only [hst, Bool.false_eq_true, ↓reduceIte]

/-- ON A STEP THAT CHANGES NO STATE, AN ACTION CONSTRAINT is its reading on that step
(`stutRF`): a step part of the entry is read as written on `(s, s)`, a read of a step invariant
of an instance at its sign (its instance is unchanged), as the checker evaluates the flat text
there. Before 2026-11-14 (the stutter repair) a constraint with a step part of the entry and a read by
name was refused there (`acStutter`). -/
theorem acHolds_stutter (w : World) (E : Term) (s t : St) (hst : (s == t) = true) :
    acHolds w E s t = (stutRF w deepFuel (entryCtx w.proj) [] E).rd .framed s t := by
  unfold acHolds
  simp only [hst, ↓reduceIte]

/-- ON A STEP THAT CHANGES NO STATE, THE NAME OF A STEP INVARIANT OF THE ENTRY IS ITS BODY: its
reading there is the reading of its body, with no frame of the entry around it (the framed
reading would make it true: the whole state is unchanged). The checker evaluates the name as its
body (`explore/compiled_eval/calls.rs`); the name of a formula of the owner is the reading of its
formula. -/
theorem stutRF_name (w : World) (n : Nat) (x : String) (pr : Property)
    (hd : lookupStatic w.proj (entryCtx w.proj).files [] x = .prop pr)
    (hs : namedT w.proj deepFuel (entryCtx w.proj).files [] (.ref [] x false) = true) :
    stutRF w (n + 1 + 1) (entryCtx w.proj) [] (.ref [] x false) =
      stutRF w (n + 1) (entryCtx w.proj) [] pr.body := by
  simp only [stutRF, List.map_nil, hs, hd, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte] <;> rfl

/-- THE STEPS FROM A STATE ARE THE SAME ON THE TWO SIDES: for the statements of a known copy
(the `step` block of the entry) and the statements after the two passes, each step has one
next state, and its names are the flat names; each next state has the size of the state. -/
theorem succ_sim {K : Ctx → Pass → Prop} {w w' : World} {fs : List File}
    (hK : ∀ c π, K c π → Copy K w w' fs c π) (c : Ctx) (π : Pass) (hk : K c π)
    (stmts : List Stmt) (hb : ∀ z, z ∈ stmtsBinders stmts → π.B z)
    (hs : stmtsS1 (okW c π.oki) π.okc [] stmts = true) (N : Nat) (s : St) (hN : s.size = N) :
    AgreeR (SuccRel mapLabel id (fun u => u.size = N)) (succFrom w c [] stmts s)
      (succFrom w' (flatCtx fs) [] (flStmts π.r [] (bpStmts π.β [] stmts)) s) := by
  have hnil : ∀ z, z ∈ keys ([] : Scope) → π.B z := fun z hz => by simp [keys] at hz
  have hsim : AgreeF (List.map mapPart) (exec w deepFuel c [] stmts s {})
      (exec w' deepFuel (flatCtx fs) [] (flStmts π.r [] (bpStmts π.β [] stmts)) s {}) :=
    exec_sim hK deepFuel c π hk stmts [] s {} hnil hb hs
  have hinv := exec_inv hK deepFuel c π hk stmts [] s {} hs (fun wr hwr => by simp at hwr)
  refine AgreeR.bind (AgreeR.with hsim hinv) (fun ps ps' hps => ?_)
  obtain ⟨hmap, hgood⟩ := hps
  subst hmap
  rw [filter_alive]
  have houts : AgreeR (fun (outs outs' : List StepOut) => outs' = outs.map (mapOut mapLabel) ∧
      ∀ o, o ∈ outs → o.next.size = N)
      ((ps.filter (·.alive)).mapM (fun p => do
        let t ← applyWrites w.lay s p.writes
        pure ({ next := t, labels := p.labels } : StepOut)))
      (((ps.filter (·.alive)).map mapPart).mapM (fun p => do
        let t ← applyWrites w'.lay s p.writes
        pure ({ next := t, labels := p.labels } : StepOut))) := by
    refine AgreeR.with (mapM_agree mapPart (mapOut mapLabel) _ _ _ (fun q hq => ?_))
      (AllOk.mapM _ _ (fun q _ => ?_))
    · have hq' : GoodPart K q := hgood q (List.mem_filter.mp hq).1
      exact Agree.bind (applyLoop_agree w.lay w'.lay q.writes s []
        (fun wr hwr => good_slot hK wr (hq' wr hwr))) (fun t => AgreeR.ok rfl)
    · exact AllOk.bind (applyLoop_size w.lay q.writes s []) (fun t ht => AllOk.ret (ht.trans hN))
  refine AgreeR.bind houts (fun outs outs' ho => ?_)
  obtain ⟨ho1, ho2⟩ := ho
  subst ho1
  exact AgreeR.ok ⟨rfl, by simp [List.flatMap_map, mapPart], ho2⟩

end Talia.Ref
