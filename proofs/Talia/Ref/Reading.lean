import Talia.Ref.Stage1
import Talia.Ref.Theorems

/-!
# The reading of a step formula after the rewrite

The first part of the frame theorem of `Frame.lean`. The reference reads a step formula of a
copy with the frame of the copy (`reading`, `declared`, `Inst.lean`). The flat module has one
context, its entry, and its frame is the whole model.

`reading_sim`: a formula of stage S1 with primed names has after the two passes the same
reading, on each step where one read of a step formula agrees (`AtomOk`): each step for the
entry (`atomOk_entry`), and each step that changes the copy for a copy (`atomOk_copy`).

The two sides do not use the same depth: the flat formula is one `||` deeper. So each
statement has one depth for each side (`read_sim2`, `eval_ctx2`).
-/

namespace Talia.Ref


/-- A result is the value `v`, or a refusal for depth. -/
def DeepOr {α : Type} (x : Res α) (v : α) : Prop := x = .ok v ∨ ∃ e, e ∈ deepMsgs ∧ x = .error e

/-- `DeepOr` passes through a sequence. -/
theorem DeepOr.bind {α β : Type} {x : Res α} {v : α} {f : α → Res β} {u : β} (h : DeepOr x v)
    (hf : DeepOr (f v) u) : DeepOr (x >>= f) u := by
  rcases h with rfl | ⟨e, he, rfl⟩
  · exact hf
  · exact Or.inr ⟨e, he, rfl⟩

/-- Two results that are one value, or a refusal for depth, agree. -/
theorem DeepOr.agree {α : Type} {x y : Res α} {v : α} (hx : DeepOr x v) (hy : DeepOr y v) :
    Agree x y := by
  rcases hx with rfl | ⟨e, he, rfl⟩
  · rcases hy with rfl | ⟨e, he, rfl⟩
    · exact Agree.rfl
    · exact AgreeR.deepR he _
  · exact AgreeR.deepL he _

/-- A refusal for depth. -/
theorem deep_names : "depth: the names are too deep" ∈ deepMsgs := by simp [deepMsgs]

/-- A refusal for depth. -/
theorem deep_insts : "depth: the instances are too deep" ∈ deepMsgs := by simp [deepMsgs]

/-- A refusal for depth. -/
theorem deep_formula : "depth: a formula is too deep" ∈ deepMsgs := by simp [deepMsgs]

/-- The reading of a formula that is too deep is a refusal for depth. -/
theorem refuse_deep (m : Mode) (s t : St) :
    RF.deep.rd m s t = .error "depth: a formula is too deep" := rfl

/-! ## Two depths -/

/-- A STATE of a copy has the value of its flat state, with one depth for each side. -/
theorem read_sim2 {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) (n n' : Nat) (x : String) (primed : Bool) (s t : St)
    (hx : okS c [] x = true) :
    Agree (readName w n c [] x primed s t)
      (readName w' n' (flatCtx fs) [] (fl2 c.path x) primed s t) := by
  obtain ⟨d', hd', hdk⟩ := hc.stateq x hx
  obtain ⟨d, hd⟩ := okS_state hx
  cases n with
  | zero => exact AgreeR.deepL deep_names _
  | succ n =>
    cases n' with
    | zero => exact AgreeR.deepR deep_names _
    | succ n' =>
      simp only [readName, hd, hd']
      refine Agree.bind ?_ (fun _ => by rw [hdk d hd]; exact Agree.rfl)
      cases n with
      | zero => exact AgreeR.deepL deep_insts _
      | succ n =>
        cases n' with
        | zero => exact AgreeR.deepR deep_insts _
        | succ n' =>
          rw [curState_plain w n c x _ hc.nomaps, curState_plain w' n' (flatCtx fs) _ _ rfl]
          have hs : w'.lay.findIdx? (· == ((flatCtx fs).path, fl2 c.path x)) =
              w.lay.findIdx? (· == (c.path, x)) := hc.slot x hx
          rw [hs]
          exact slotRead_agree _ _ _ _

/-- A TERM of a copy has the value of the term after the two passes, with one depth of the
names for each side. -/
theorem eval_ctx2 {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) (n n' k : Nat) (sc : Scope) (s t : St) (tm : Term)
    (hsc : ∀ z, z ∈ keys sc → π.B z) (hb : ∀ z, z ∈ tm.binders → π.B z)
    (hs : tm.s1 (okW c π.oki) (keys sc) = true) :
    Agree (eval .scopeFirst (decls w n c) k sc s t tm)
      (eval .scopeFirst (decls w' n' (flatCtx fs)) k (mapSc π.β sc) s t
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))) := by
  refine eval_sim hc.renok s t (fun path x primed hok => ?_) k sc tm hsc hb hs
  rcases okW_cases hok with hown | hin
  · have hp : path = [] := okS_nil hown
    subst hp
    cases n with
    | zero => exact AgreeR.deepL deep_names _
    | succ n =>
      cases n' with
      | zero => exact AgreeR.deepR deep_names _
      | succ n' =>
        simp only [decls, plainPath, List.map_nil]
        exact read_sim2 hc n n' x primed s t hown
  · cases n with
    | zero => exact AgreeR.deepL deep_names _
    | succ n =>
      cases n' with
      | zero => exact AgreeR.deepR deep_names _
      | succ n' =>
        simp only [decls]
        exact read_inst hc n n' path x primed s t hin

/-! ## The shapes of `reading` -/

/-- A term of stage S1 passes the check on reads by name in the scope of a binder of a step
value: it reads no property by name. -/
theorem atomOk_g (p : Project) (files : List File) (ok : Path → String → Bool)
    (hst : StaticOk p files ok) : ∀ (tm : Term) (bs : List String),
    tm.s1 ok bs = true → atomOk p files bs tm = true := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs
    simp only [Term.s1] at hs
    cases hok : ok path x with
    | true =>
      obtain ⟨d, hl⟩ := hst path x hok
      simp [atomOk, hl]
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

/-- A term of stage S1 that reads only states of its module passes the check on reads by
name in the scope of a binder of a step value. -/
theorem atomOk_s1 (p : Project) (c : Ctx) : ∀ (tm : Term) (bs : List String),
    tm.s1 (okS c) bs = true → atomOk p c.files bs tm = true :=
  atomOk_g p c.files (okS c) (static_own p c)

/-- A term whose reading is one step formula when it reads a step: a comparison or an
arithmetic term, a primed name, a set. -/
def Term.atomic : Term → Bool
  | .un .neg _ => true
  | .bin .and _ _ => false
  | .bin .or _ _ => false
  | .bin .imp _ _ => false
  | .bin _ _ _ => true
  | .ref _ _ primed => primed
  | .range _ _ => true
  | .setCons _ _ => true
  | _ => false

/-- THE READING OF AN ATOMIC TERM THAT READS A STEP is one step formula with the frame of the
context. -/
theorem reading_atomic (w : World) (n : Nat) (c : Ctx) (sc : Scope) (tm : Term)
    (h1 : primT w.proj c.files (keys sc) tm = true)
    (h2 : namedT w.proj deepFuel c.files (keys sc) tm = false) (ha : tm.atomic = true) :
    reading w (n + 1) c sc tm =
      .atom (frame w n c) (fun s t => eval .scopeFirst (decls w n c) termFuel sc s t tm >>= asBool) := by
  cases tm with
  | un op a =>
    cases op with
    | not => simp [Term.atomic] at ha
    | neg => simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | bin op a b =>
    cases op <;> first
      | (simp [Term.atomic] at ha; done)
      | simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | ref path x primed =>
    simp only [Term.atomic] at ha
    subst ha
    simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | range lo hi =>
    simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | setCons e r =>
    simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | int v => simp [Term.atomic] at ha
  | bool b => simp [Term.atomic] at ha
  | setNil => simp [Term.atomic] at ha
  | call path x args => simp [Term.atomic] at ha
  | enabled path x args => simp [Term.atomic] at ha
  | ite c0 a b => simp [Term.atomic] at ha
  | letE x v b => simp [Term.atomic] at ha
  | quant all x dom body => simp [Term.atomic] at ha
  | refuse r => simp [Term.atomic] at ha
  | unreachable r => simp [Term.atomic] at ha

/-! ## One read of a step formula on the two sides -/

/-- ONE READ OF A STEP FORMULA AGREES on the step `s -> t`: the read with the frame of the
context `c` and the read with the frame of the flat module give one truth, when the two step
formulas agree. It holds for the entry on each step (`atomOk_entry`), and for a copy on each
step that changes the copy (`atomOk_copy`). -/
def AtomOk (w w' : World) (fs : List File) (c : Ctx) (s t : St) : Prop :=
  ∀ (n n' : Nat) (m : Mode) (F F' : Res Bool), Agree F F' →
    Agree (do let a ← frame w n c s; let b ← frame w n c t; readStep m a b F)
      (do let a ← frame w' n' (flatCtx fs) s; let b ← frame w' n' (flatCtx fs) t
          readStep m a b F')

/-- One read with one frame on the two sides. -/
theorem readStep_agree (m : Mode) (a b : Frame) {F F' : Res Bool} (h : Agree F F') :
    Agree (readStep m a b F) (readStep m a b F') := by
  simp only [readStep]
  by_cases hab : b = a
  · rw [if_pos hab, if_pos hab]
    exact Agree.rfl
  · rw [if_neg hab, if_neg hab]
    exact Agree.bind h (fun _ => Agree.rfl)

/-- On a step that changes the frame, each reading of a step formula is its truth. -/
theorem rd_changed {β : Type} [DecidableEq β] (m : Mode) (a b : β) (v : Bool) (h : b ≠ a) :
    decide (m.rd (fun _ _ => v = true) a b) = v := by
  cases m <;> cases v <;> simp [Mode.rd, h]

/-- One read on a step that changes the two frames. -/
theorem readStep_changed (m : Mode) {a b a' b' : Frame} (h : b ≠ a) (h' : b' ≠ a')
    {F F' : Res Bool} (hF : Agree F F') : Agree (readStep m a b F) (readStep m a' b' F') := by
  simp only [readStep]
  rw [if_neg h, if_neg h']
  refine Agree.bind hF (fun v => ?_)
  rw [rd_changed m a b v h, rd_changed m a' b' v h']
  exact Agree.rfl

/-- The frame of the flat module is the whole state. -/
theorem frame_flat (w' : World) (fs : List File) (n' : Nat) (u : St) :
    frame w' (n' + 1) (flatCtx fs) u = pure u.toList := by
  simp [frame, flatCtx, Ctx.path]

/-- The frame of a context with the empty path is the whole state. -/
theorem frame_entry (w : World) (c : Ctx) (hp : c.path = []) (n : Nat) (u : St) :
    frame w (n + 1) c u = pure u.toList := by
  simp [frame, hp]

/-- FOR THE ENTRY one read of a step formula agrees on each step: the two frames are the
whole state. -/
theorem atomOk_entry (w w' : World) (fs : List File) (c : Ctx) (hp : c.path = []) (s t : St) :
    AtomOk w w' fs c s t := by
  intro n n' m F F' hF
  cases n with
  | zero => exact AgreeR.deepL deep_insts _
  | succ n =>
    cases n' with
    | zero => exact AgreeR.deepR deep_insts _
    | succ n' =>
      simp only [frame_flat, frame_entry w c hp, pure_bind]
      exact readStep_agree m _ _ hF

/-- The value at the place of a state, `0` where no place exists. -/
def slotGet (lay : Layout) (key : IPath × String) (u : St) : Int :=
  match lay.findIdx? (· == key) with
  | some i => (u[i]?).getD 0
  | none => 0

/-- Each state of a context has a place in the state `u`. -/
def SlotsOk (w : World) (c : Ctx) (u : St) : Prop :=
  ∀ d, d ∈ c.states → ∃ i, w.lay.findIdx? (· == (c.path, d.name)) = some i ∧ i < u.size

/-- The frame of a plain copy with no instance inside, as a value: the value of each state
of the copy. -/
def fv (w : World) (c : Ctx) (u : St) : Frame :=
  c.states.map (fun d => slotGet w.lay (c.path, d.name) u)

/-- A state of a plain copy that has a place has the value at the place. -/
theorem curState_slot (w : World) (n : Nat) (c : Ctx) (x : String) (u : St) (i : Nat)
    (hm : c.maps = none) (hi : w.lay.findIdx? (· == (c.path, x)) = some i) (hu : i < u.size) :
    curState w (n + 1) c x u = pure (slotGet w.lay (c.path, x) u) := by
  rw [curState_plain w n c x u hm]
  have hv : u[i]? = some u[i] := getElem?_pos u i hu
  simp [slotRead, slotGet, hi, hv]

/-- `mapM` of a function that gives a value for each entry. -/
theorem mapM_pure {α β : Type} (f : α → Res β) (g : α → β) : ∀ l : List α,
    (∀ a, a ∈ l → f a = pure (g a)) → l.mapM f = pure (l.map g)
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.mapM_cons, h a (by simp), mapM_pure f g l (fun x hx => h x (by simp [hx])),
      pure_bind, List.map_cons]

/-- THE FRAME OF A PLAIN COPY with no instance inside is the value of each state of the
copy. -/
theorem frame_copy (w : World) (c : Ctx) (u : St) (hp : c.path ≠ []) (hm : c.maps = none)
    (hi : c.insts = []) (hs : SlotsOk w c u) : ∀ n, DeepOr (frame w n c u) (fv w c u)
  | 0 => Or.inr ⟨_, deep_insts, rfl⟩
  | 1 => by
    cases hst : c.states with
    | nil =>
      left
      simp [frame, hp, hi, hst, fv]
      rfl
    | cons d ds =>
      right
      refine ⟨_, deep_insts, ?_⟩
      have h0 : (d :: ds).mapM (fun d => curState w 0 c d.name u) =
          .error "depth: the instances are too deep" := by
        simp only [List.mapM_cons, curState]
        rfl
      simp only [frame, hp, List.isEmpty_iff, ↓reduceIte, hst, h0]
      rfl
  | n + 2 => by
    left
    have hown : c.states.mapM (fun d => curState w (n + 1) c d.name u) =
        pure (c.states.map (fun d => slotGet w.lay (c.path, d.name) u)) :=
      mapM_pure _ _ _ (fun d hd => by
        obtain ⟨i, hi', hu⟩ := hs d hd
        exact curState_slot w n c d.name u i hm hi' hu)
    simp [frame, hp, hi, hown, fv]
    rfl

/-- FOR A PLAIN COPY one read of a step formula agrees on each step that changes the copy:
the frame of the copy changed, so the whole state changed, and each reading is the truth of
the formula. -/
theorem atomOk_copy (w w' : World) (fs : List File) (c : Ctx) (s t : St) (hp : c.path ≠ [])
    (hm : c.maps = none) (hi : c.insts = []) (hs : SlotsOk w c s) (ht : SlotsOk w c t)
    (hne : fv w c t ≠ fv w c s) : AtomOk w w' fs c s t := by
  intro n n' m F F' hF
  rcases frame_copy w c s hp hm hi hs n with h1 | ⟨e, he, h1⟩
  · rcases frame_copy w c t hp hm hi ht n with h2 | ⟨e, he, h2⟩
    · cases n' with
      | zero => exact AgreeR.deepR deep_insts _
      | succ n' =>
        have hst : t.toList ≠ s.toList := fun h => hne (by rw [Array.toList_inj.mp h])
        rw [h1, h2]
        simp only [frame_flat]
        exact readStep_changed m hne hst hF
    · rw [h1, h2]
      exact AgreeR.deepL he _
  · rw [h1]
    exact AgreeR.deepL he _

/-! ## The reading of a formula of stage S1 -/

/-- A step formula as one read: the two sides agree where one read agrees. -/
theorem whole_sim {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) (s t : St) (hat : AtomOk w w' fs c s t) (n n' : Nat) (tm : Term)
    (sc : Scope) (m : Mode) (hsc : ∀ z, z ∈ keys sc → π.B z) (hb : ∀ z, z ∈ tm.binders → π.B z)
    (hs : tm.s1 (okW c π.oki) (keys sc) = true) :
    Agree ((RF.atom (frame w n c)
        (fun s t => eval .scopeFirst (decls w n c) termFuel sc s t tm >>= asBool)).rd m s t)
      ((RF.atom (frame w' n' (flatCtx fs))
        (fun s t => eval .scopeFirst (decls w' n' (flatCtx fs)) termFuel (mapSc π.β sc) s t
          ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))) >>= asBool)).rd m s t) := by
  simp only [RF.rd]
  exact hat n n' m _ _ (Agree.bind (eval_ctx2 hc n n' termFuel sc s t tm hsc hb hs)
    (fun _ => Agree.rfl))

/-- THE TWO PASSES KEEP "A LATER `let` OF THE CHAIN BINDS A STEP VALUE" (`letStep`, the test of
`reading` at a `let`), for a term of stage S1 of a linked copy. -/
theorem letStep_tr {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) :
    ∀ (tm : Term) (sc : Scope), (∀ z, z ∈ keys sc → π.B z) →
      (∀ z, z ∈ tm.binders → π.B z) → tm.s1 (okW c π.oki) (keys sc) = true →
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
    have htc := tr_s1 hc v sc hsc hbv hs.1
    have hc1 := primT_g w.proj c.files _ (static_copy hc) v (keys sc) hs.1
    have hc2 := namedT_g w.proj c.files _ (static_copy hc) deepFuel v (keys sc) hs.1
    have hc1' := primT_s1 w'.proj (flatCtx fs) _ (keys (mapSc π.β sc)) htc.1
    have hc2' := namedT_s1 w'.proj (flatCtx fs) deepFuel _ (keys (mapSc π.β sc)) htc.1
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
    rcases ref_tr hc.renok sc hsc path x primed hs with ⟨_, _, hT⟩ | ⟨_, hT⟩
    · rw [hT]
      rfl
    · rw [hT]
      rfl
  | call path x args => intro sc _ _ hs; simp [Term.s1] at hs
  | enabled path x args => intro sc _ _ hs; simp [Term.s1] at hs
  | refuse r => intro sc _ _ hs; simp [Term.s1] at hs
  | _ => intro sc _ _ _; rfl

/-- THE READING OF A FORMULA OF STAGE S1 AFTER THE TWO PASSES. On a step where one read of a
step formula agrees (`AtomOk`), the formula of the copy and the flat formula have one truth
in each reading: the connectives, the binders of a state value and the binders of a step
value have the same shape on the two sides, and each step formula is one read. -/
theorem reading_sim {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) (s t : St) (hat : AtomOk w w' fs c s t) :
    ∀ (n n' : Nat) (tm : Term) (sc : Scope) (m : Mode), (∀ z, z ∈ keys sc → π.B z) →
      (∀ z, z ∈ tm.binders → π.B z) → tm.s1 (okW c π.oki) (keys sc) = true →
      Agree ((reading w n c sc tm).rd m s t)
        ((reading w' n' (flatCtx fs) (mapSc π.β sc)
          ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))).rd m s t) := by
  intro n
  induction n with
  | zero =>
    intro n' tm sc m _ _ _
    rw [show reading w 0 c sc tm = RF.deep from rfl, refuse_deep]
    exact AgreeR.deepL deep_formula _
  | succ n ih =>
    intro n' tm sc m hsc hb hs
    cases n' with
    | zero =>
      rw [show reading w' 0 (flatCtx fs) (mapSc π.β sc)
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))) =
          RF.deep from rfl, refuse_deep]
      exact AgreeR.deepR deep_formula _
    | succ n' =>
      have ht := tr_s1 hc tm sc hsc hb hs
      have h1 := primT_g w.proj c.files _ (static_copy hc) tm (keys sc) hs
      have h2 := namedT_g w.proj c.files _ (static_copy hc) deepFuel tm (keys sc) hs
      have h1' := primT_s1 w'.proj (flatCtx fs) _ (keys (mapSc π.β sc)) ht.1
      have h2' := namedT_s1 w'.proj (flatCtx fs) deepFuel _ (keys (mapSc π.β sc)) ht.1
      cases hp : tm.hasPrime with
      | false =>
        rw [reading_state_g w n c _ (static_copy hc) sc tm hs hp,
          reading_state w' n' (flatCtx fs) (mapSc π.β sc) _ ht.1 (ht.2.trans hp)]
        simp only [RF.rd]
        exact Agree.bind (eval_ctx2 hc n n' termFuel sc s s tm hsc hb hs) (fun _ => Agree.rfl)
      | true =>
        rw [hp] at h1
        rw [ht.2, hp] at h1'
        have hwhole := whole_sim hc s t hat n n' tm sc m hsc hb hs
        have hok := atomOk_g w.proj c.files _ (static_copy hc) tm (keys sc) hs
        have hok' := atomOk_s1 w'.proj (flatCtx fs) _ (keys (mapSc π.β sc)) ht.1
        cases tm with
        | int v => simp [Term.hasPrime] at hp
        | bool b => simp [Term.hasPrime] at hp
        | setNil => simp [Term.hasPrime] at hp
        | refuse r' => simp [Term.s1] at hs
        | unreachable r' => simp [Term.s1] at hs
        | call path x args => simp [Term.s1] at hs
        | enabled path x args => simp [Term.s1] at hs
        | ref path x primed =>
          simp only [Term.hasPrime] at hp
          subst hp
          simp only [Term.s1] at hs
          rcases ref_tr hc.renok sc hsc path x true hs with ⟨hq, _, _⟩ | ⟨_, hT⟩
          · cases hq
          · rw [hT] at h1' h2' hwhole ⊢
            rw [reading_atomic w n c sc _ h1 h2 rfl,
              reading_atomic w' n' (flatCtx fs) (mapSc π.β sc) _ h1' h2' rfl]
            exact hwhole
        | un op a =>
          simp only [Term.s1] at hs
          have hba : ∀ z, z ∈ a.binders → π.B z :=
            fun z hz => hb z (by simpa [Term.binders] using hz)
          simp only [Term.bp, Term.fl] at h1' h2' hwhole ⊢
          cases op with
          | not =>
            simp only [reading, h1, h2, h1', h2', Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, RF.rd]
            exact Agree.bind (ih n' a sc (swapMode m) hsc hba hs) (fun _ => Agree.rfl)
          | neg =>
            rw [reading_atomic w n c sc _ h1 h2 rfl,
              reading_atomic w' n' (flatCtx fs) (mapSc π.β sc) _ h1' h2' rfl]
            exact hwhole
        | bin op a b =>
          simp only [Term.s1, Bool.and_eq_true] at hs
          have hba : ∀ z, z ∈ a.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hbb : ∀ z, z ∈ b.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          simp only [Term.bp, Term.fl] at h1' h2' hwhole ⊢
          cases op
          case and =>
            simp only [reading, h1, h2, h1', h2', Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, RF.rd]
            exact Agree.bind (ih n' a sc m hsc hba hs.1)
              (fun x => AgreeR.cond x (ih n' b sc m hsc hbb hs.2) Agree.rfl)
          case or =>
            simp only [reading, h1, h2, h1', h2', Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, RF.rd]
            exact Agree.bind (ih n' a sc m hsc hba hs.1)
              (fun x => AgreeR.cond x Agree.rfl (ih n' b sc m hsc hbb hs.2))
          case imp =>
            simp only [reading, h1, h2, h1', h2', Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, RF.rd]
            exact Agree.bind (Agree.bind (ih n' a sc (swapMode m) hsc hba hs.1)
                (fun _ => Agree.rfl))
              (fun x => AgreeR.cond x Agree.rfl (ih n' b sc m hsc hbb hs.2))
          all_goals
            rw [reading_atomic w n c sc _ h1 h2 rfl,
              reading_atomic w' n' (flatCtx fs) (mapSc π.β sc) _ h1' h2' rfl]
            exact hwhole
        | range lo hi =>
          simp only [Term.bp, Term.fl] at h1' h2' hwhole ⊢
          rw [reading_atomic w n c sc _ h1 h2 rfl,
            reading_atomic w' n' (flatCtx fs) (mapSc π.β sc) _ h1' h2' rfl]
          exact hwhole
        | setCons e r' =>
          simp only [Term.bp, Term.fl] at h1' h2' hwhole ⊢
          rw [reading_atomic w n c sc _ h1 h2 rfl,
            reading_atomic w' n' (flatCtx fs) (mapSc π.β sc) _ h1' h2' rfl]
          exact hwhole
        | ite cnd a b =>
          simp only [Term.s1, Bool.and_eq_true] at hs
          have hbc : ∀ z, z ∈ cnd.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hba : ∀ z, z ∈ a.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hbb : ∀ z, z ∈ b.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hc1 := primT_g w.proj c.files _ (static_copy hc) cnd (keys sc) hs.1.1
          have hc2 := namedT_g w.proj c.files _ (static_copy hc) deepFuel cnd (keys sc) hs.1.1
          have htc := tr_s1 hc cnd sc hsc hbc hs.1.1
          have hc1' := primT_s1 w'.proj (flatCtx fs) _ (keys (mapSc π.β sc)) htc.1
          have hc2' := namedT_s1 w'.proj (flatCtx fs) deepFuel _ (keys (mapSc π.β sc)) htc.1
          rw [htc.2] at hc1'
          simp only [Term.bp, Term.fl] at h1' h2' hok' hwhole ⊢
          cases hcp : cnd.hasPrime with
          | true =>
            rw [hcp] at hc1 hc1'
            simp only [reading, h1, h2, h1', h2', hc1, hc1', hok, hok', Bool.not_true,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact hwhole
          | false =>
            rw [hcp] at hc1 hc1'
            simp only [reading, h1, h2, h1', h2', hc1, hc1', hc2, hc2', Bool.not_true,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
            refine Agree.bind (eval_ctx2 hc n n' termFuel sc s s cnd hsc hbc hs.1.1)
              (fun v => ?_)
            cases v with
            | bool bv =>
              cases bv
              · exact ih n' b sc m hsc hbb hs.2
              · exact ih n' a sc m hsc hba hs.1.2
            | int _ => exact AgreeR.err _ _
            | set _ => exact AgreeR.err _ _
        | letE x v b =>
          simp only [Term.s1, Bool.and_eq_true] at hs
          have hbv : ∀ z, z ∈ v.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hbb : ∀ z, z ∈ b.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hx : π.B x := hb x (by simp [Term.binders])
          have hc1 := primT_g w.proj c.files _ (static_copy hc) v (keys sc) hs.1
          have hc2 := namedT_g w.proj c.files _ (static_copy hc) deepFuel v (keys sc) hs.1
          have htc := tr_s1 hc v sc hsc hbv hs.1
          have hc1' := primT_s1 w'.proj (flatCtx fs) _ (keys (mapSc π.β sc)) htc.1
          have hc2' := namedT_s1 w'.proj (flatCtx fs) deepFuel _ (keys (mapSc π.β sc)) htc.1
          rw [htc.2] at hc1'
          simp only [Term.bp, Term.fl] at h1' h2' hok' hwhole ⊢
          have hsc0 : ∀ z, z ∈ keys ((x, Val.int 0) :: sc) → π.B z := fun z hz => by
            rcases List.mem_cons.mp hz with h | h
            · exact h ▸ hx
            · exact hsc z h
          have hls : letStep w'.proj (flatCtx fs).files (π.β x :: keys (mapSc π.β sc))
              ((b.bp π.β (x :: keys sc)).fl π.r (π.β x :: keys (mapSc π.β sc))) =
                letStep w.proj c.files (x :: keys sc) b :=
            letStep_tr hc b ((x, .int 0) :: sc) hsc0 hbb hs.2
          cases hcp : v.hasPrime with
          | true =>
            rw [hcp] at hc1 hc1'
            simp only [reading, h1, h2, h1', h2', hc1, hc1', hok, hok', Bool.true_or,
              Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact hwhole
          | false =>
            rw [hcp] at hc1 hc1'
            cases hlr : letStep w.proj c.files (x :: keys sc) b with
            | true =>
              rw [hlr] at hls
              simp only [reading, h1, h2, h1', h2', hc1, hc1', hlr, hls, hok, hok',
                Bool.false_or, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact hwhole
            | false =>
              rw [hlr] at hls
              simp only [reading, h1, h2, h1', h2', hc1, hc1', hlr, hls, hc2, hc2', Bool.false_or,
                Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
              refine Agree.bind (eval_ctx2 hc n n' termFuel sc s s v hsc hbv hs.1) (fun val => ?_)
              exact ih n' b ((x, val) :: sc) m
                (fun z hz => by
                  rcases List.mem_cons.mp hz with h | h
                  · exact h ▸ hx
                  · exact hsc z h)
                hbb hs.2
        | quant all x dom body =>
          simp only [Term.s1, Bool.and_eq_true] at hs
          have hbd : ∀ z, z ∈ dom.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hbb : ∀ z, z ∈ body.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hx : π.B x := hb x (by simp [Term.binders])
          have hc1 := primT_g w.proj c.files _ (static_copy hc) dom (keys sc) hs.1
          have hc2 := namedT_g w.proj c.files _ (static_copy hc) deepFuel dom (keys sc) hs.1
          have htc := tr_s1 hc dom sc hsc hbd hs.1
          have hc1' := primT_s1 w'.proj (flatCtx fs) _ (keys (mapSc π.β sc)) htc.1
          have hc2' := namedT_s1 w'.proj (flatCtx fs) deepFuel _ (keys (mapSc π.β sc)) htc.1
          rw [htc.2] at hc1'
          simp only [Term.bp, Term.fl] at h1' h2' hok' hwhole ⊢
          have hbody : ∀ val : Int,
              Agree ((reading w n c ((x, Val.int val) :: sc) body).rd m s t)
                ((reading w' n' (flatCtx fs) ((π.β x, Val.int val) :: mapSc π.β sc)
                  ((body.bp π.β (x :: keys sc)).fl π.r (π.β x :: keys (mapSc π.β sc)))).rd m s t) :=
            fun val => ih n' body ((x, Val.int val) :: sc) m
              (fun z hz => by
                rcases List.mem_cons.mp hz with h | h
                · exact h ▸ hx
                · exact hsc z h)
              hbb hs.2
          cases hcp : dom.hasPrime with
          | true =>
            rw [hcp] at hc1 hc1'
            simp only [reading, h1, h2, h1', h2', hc1, hc1', hok, hok', Bool.not_true,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact hwhole
          | false =>
            rw [hcp] at hc1 hc1'
            cases all
            · simp only [reading, h1, h2, h1', h2', hc1, hc1', hc2, hc2', Bool.not_true,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
              exact Agree.bind (Agree.bind (eval_ctx2 hc n n' termFuel sc s s dom hsc hbd hs.1)
                (fun _ => Agree.rfl)) (fun vs => existsInts_agree hbody vs)
            · simp only [reading, h1, h2, h1', h2', hc1, hc1', hc2, hc2', Bool.not_true,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
              exact Agree.bind (Agree.bind (eval_ctx2 hc n n' termFuel sc s s dom hsc hbd hs.1)
                (fun _ => Agree.rfl)) (fun vs => forallInts_agree hbody vs)

end Talia.Ref
