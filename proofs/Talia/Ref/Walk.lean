import Talia.Ref.Stage2
import Talia.Ref.Act

/-!
# Stage S2: the reading of a walked formula that reads a primed name

Limit first. This file covers a formula of a COPY whose step reads are primed names and tests
of actions with no parameter of the own module, by name: a term of the wider stage (`okX`:
bound names, states, such actions). It does not cover a test with arguments, a test of an
action of an instance, a read of a step invariant by name or a formula of the owner. It needs
the check `Term.letHeadC`: a `let` chain that binds a step value starts with a `let` that
binds a step value. Without it the reference and the rewrite differ on a fault of the first
value ("A difference found by the proof").

`tw_reading`: the walk of the checker (`tw`) on a term of the stage gives a term `T`, and the
reading of the reference at the place `(ev, neg)` agrees with the reading of `T` after the
rename in the flat module, on EACH step (also a step that leaves the copy unchanged).

- The walk and `reading` go down the same connectives.
- At a leaf the reference has ONE read with the frame of the copy. The flat module has
  `!unchanged && F'` (angle) or `unchanged || F'` (framed), read with the frame of the model.
  `unch_copy_rd`: `unchanged` is true exactly when the frame of the copy is unchanged.
-/

namespace Talia.Ref

/-! ## The place of the walk and the mode of the reading -/

/-- The reading at a place of the walk: angle when `ev != neg`, else framed. -/
def modeOf (ev neg : Bool) : Mode := if ev != neg then .angle else .framed

/-- Under one more `!` the place has the other reading. -/
theorem modeOf_not (ev neg : Bool) : modeOf ev (!neg) = swapMode (modeOf ev neg) := by
  cases ev <;> cases neg <;> rfl

/-- A `let` of the chain binds a primed value. -/
def Term.chainP : Term → Bool
  | .letE _ v b => v.hasPrime || b.chainP
  | _ => false

/-- THE CHECK ON THE `let` CHAINS of a formula that the walk follows: a chain that binds a
step value starts with a `let` that binds a step value. The walk makes the whole chain one
step formula; the reference binds a first value that reads no step outside the frame. The two
differ when that value has no value. -/
def Term.letHead : Term → Bool
  | .un .not a => a.letHead
  | .bin .and a b => a.letHead && b.letHead
  | .bin .or a b => a.letHead && b.letHead
  | .bin .imp a b => a.letHead && b.letHead
  | .ite c a b => c.hasPrime || (a.letHead && b.letHead)
  | .letE _ v b => v.hasPrime || (!b.chainP && b.letHead)
  | .quant _ _ dom body => dom.hasPrime || body.letHead
  | _ => true

/-- A `let` of the chain binds a step value (a primed value or a test of an action), with the
bound names `bs`. -/
def Term.chainC (c : Ctx) : List String → Term → Bool
  | bs, .letE x v b => v.stepC c bs || b.chainC c (x :: bs)
  | _, _ => false

/-- THE CHECK ON THE `let` CHAINS, WITH THE TESTS OF ACTIONS (`Term.letHead` with "reads a
step" of the wider stage, `Term.stepC`): a chain that binds a step value starts with a `let`
that binds a step value. -/
def Term.letHeadC (c : Ctx) : List String → Term → Bool
  | bs, .un .not a => a.letHeadC c bs
  | bs, .bin .and a b => a.letHeadC c bs && b.letHeadC c bs
  | bs, .bin .or a b => a.letHeadC c bs && b.letHeadC c bs
  | bs, .bin .imp a b => a.letHeadC c bs && b.letHeadC c bs
  | bs, .ite cnd a b => cnd.stepC c bs || (a.letHeadC c bs && b.letHeadC c bs)
  | bs, .letE x v b => v.stepC c bs || (!b.chainC c (x :: bs) && b.letHeadC c (x :: bs))
  | bs, .quant _ x dom body => dom.stepC c bs || body.letHeadC c (x :: bs)
  | _, _ => true

/-- "A LATER `let` OF THE CHAIN BINDS A STEP VALUE" of the reference (`letStep`) is `Term.chainC`
for a term of the wider stage of a copy: a value reads a step in its own text exactly when it
reads a step of the wider stage (`hp`), and it reads no step invariant by name (`hn`). -/
theorem letStep_chainC (p : Project) (c : Ctx) (ok : Path → String → Bool)
    (hp : ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true →
      primT p c.files bs tm = tm.stepC c bs)
    (hn : ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true →
      namedT p deepFuel c.files bs tm = false) :
    ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true →
      letStep p c.files bs tm = tm.chainC c bs := by
  intro tm
  induction tm with
  | letE x v b _ ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [letStep, Term.chainC, hp v bs hs.1, hn v bs hs.1, Bool.not_false, Bool.and_true,
      ihb (x :: bs) hs.2]
  | _ => intro bs _; rfl

/-! ## Small facts on `RF.rd` and on `reading` -/

/-- The reading at depth 0. -/
theorem reading_zero (w : World) (c : Ctx) (sc : Scope) (tm : Term) :
    reading w 0 c sc tm = RF.deep := rfl

/-- The reading of a negation that reads a step. -/
theorem reading_not (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a : Term)
    (h1 : primT w.proj c.files (keys sc) (.un .not a) = true)
    (h2 : namedT w.proj deepFuel c.files (keys sc) (.un .not a) = false) :
    reading w (n + 1) c sc (.un .not a) = .not (reading w n c sc a) := by
  simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The reading of an implication that reads a step. -/
theorem reading_imp (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h1 : primT w.proj c.files (keys sc) (.bin .imp a b) = true)
    (h2 : namedT w.proj deepFuel c.files (keys sc) (.bin .imp a b) = false) :
    reading w (n + 1) c sc (.bin .imp a b) =
      .or (.not (reading w n c sc a)) (reading w n c sc b) := by
  simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `!U && A` where `U` is true: false, and `A` is not read. -/
theorem rd_and_not_true (RU RA : RF) (m : Mode) (s t : St)
    (h : RU.rd (swapMode m) s t = .ok true) :
    (RF.and (RF.not RU) RA).rd m s t = pure false := by
  simp only [RF.rd]
  rw [h]
  rfl

/-- `!U && A` where `U` is false: `A`. -/
theorem rd_and_not_false (RU RA : RF) (m : Mode) (s t : St)
    (h : RU.rd (swapMode m) s t = .ok false) :
    (RF.and (RF.not RU) RA).rd m s t = RA.rd m s t := by
  simp only [RF.rd]
  rw [h]
  rfl

/-- `!U && A` where `U` has no value. -/
theorem rd_and_not_err (RU RA : RF) (m : Mode) (s t : St) (e : String)
    (h : RU.rd (swapMode m) s t = .error e) :
    (RF.and (RF.not RU) RA).rd m s t = .error e := by
  simp only [RF.rd]
  rw [h]
  rfl

/-- `U || A` where `U` is true: true, and `A` is not read. -/
theorem rd_or_true (RU RA : RF) (m : Mode) (s t : St) (h : RU.rd m s t = .ok true) :
    (RF.or RU RA).rd m s t = pure true := by
  simp only [RF.rd]
  rw [h]
  rfl

/-- `U || A` where `U` is false: `A`. -/
theorem rd_or_false (RU RA : RF) (m : Mode) (s t : St) (h : RU.rd m s t = .ok false) :
    (RF.or RU RA).rd m s t = RA.rd m s t := by
  simp only [RF.rd]
  rw [h]
  rfl

/-- `U || A` where `U` has no value. -/
theorem rd_or_err (RU RA : RF) (m : Mode) (s t : St) (e : String)
    (h : RU.rd m s t = .error e) : (RF.or RU RA).rd m s t = .error e := by
  simp only [RF.rd]
  rw [h]
  rfl

/-- A conjunction whose first part is too deep. -/
theorem rd_and_deep (B : RF) (m : Mode) (s t : St) :
    (RF.and RF.deep B).rd m s t = .error "depth: a formula is too deep" := rfl

/-- A disjunction whose first part is too deep. -/
theorem rd_or_deep (B : RF) (m : Mode) (s t : St) :
    (RF.or RF.deep B).rd m s t = .error "depth: a formula is too deep" := rfl

/-- A read with the frame unchanged, angle: false, and the formula is not read. -/
theorem readStep_same_angle (a b : Frame) (F : Res Bool) (h : b = a) :
    readStep .angle a b F = (pure false : Res Bool) := by
  subst h
  simp [readStep, Mode.rd]

/-- One step formula of a plain copy on a step that leaves the copy unchanged, framed: true. -/
theorem atom_copy_same_framed (w : World) (c : Ctx) (s t : St) (hp : c.path ≠ [])
    (hm : c.maps = none) (hi : c.insts = []) (hs : SlotsOk w c s) (ht : SlotsOk w c t)
    (hfv : fv w c t = fv w c s) (F : St → St → Res Bool) (n : Nat) :
    DeepOr ((RF.atom (frame w n c) F).rd .framed s t) true := by
  simp only [RF.rd]
  rcases frame_copy w c s hp hm hi hs n with h1 | ⟨e, he, h1⟩
  · rcases frame_copy w c t hp hm hi ht n with h2 | ⟨e, he, h2⟩
    · rw [h1, h2]
      refine Or.inl ?_
      show readStep .framed (fv w c s) (fv w c t) (F s t) = pure true
      exact readStep_unchanged _ _ _ hfv
    · rw [h1, h2]
      exact Or.inr ⟨e, he, rfl⟩
  · rw [h1]
    exact Or.inr ⟨e, he, rfl⟩

/-- One step formula of a plain copy on a step that leaves the copy unchanged, angle: false. -/
theorem atom_copy_same_angle (w : World) (c : Ctx) (s t : St) (hp : c.path ≠ [])
    (hm : c.maps = none) (hi : c.insts = []) (hs : SlotsOk w c s) (ht : SlotsOk w c t)
    (hfv : fv w c t = fv w c s) (F : St → St → Res Bool) (n : Nat) :
    DeepOr ((RF.atom (frame w n c) F).rd .angle s t) false := by
  simp only [RF.rd]
  rcases frame_copy w c s hp hm hi hs n with h1 | ⟨e, he, h1⟩
  · rcases frame_copy w c t hp hm hi ht n with h2 | ⟨e, he, h2⟩
    · rw [h1, h2]
      refine Or.inl ?_
      show readStep .angle (fv w c s) (fv w c t) (F s t) = pure false
      exact readStep_same_angle _ _ _ hfv
    · rw [h1, h2]
      exact Or.inr ⟨e, he, rfl⟩
  · rw [h1]
    exact Or.inr ⟨e, he, rfl⟩

/-! ## The flat formula `unchanged` under a scope, on each step -/

/-- The value of `n' == n` for a declared name that no binder binds, in two reads. -/
theorem eval_eqT_sc (D : Decls) (sc : Scope) (s t : St) (y : String) (hy : y ∉ keys sc) :
    eval .scopeFirst D termFuel sc s t (.bin .eq (.ref [] y true) (.ref [] y false)) =
      (do let x ← D.read [] y true s t; let z ← D.read [] y false s t; op2 .eq x z) := by
  rw [show termFuel = 99998 + 1 + 1 from rfl]
  simp [eval, evalRef, bound, resolvePath, lookup_none_of_not_mem sc y hy]

/-- `unchanged` is a term of stage S1 under each list of bound names. -/
theorem unch_s1_bs (ok : Path → String → Bool) (bs : List String) : ∀ ys : List String,
    (∀ y, y ∈ ys → ok [] y = true) → (unchOf ys).s1 ok bs = true
  | [], _ => rfl
  | [y], h => by simp [unchOf, Term.s1, h y]
  | y :: y2 :: rest, h => by
    have ih := unch_s1_bs ok bs (y2 :: rest) (fun z hz => h z (by simp [hz]))
    rw [unchOf_cons]
    simp [Term.s1, h y, ih]

/-- `a__n' == a__n` under a scope that does not bind the name, on a step that changes the
state. -/
theorem eqT_rd_sc (w' : World) (fs : List File) (sc : Scope) (s t : St) (y : String)
    (hy : FlatSlot w' fs s t y) (hys : y ∉ keys sc) (hst : t.toList ≠ s.toList) :
    ∀ k, DeepOr ((reading w' k (flatCtx fs) sc
        (.bin .eq (.ref [] y true) (.ref [] y false))).rd .framed s t)
      (slotGet w'.lay ([], y) t == slotGet w'.lay ([], y) s)
  | 0 => Or.inr ⟨_, deep_formula, refuse_deep _ _ _⟩
  | k + 1 => by
    obtain ⟨d', i, hf, hi, hs, ht, hkb⟩ := hy
    have hok : okS (flatCtx fs) [] y = true := by simp [okS, hf]
    have hs1 : (Term.bin .eq (.ref [] y true) (.ref [] y false)).s1 (okS (flatCtx fs))
        (keys sc) = true := by
      simp [Term.s1, hok]
    have h1 := primT_s1 w'.proj (flatCtx fs) _ (keys sc) hs1
    have h2 := namedT_s1 w'.proj (flatCtx fs) deepFuel _ (keys sc) hs1
    rw [show (Term.bin .eq (.ref [] y true) (.ref [] y false)).hasPrime = true from rfl] at h1
    rw [reading_atomic w' k (flatCtx fs) sc _ h1 h2 rfl]
    refine atom_flat_changed w' fs k s t hst _ _ ?_
    rw [eval_eqT_sc _ _ _ _ _ hys]
    cases k with
    | zero => exact Or.inr ⟨_, deep_names, rfl⟩
    | succ k =>
      have hR1 := flat_readName w' fs y d' i hf hkb hi s t hs ht true k
      have hR2 := flat_readName w' fs y d' i hf hkb hi s t hs ht false k
      exact DeepOr.bind (DeepOr.bind hR1 (DeepOr.bind hR2 (Or.inl rfl))) (Or.inl rfl)

/-- `unchanged` under a scope that binds none of its names, on a step that changes the
state: true exactly when each of its states has one value before and after. -/
theorem unch_rd_sc (w' : World) (fs : List File) (sc : Scope) (s t : St)
    (hst : t.toList ≠ s.toList) :
    ∀ (ys : List String), ys ≠ [] → (∀ y, y ∈ ys → FlatSlot w' fs s t y ∧ y ∉ keys sc) → ∀ k,
      DeepOr ((reading w' k (flatCtx fs) sc (unchOf ys)).rd .framed s t)
        (ys.all (fun y => slotGet w'.lay ([], y) t == slotGet w'.lay ([], y) s))
  | [], h, _, _ => absurd rfl h
  | [y], _, hy, k => by
    have h := eqT_rd_sc w' fs sc s t y (hy y (by simp)).1 (hy y (by simp)).2 hst k
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact h
  | y :: y2 :: rest, _, hy, k => by
    cases k with
    | zero => exact Or.inr ⟨_, deep_formula, refuse_deep _ _ _⟩
    | succ k =>
      have hok : ∀ z, z ∈ y :: y2 :: rest → okS (flatCtx fs) [] z = true := fun z hz => by
        obtain ⟨⟨d', _, hf, _⟩, _⟩ := hy z hz
        simp [okS, hf]
      have hs1 := unch_s1_bs (okS (flatCtx fs)) (keys sc) (y :: y2 :: rest) hok
      have h1 := primT_s1 w'.proj (flatCtx fs) _ (keys sc) hs1
      have h2 := namedT_s1 w'.proj (flatCtx fs) deepFuel _ (keys sc) hs1
      rw [unch_prime _ (by simp)] at h1
      rw [unchOf_cons] at h1 h2 ⊢
      rw [reading_and w' k (flatCtx fs) sc _ _ h1 h2]
      have ha := eqT_rd_sc w' fs sc s t y (hy y (by simp)).1 (hy y (by simp)).2 hst k
      have hb := unch_rd_sc w' fs sc s t hst (y2 :: rest) (by simp)
        (fun z hz => hy z (by simp [hz])) k
      exact DeepOr.and ha hb

/-- One step formula of the flat module on a step that leaves the state unchanged, framed:
true. -/
theorem atom_flat_same (w' : World) (fs : List File) (k : Nat) (s t : St)
    (hst : t.toList = s.toList) (F : St → St → Res Bool) :
    DeepOr ((RF.atom (frame w' k (flatCtx fs)) F).rd .framed s t) true := by
  cases k with
  | zero => exact Or.inr ⟨_, deep_insts, rfl⟩
  | succ k =>
    simp only [RF.rd, frame_flat, pure_bind]
    exact Or.inl (readStep_unchanged _ _ _ hst)

/-- `a__n' == a__n` on a step that leaves the state unchanged, framed: true. -/
theorem eqT_rd_same (w' : World) (fs : List File) (sc : Scope) (s t : St) (y : String)
    (hok : okS (flatCtx fs) [] y = true) (hst : t.toList = s.toList) :
    ∀ k, DeepOr ((reading w' k (flatCtx fs) sc
        (.bin .eq (.ref [] y true) (.ref [] y false))).rd .framed s t) true
  | 0 => Or.inr ⟨_, deep_formula, refuse_deep _ _ _⟩
  | k + 1 => by
    have hs1 : (Term.bin .eq (.ref [] y true) (.ref [] y false)).s1 (okS (flatCtx fs))
        (keys sc) = true := by
      simp [Term.s1, hok]
    have h1 := primT_s1 w'.proj (flatCtx fs) _ (keys sc) hs1
    have h2 := namedT_s1 w'.proj (flatCtx fs) deepFuel _ (keys sc) hs1
    rw [show (Term.bin .eq (.ref [] y true) (.ref [] y false)).hasPrime = true from rfl] at h1
    rw [reading_atomic w' k (flatCtx fs) sc _ h1 h2 rfl]
    exact atom_flat_same w' fs k s t hst _

/-- `unchanged` on a step that leaves the state unchanged, framed: true. -/
theorem unch_rd_same (w' : World) (fs : List File) (sc : Scope) (s t : St)
    (hst : t.toList = s.toList) :
    ∀ (ys : List String), ys ≠ [] → (∀ y, y ∈ ys → okS (flatCtx fs) [] y = true) → ∀ k,
      DeepOr ((reading w' k (flatCtx fs) sc (unchOf ys)).rd .framed s t) true
  | [], h, _, _ => absurd rfl h
  | [y], _, hy, k => eqT_rd_same w' fs sc s t y (hy y (by simp)) hst k
  | y :: y2 :: rest, _, hy, k => by
    cases k with
    | zero => exact Or.inr ⟨_, deep_formula, refuse_deep _ _ _⟩
    | succ k =>
      have hs1 := unch_s1_bs (okS (flatCtx fs)) (keys sc) (y :: y2 :: rest) hy
      have h1 := primT_s1 w'.proj (flatCtx fs) _ (keys sc) hs1
      have h2 := namedT_s1 w'.proj (flatCtx fs) deepFuel _ (keys sc) hs1
      rw [unch_prime _ (by simp)] at h1
      rw [unchOf_cons] at h1 h2 ⊢
      rw [reading_and w' k (flatCtx fs) sc _ _ h1 h2]
      have ha := eqT_rd_same w' fs sc s t y (hy y (by simp)) hst k
      have hb := unch_rd_same w' fs sc s t hst (y2 :: rest) (by simp)
        (fun z hz => hy z (by simp [hz])) k
      exact DeepOr.and ha hb

/-- THE FLAT FORMULA `unchanged` OF A COPY, UNDER A SCOPE, ON EACH STEP: its framed reading in
the flat module is true exactly when the frame of the copy is unchanged. On a step that
leaves the whole state unchanged it is true; on each other step each `a__n' == a__n` is read.
The scope binds no flat name of a state of the copy (without the binder pass a binder named
like a state captures the name: fault 6). -/
theorem unch_copy_rd {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hc : Copy K w w' fs c π) (a : String) (hpath : c.path = [(a, none)])
    (hne : c.states ≠ []) (hstates : ∀ d, d ∈ c.states → okS c [] d.name = true) (sc : Scope)
    (hfree : ∀ d, d ∈ c.states → flatName a d.name ∉ keys sc) (s t : St)
    (hss : SlotsOk w c s) (hst : SlotsOk w c t) (k : Nat) :
    DeepOr ((reading w' k (flatCtx fs) sc
        (unchOf (c.states.map (fun d => flatName a d.name)))).rd .framed s t)
      (decide (fv w c t = fv w c s)) := by
  have hfl : ∀ x, fl2 c.path x = flatName a x := fun x => by rw [hpath]; rfl
  have hys : c.states.map (fun d => flatName a d.name) ≠ [] := fun h =>
    hne (List.map_eq_nil_iff.mp h)
  by_cases hts : t.toList = s.toList
  · have hfv : fv w c t = fv w c s := by rw [Array.toList_inj.mp hts]
    rw [decide_eq_true hfv]
    exact unch_rd_same w' fs sc s t hts _ hys (fun y hy => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
      obtain ⟨d', hd', hdk⟩ := hc.stateq d.name (hstates d hd)
      rw [hfl] at hd'
      simp [okS, hd']) k
  · have hflat : ∀ y, y ∈ c.states.map (fun d => flatName a d.name) →
        FlatSlot w' fs s t y ∧ y ∉ keys sc := fun y hy => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
      refine ⟨?_, hfree d hd⟩
      obtain ⟨d', hd', hdk⟩ := hc.stateq d.name (hstates d hd)
      obtain ⟨i, hi1, hi2⟩ := hss d hd
      obtain ⟨j, hj1, hj2⟩ := hst d hd
      have hij : j = i := by
        rw [hi1] at hj1
        exact (Option.some.inj hj1).symm
      subst hij
      have hsl := hc.slot d.name (hstates d hd)
      rw [hfl] at hd' hsl
      exact ⟨d', j, hd', hsl.trans hi1, hi2, hj2,
        (by obtain ⟨d0, hd0⟩ := okS_state (hstates d hd)
            rw [hdk d0 hd0]
            exact hc.nobool (by rw [hpath]; simp) _ _ hd0)⟩
    have hall : (c.states.map (fun d => flatName a d.name)).all
        (fun y => slotGet w'.lay ([], y) t == slotGet w'.lay ([], y) s) =
        decide (fv w c t = fv w c s) := by
      have hg : ∀ (u : St) (d : StateDecl), d ∈ c.states →
          slotGet w'.lay ([], flatName a d.name) u = slotGet w.lay (c.path, d.name) u :=
        fun u d hd => by
          have hsl := hc.slot d.name (hstates d hd)
          rw [hfl] at hsl
          simp only [slotGet, hsl]
      rw [List.all_map]
      have e1 : c.states.all ((fun y => slotGet w'.lay ([], y) t == slotGet w'.lay ([], y) s) ∘
          fun d => flatName a d.name) =
          c.states.all (fun d => slotGet w.lay (c.path, d.name) t ==
            slotGet w.lay (c.path, d.name) s) :=
        all_congr_mem _ _ _ (fun d hd => by
          simp only [Function.comp, hg t d hd, hg s d hd])
      rw [e1, all_eq_map]
      rfl
    have hU := unch_rd_sc w' fs sc s t hts _ hys hflat k
    rw [hall] at hU
    exact hU

/-- `unchanged` after a rename: each state under its new name, when no bound name is a state. -/
theorem unch_fl_g (r : Ren) (σ : String → String) (bs : List String) : ∀ xs : List String,
    (∀ x, x ∈ xs → x ∉ bs ∧
      ∀ primed, r.ref [] x primed = .ref [] (σ x) primed) →
    (unchOf xs).fl r bs = unchOf (xs.map σ)
  | [], _ => rfl
  | [x], h => by
    obtain ⟨hb, hr⟩ := h x (by simp)
    simp [unchOf, Term.fl, hb, hr]
  | x :: x2 :: rest, h => by
    have ih := unch_fl_g r σ bs (x2 :: rest) (fun z hz => h z (by simp [hz]))
    obtain ⟨hb, hr⟩ := h x (by simp)
    rw [unchOf_cons, List.map_cons, List.map_cons, unchOf_cons, ← List.map_cons]
    simp only [Term.fl, ih]
    simp [hb, hr]

/-! ## The walk of a copy -/

/-- WHAT THE PROOF NEEDS OF THE WALK of a copy `c` with the pass `π` (the walk of the checker
has each part, `walk_copy`): the walk has `unchanged` of the copy; a binder of a step value
with its scope is one step formula (`binder`; fault 1 without it); `unchanged` stands as it
is (`binders`; fault 6 without it); no name of the stage is a framed step invariant or a
formula of the owner; the walk reads a step where the reference does (`rs`: a primed name, or
a free name that is an action; faults 3 and 4 without it; `rs0` is its part for a term of
stage S1 with no primed name); no new name of a binder is a state or a flat state of the
copy. -/
structure WalkS1 (W : TW) (c : Ctx) (π : Pass) (a : String) : Prop where
  unch : W.unch = some (unchOf (c.states.map (·.name)))
  binder : W.sw.binder = true
  binders : W.sw.binders = true
  ok : ∀ path x, okX c π.oki path x = true →
    path = [] ∧ W.names.contains x = false ∧ W.formulas.lookup x = none
  rs0 : ∀ (tm : Term) (bs : List String), tm.s1 (okW c π.oki) bs = true → tm.hasPrime = false →
    W.readsStep (bs.map π.β) (tm.bp π.β bs) = false
  rs : ∀ (tm : Term) (bs : List String), tm.s1 (okX c π.oki) bs = true →
    (∀ z, z ∈ bs → π.B z) → (∀ z, z ∈ tm.binders → π.B z) →
    W.readsStep (bs.map π.β) (tm.bp π.β bs) = tm.stepC c bs
  fr1 : ∀ z, π.B z → ∀ d, d ∈ c.states → π.β z ≠ d.name
  fr2 : ∀ z, π.B z → ∀ d, d ∈ c.states → π.β z ≠ flatName a d.name

/-- WHAT THE WALK GIVES for the term `tm` under the scope `sc` at the place `(ev, neg)`: the
walked term `T` is after the rename a term of the wider stage of the flat module (flat states
and flat actions with no parameter); it reads a step when `tm` does; it is at most
`unchanged` and two levels deeper; and on
each step the reading of the reference at the place agrees with the reading of `T` after the
rename in the flat module. -/
abbrev WalkOk (w w' : World) (fs : List File) (c : Ctx) (π : Pass) (u : Term) (tm : Term)
    (sc : Scope) (ev neg : Bool) (T : Term) : Prop :=
  (T.fl π.r (keys (mapSc π.β sc))).s1 (okF fs) (keys (mapSc π.β sc)) = true ∧
  (T.fl π.r (keys (mapSc π.β sc))).stepC (flatCtx fs) (keys (mapSc π.β sc)) =
    tm.stepC c (keys sc) ∧
  T.depth ≤ tm.depth + u.depth + 2 ∧
  ∀ s t, SlotsOk w c s → SlotsOk w c t → ∀ n n',
    Agree ((reading w n c sc tm).rd (modeOf ev neg) s t)
      ((reading w' n' (flatCtx fs) (mapSc π.β sc)
        (T.fl π.r (keys (mapSc π.β sc)))).rd (modeOf ev neg) s t)

/-- The reading of a step formula with no name, for a copy with the binder pass: `!U && F` at
an angle place, `U || F` at a framed place. -/
theorem stepFormula_copy (W : TW) (u : Term) (hu : W.unch = some u) (hb : W.sw.binders = true)
    (bs : List String) (ev neg : Bool) (tm : Term) :
    W.stepFormula bs ev neg tm =
      if ev != neg then .bin .and (.un .not u) tm else .bin .or u tm := by
  simp only [TW.stepFormula, hu, TW.frameAt, hb, ↓reduceIte]

/-- The case of the walk for a term that it does not open and that reads a step: the term
gets the reading of a step formula. -/
theorem tw_other_step (W : TW) (bs : List String) (ev neg : Bool) (tm : Term)
    (hf : firstRead W.reads bs tm = false) (hr : W.readsStep bs tm = true) :
    (do
      W.noRead bs tm
      if !firstRead W.reads bs tm && W.readsStep bs tm then pure (W.stepFormula bs ev neg tm)
      else pure tm : Except String Term) = .ok (W.stepFormula bs ev neg tm) := by
  rw [noRead_first W bs tm hf, hf, hr]
  rfl

/-- The walk finds a `let` of a chain that binds a step value exactly when a `let` of the
chain binds a step value by the reference (`Term.chainC`). -/
theorem letChain_chainC (W : TW) (c : Ctx) (β : String → String) (ok : Path → String → Bool)
    (B : String → Prop)
    (hfr : ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true →
      firstRead W.reads (bs.map β) (tm.bp β bs) = false)
    (hrs : ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true → (∀ z, z ∈ bs → B z) →
      (∀ z, z ∈ tm.binders → B z) → W.readsStep (bs.map β) (tm.bp β bs) = tm.stepC c bs) :
    ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true → (∀ z, z ∈ bs → B z) →
      (∀ z, z ∈ tm.binders → B z) →
      letChain W (bs.map β) (tm.bp β bs) = tm.chainC c bs := by
  intro tm
  induction tm with
  | letE x v b _ ihb =>
    intro bs hs hB hb
    simp only [Term.s1, Bool.and_eq_true] at hs
    have hx : B x := hb x (by simp [Term.binders])
    have hbb := ihb (x :: bs) hs.2
      (fun z hz => by
        rcases List.mem_cons.mp hz with h | h
        · exact h ▸ hx
        · exact hB z h)
      (fun z hz => hb z (by simp [Term.binders, hz]))
    rw [List.map_cons] at hbb
    have hf := hfr v bs hs.1
    have hr := hrs v bs hs.1 hB (fun z hz => hb z (by simp [Term.binders, hz]))
    simp only [Term.bp, letChain, hr, hf, hbb, Bool.not_false, Bool.and_true, Term.chainC]
  | ref path x primed =>
    intro bs _ _ _
    simp only [Term.bp]
    split <;> rfl
  | _ => intro bs _ _ _; rfl

/-! ## The leaf: one step formula -/

/-- ONE STEP FORMULA OF A COPY AFTER THE WALK. The reference reads the step formula `F` of a
copy as ONE read with the frame of the copy. The walk gives `!unchanged && F` at an angle
place and `unchanged || F` at a framed place, and the flat module reads each with the frame of
the whole model. On a step that leaves the copy unchanged the reference gives false (angle)
or true (framed) and does not read `F`; `unchanged` is true, and the flat module gives the
same and does not read `F'`. On a step that changes the copy both sides read `F`
(`whole_simA`: a primed value by the states, a test of an action by the paths of the action). -/
theorem leaf_rd {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hA : CopyA K w w' fs c π) (a : String) (hpath : c.path = [(a, none)]) (hi : c.insts = [])
    (hne : c.states ≠ []) (hstates : ∀ d, d ∈ c.states → okS c [] d.name = true)
    (W : TW) (hW : WalkS1 W c π a) (tm : Term) (sc : Scope) (ev neg : Bool)
    (hsc : ∀ z, z ∈ keys sc → π.B z) (hb : ∀ z, z ∈ tm.binders → π.B z)
    (hs : tm.s1 (okX c π.oki) (keys sc) = true) (hp : tm.stepC c (keys sc) = true)
    (hRr : ∀ j, reading w (j + 1) c sc tm = RF.atom (frame w j c)
      (fun s t => eval .scopeFirst (decls w j c) termFuel sc s t tm >>= asBool))
    (hR : ∀ j, reading w' (j + 1) (flatCtx fs) (mapSc π.β sc)
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))) =
      RF.atom (frame w' j (flatCtx fs))
        (fun s t => eval .scopeFirst (decls w' j (flatCtx fs)) termFuel (mapSc π.β sc) s t
          ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))) >>= asBool)) :
    WalkOk w w' fs c π (unchOf (c.states.map (·.name))) tm sc ev neg
      (W.stepFormula ((keys sc).map π.β) ev neg (tm.bp π.β (keys sc))) := by
  have hc := hA.base
  have hp0 : c.path ≠ [] := by rw [hpath]; simp
  have hfl : ∀ x, fl2 c.path x = flatName a x := fun x => by rw [hpath]; rfl
  have ht := tr_x hA tm sc hsc hb hs
  have hys : c.states.map (fun d => flatName a d.name) ≠ [] := fun h =>
    hne (List.map_eq_nil_iff.mp h)
  have hfree1 : ∀ d, d ∈ c.states → d.name ∉ keys (mapSc π.β sc) := by
    intro d hd hm
    rw [keys_mapSc] at hm
    obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hm
    exact hW.fr1 z (hsc z hz) d hd hzx
  have hfree2 : ∀ d, d ∈ c.states → flatName a d.name ∉ keys (mapSc π.β sc) := by
    intro d hd hm
    rw [keys_mapSc] at hm
    obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hm
    exact hW.fr2 z (hsc z hz) d hd hzx
  have hUfl : (unchOf (c.states.map (·.name))).fl π.r (keys (mapSc π.β sc)) =
      unchOf (c.states.map (fun d => flatName a d.name)) := by
    have h := unch_fl_g π.r (flatName a) (keys (mapSc π.β sc)) (c.states.map (·.name))
      (fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        refine ⟨hfree1 d hd, fun primed => ?_⟩
        exact (hc.renok.ren [] d.name primed (okW_of_own (hstates d hd))).trans
          (congrArg (fun y => Term.ref [] y primed) (hfl d.name)))
    rw [List.map_map] at h
    exact h
  have hsU : (unchOf (c.states.map (fun d => flatName a d.name))).s1 (okS (flatCtx fs))
      (keys (mapSc π.β sc)) = true :=
    unch_s1_bs _ _ _ (fun y hy => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
      obtain ⟨d', hd', hdk⟩ := hc.stateq d.name (hstates d hd)
      rw [hfl] at hd'
      simp [okS, hd'])
  have hsUx : (unchOf (c.states.map (fun d => flatName a d.name))).s1 (okF fs)
      (keys (mapSc π.β sc)) = true := s1_wideX (s1_wide hsU)
  have hpU : (unchOf (c.states.map (fun d => flatName a d.name))).stepC (flatCtx fs)
      (keys (mapSc π.β sc)) = true := unch_stepC _ _ _ hys
  rw [stepFormula_copy W _ hW.unch hW.binders]
  cases hm : (ev != neg) with
  | true =>
    have hmode : modeOf ev neg = .angle := by simp [modeOf, hm]
    have hfl' : (Term.bin .and (.un .not (unchOf (c.states.map (·.name))))
        (tm.bp π.β (keys sc))).fl π.r (keys (mapSc π.β sc)) =
        .bin .and (.un .not (unchOf (c.states.map (fun d => flatName a d.name))))
          ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))) := by
      simp only [Term.fl, hUfl]
    have hsN : (Term.un .not (unchOf (c.states.map (fun d => flatName a d.name)))).s1
        (okF fs) (keys (mapSc π.β sc)) = true := by
      simp only [Term.s1]
      exact hsUx
    have hsX : (Term.bin .and (.un .not (unchOf (c.states.map (fun d => flatName a d.name))))
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))).s1 (okF fs)
        (keys (mapSc π.β sc)) = true := by
      simp only [Term.s1, hsUx, ht.1, Bool.and_self]
    have g1 := primT_x w'.proj (flatCtx fs) (okF fs) (fun _ _ h => okX_nil h)
      _ (keys (mapSc π.β sc)) hsX
    have g2 := namedT_g2 w'.proj (flatCtx fs).files (okF fs)
      (static2_own w'.proj (flatCtx fs)) deepFuel _
      (keys (mapSc π.β sc)) hsX
    have g3 := primT_x w'.proj (flatCtx fs) (okF fs) (fun _ _ h => okX_nil h)
      _ (keys (mapSc π.β sc)) hsN
    have g4 := namedT_g2 w'.proj (flatCtx fs).files (okF fs)
      (static2_own w'.proj (flatCtx fs)) deepFuel _
      (keys (mapSc π.β sc)) hsN
    rw [show (Term.bin .and (.un .not (unchOf (c.states.map (fun d => flatName a d.name))))
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))).stepC (flatCtx fs)
        (keys (mapSc π.β sc)) = true from by
      simp only [Term.stepC, hpU, Bool.true_or]] at g1
    rw [show (Term.un Op1.not (unchOf (c.states.map (fun d => flatName a d.name)))).stepC
        (flatCtx fs) (keys (mapSc π.β sc)) = true from hpU] at g3
    simp only [↓reduceIte]
    unfold WalkOk
    rw [hfl']
    refine ⟨hsX, ?_, ?_, ?_⟩
    · simp only [Term.stepC, hpU, Bool.true_or, hp]
    · simp only [Term.depth]
      rw [depth_bp]
      omega
    · intro s t hss hst n n'
      rw [hmode]
      cases n with
      | zero =>
        rw [reading_zero, refuse_deep]
        exact AgreeR.deepL deep_formula _
      | succ n =>
        rw [hRr n]
        cases n' with
        | zero =>
          rw [reading_zero, refuse_deep]
          exact AgreeR.deepR deep_formula _
        | succ n' =>
          rw [reading_and w' n' (flatCtx fs) (mapSc π.β sc) _ _ g1 g2]
          cases n' with
          | zero =>
            simp only [reading_zero]
            rw [rd_and_deep]
            exact AgreeR.deepR deep_formula _
          | succ j =>
            rw [reading_not w' j (flatCtx fs) (mapSc π.β sc) _ g3 g4, hR j]
            have hU := unch_copy_rd hc a hpath hne hstates (mapSc π.β sc) hfree2 s t hss hst j
            by_cases hfv : fv w c t = fv w c s
            · rw [decide_eq_true hfv] at hU
              rcases hU with hU | ⟨e, he, hU⟩
              · rw [rd_and_not_true _ _ .angle s t hU]
                exact DeepOr.agree
                  (atom_copy_same_angle w c s t hp0 hc.nomaps hi hss hst hfv _ n) (Or.inl rfl)
              · rw [rd_and_not_err _ _ .angle s t e hU]
                exact AgreeR.deepR he _
            · rw [decide_eq_false hfv] at hU
              rcases hU with hU | ⟨e, he, hU⟩
              · rw [rd_and_not_false _ _ .angle s t hU]
                exact whole_simA hA s t
                  (atomOk_copy w w' fs c s t hp0 hc.nomaps hi hss hst hfv) n j tm sc .angle hsc
                  hb hs
              · rw [rd_and_not_err _ _ .angle s t e hU]
                exact AgreeR.deepR he _
  | false =>
    have hmode : modeOf ev neg = .framed := by simp [modeOf, hm]
    have hfl' : (Term.bin .or (unchOf (c.states.map (·.name)))
        (tm.bp π.β (keys sc))).fl π.r (keys (mapSc π.β sc)) =
        .bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
          ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))) := by
      simp only [Term.fl, hUfl]
    have hsX : (Term.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))).s1 (okF fs)
        (keys (mapSc π.β sc)) = true := by
      simp only [Term.s1, hsUx, ht.1, Bool.and_self]
    have g1 := primT_x w'.proj (flatCtx fs) (okF fs) (fun _ _ h => okX_nil h)
      _ (keys (mapSc π.β sc)) hsX
    have g2 := namedT_g2 w'.proj (flatCtx fs).files (okF fs)
      (static2_own w'.proj (flatCtx fs)) deepFuel _
      (keys (mapSc π.β sc)) hsX
    rw [show (Term.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))).stepC (flatCtx fs)
        (keys (mapSc π.β sc)) = true from by
      simp only [Term.stepC, hpU, Bool.true_or]] at g1
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold WalkOk
    rw [hfl']
    refine ⟨hsX, ?_, ?_, ?_⟩
    · simp only [Term.stepC, hpU, Bool.true_or, hp]
    · simp only [Term.depth]
      rw [depth_bp]
      omega
    · intro s t hss hst n n'
      rw [hmode]
      cases n with
      | zero =>
        rw [reading_zero, refuse_deep]
        exact AgreeR.deepL deep_formula _
      | succ n =>
        rw [hRr n]
        cases n' with
        | zero =>
          rw [reading_zero, refuse_deep]
          exact AgreeR.deepR deep_formula _
        | succ n' =>
          rw [reading_or w' n' (flatCtx fs) (mapSc π.β sc) _ _ g1 g2]
          cases n' with
          | zero =>
            simp only [reading_zero]
            rw [rd_or_deep]
            exact AgreeR.deepR deep_formula _
          | succ j =>
            rw [hR j]
            have hU := unch_copy_rd hc a hpath hne hstates (mapSc π.β sc) hfree2 s t hss hst
              (j + 1)
            by_cases hfv : fv w c t = fv w c s
            · rw [decide_eq_true hfv] at hU
              rcases hU with hU | ⟨e, he, hU⟩
              · rw [rd_or_true _ _ .framed s t hU]
                exact DeepOr.agree
                  (atom_copy_same_framed w c s t hp0 hc.nomaps hi hss hst hfv _ n) (Or.inl rfl)
              · rw [rd_or_err _ _ .framed s t e hU]
                exact AgreeR.deepR he _
            · rw [decide_eq_false hfv] at hU
              rcases hU with hU | ⟨e, he, hU⟩
              · rw [rd_or_false _ _ .framed s t hU]
                exact whole_simA hA s t
                  (atomOk_copy w w' fs c s t hp0 hc.nomaps hi hss hst hfv) n j tm sc .framed hsc
                  hb hs
              · rw [rd_or_err _ _ .framed s t e hU]
                exact AgreeR.deepR he _

end Talia.Ref
