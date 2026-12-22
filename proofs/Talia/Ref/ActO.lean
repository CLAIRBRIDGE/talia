import Talia.Ref.Named
import Talia.Ref.EntryAct
import Talia.Ref.ActDepth

/-!
# Stage S2: the owner tests an action of an instance (the formulas and the readings)

This file holds the part of `OwnerAct.lean` that `tw_ownerN` (`Owner.lean`) needs: a test `a.go`
of an action with no parameter of a plain instance (`actO`), the formulas `Term.s2a`, and the
theorem on their readings `tw_ownerA`. The rename of the owner (`owner_ren`, `owner_lookup`)
moved here from `Owner.lean`. The check on a property (`ownA`, `propS2P`) stays in
`OwnerAct.lean`.
-/

namespace Talia.Ref

/-! ## The rename of the owner -/

/-- THE RENAME OF THE OWNER gives a declared name of a plain instance its flat name: `a.x`
becomes `a__x`. -/
theorem owner_ren (e : File) (plans : List Plan) (hiN : (plans.map (·.inst.name)).Nodup)
    (pl : Plan) (hpl : pl ∈ plans) (x : String) (hx : x ∈ pl.file.declNames) (primed : Bool) :
    (Term.ref [⟨pl.inst.name, none⟩] x primed).fl (entryPass e plans).r [] =
      .ref [] (flatName pl.inst.name x) primed := by
  have hl := lookup_plans plans hiN pl hpl
  simp [Term.fl, entryPass, entryRen, hl, hx]

/-- A name read through a plain instance is, by the templates alone, the declaration in the
file of the module. -/
theorem owner_lookup (p : Project) (e : File) (pl : Plan)
    (hfi : findDecl [e] pl.inst.name = .inst pl.inst)
    (hcl : closure p pl.inst.module = [pl.file]) (x : String) :
    lookupStatic p [e] [⟨pl.inst.name, none⟩] x = findDecl [pl.file] x ∧
      tmplAt p [e] [pl.inst.name] = some [pl.file] := by
  simp [lookupStatic, tmplAt, hfi, hcl]

/-! ## The names and the formulas -/

/-- AN ACTION OF A PLAIN INSTANCE, TESTED BY THE OWNER (`a.go`): the path is one plain instance
of the entry, and the name is an action with no parameter of its module (`okAct` in the copy). -/
def actO (e : File) (plans : List Plan) (path : Path) (x : String) : Bool :=
  match path with
  | [seg] => seg.index.isNone &&
      plans.any (fun pl => pl.inst.name == seg.name && okAct (copyCtx e pl) [] x)
  | _ => false

/-- What `actO` says. -/
theorem actO_parts {e : File} {plans : List Plan} {path : Path} {x : String}
    (h : actO e plans path x = true) :
    ∃ pl, pl ∈ plans ∧ path = [⟨pl.inst.name, none⟩] ∧ okAct (copyCtx e pl) [] x = true := by
  cases path with
  | nil => simp [actO] at h
  | cons seg rest =>
    cases rest with
    | cons _ _ => simp [actO] at h
    | nil =>
      obtain ⟨nm, idx⟩ := seg
      simp only [actO, Bool.and_eq_true, List.any_eq_true, Option.isNone_iff_eq_none,
        beq_iff_eq] at h
      obtain ⟨hi, pl, hpl, hnm, hact⟩ := h
      subst hi
      subst hnm
      exact ⟨pl, hpl, rfl, hact⟩

/-- A FORMULA OF THE OWNER THAT MAY TEST AN ACTION OF AN INSTANCE: a term of the wider stage of
the entry, or a test `a.go` (`actO`), or `!`, `&&`, `||`, `=>` over such formulas. -/
def Term.s2a (e : File) (plans : List Plan) (c : Ctx) (oki : Path → String → Bool) : Term → Bool
  | .un .not a => (Term.un .not a).s1 (okX c oki) [] || a.s2a e plans c oki
  | .bin .and a b =>
    (Term.bin .and a b).s1 (okX c oki) [] || (a.s2a e plans c oki && b.s2a e plans c oki)
  | .bin .or a b =>
    (Term.bin .or a b).s1 (okX c oki) [] || (a.s2a e plans c oki && b.s2a e plans c oki)
  | .bin .imp a b =>
    (Term.bin .imp a b).s1 (okX c oki) [] || (a.s2a e plans c oki && b.s2a e plans c oki)
  | .ref path x primed =>
    (Term.ref path x primed).s1 (okX c oki) [] || (!primed && actO e plans path x)
  | tm => tm.s1 (okX c oki) []

/-! ## The evaluator and the reading at a name -/

/-- The value of a name read through one plain instance is the read of the declarations at
the path. -/
theorem eval_ref_path (D : Decls) (k : Nat) (s t : St) (a x : String) :
    eval .scopeFirst D (k + 1) [] s t (.ref [⟨a, none⟩] x false) =
      D.read [(a, none)] x false s t := by
  simp [eval, evalRef, resolvePath, resolveSeg]

/-- The value of a declared name with no binder in scope is the read of the declarations. -/
theorem eval_ref_own (D : Decls) (k : Nat) (s t : St) (x : String) :
    eval .scopeFirst D (k + 1) [] s t (.ref [] x false) = D.read [] x false s t := by
  simp [eval, evalRef, bound]

/-- A name read through one instance is read in the copy of the instance. -/
theorem readName_path (w : World) (n : Nat) (c : Ctx) (a x : String) (s t : St) :
    readName w (n + 1) c [(a, none)] x false s t =
      (descend w n c [(a, none)] >>= fun c' => readName w n c' [] x false s t) := by
  first
    | rfl
    | simp only [readName]

/-- The reading of a negation that reads a step in its own text. -/
theorem reading_notP (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a : Term)
    (h1 : primT w.proj c.files (keys sc) (.un .not a) = true) :
    reading w (n + 1) c sc (.un .not a) = .not (reading w n c sc a) := by
  simp only [reading, h1, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The reading of a conjunction that reads a step in its own text. -/
theorem reading_andP (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h1 : primT w.proj c.files (keys sc) (.bin .and a b) = true) :
    reading w (n + 1) c sc (.bin .and a b) = .and (reading w n c sc a) (reading w n c sc b) := by
  simp only [reading, h1, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The reading of a disjunction that reads a step in its own text. -/
theorem reading_orP (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h1 : primT w.proj c.files (keys sc) (.bin .or a b) = true) :
    reading w (n + 1) c sc (.bin .or a b) = .or (reading w n c sc a) (reading w n c sc b) := by
  simp only [reading, h1, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The reading of an implication that reads a step in its own text. -/
theorem reading_impP (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h1 : primT w.proj c.files (keys sc) (.bin .imp a b) = true) :
    reading w (n + 1) c sc (.bin .imp a b) =
      .or (.not (reading w n c sc a)) (reading w n c sc b) := by
  simp only [reading, h1, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ## The theorem on the readings -/

/-- What `tw_ownerA` says of one formula `tm` of the owner: the formula after the rename is a
term of the wider stage of the flat module; the two readings agree in each mode, on each step
and at each depth; the formula is a term of the wider stage of the entry, or the two sides
read a step in their own text; in safe contexts the reading of the reference does not end at
the depth bound; and the formula has no read with no sign. -/
abbrev ResA (e : File) (plans : List Plan) (w w' : World) (fs : List File) (c : Ctx) (π : Pass)
    (N : Nat) (tm : Term) : Prop :=
  (tm.fl π.r []).s1 (okF fs) [] = true ∧
  (∀ (s t : St) (n n' : Nat) (m : Mode),
    Agree ((reading w n c [] tm).rd m s t)
      ((reading w' n' (flatCtx fs) [] (tm.fl π.r [])).rd m s t)) ∧
  (tm.s1 (okX c π.oki) [] = true ∨
    (primT w.proj c.files [] tm = true ∧
      primT w'.proj (flatCtx fs).files [] (tm.fl π.r []) = true)) ∧
  (SafeN w c (okX c π.oki) N →
    (∀ pl, pl ∈ plans → SafeN w (copyCtx e pl) (okX (copyCtx e pl) (fun _ _ => false)) N) →
    ∀ n, tm.depth + N + 2 ≤ n → tm.depth < termFuel → (reading w (n + 1) c [] tm).nd) ∧
  signErr w.proj c.files [] tm = none

/-- THE READING OF A FORMULA OF THE OWNER THAT TESTS ACTIONS OF ITS INSTANCES (`tw_ownerA`), for
a formula of `Term.s2a` of the entry: a term of the wider stage of the entry (`reading_simA`),
a test `a.go` of an action with no parameter of a plain instance, and `!`, `&&`, `||`, `=>`
over them. The rename of the owner gives `a__go`, an action of the flat module, so the formula
after the rename is a term of the wider stage of the flat module and the walk of the owner
keeps it (`tw_owner`). The reference reads `a.go` as ONE step formula with the frame of the
entry, which is the whole model, and tests the action in the copy `a` (`act_read_sim` of the
copy); the flat module reads `a__go` as one step formula with its frame and tests the flat
action. The readings agree in each mode, on each step and at each depth (`ResA`). -/
theorem tw_ownerA {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (N : Nat) (w w' : World) (fs : List File) (c : Ctx) (π : Pass)
    (ew : w = refWorld p e plans) (ew' : w' = flatWorld p e plans)
    (efs : fs = [flatOf true {} p e plans]) (ec : c = entryCtxOf e)
    (eπ : π = entryPass e plans) :
    ∀ (tm : Term), (∀ z, z ∈ tm.binders → π.B z) → tm.s2a e plans c π.oki = true →
      ResA e plans w w' fs c π N tm := by
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨_, heN⟩, _⟩, _⟩, hiN⟩ := hn'
  have hk0 : Known e plans (entryCtxOf e) (entryPass e plans) := Or.inl ⟨rfl, rfl⟩
  have hA := flatten_copyA hplan hn hS (plan_closed hplan) _ _ hk0
  have hbase : ∀ (tm : Term), (∀ z, z ∈ tm.binders → π.B z) →
      tm.s1 (okX c π.oki) [] = true → ResA e plans w w' fs c π N tm := by
    intro tm hb hs
    subst ew
    subst ew'
    subst efs
    subst ec
    subst eπ
    have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
      fun z hz => by simp [keys] at hz
    have hbp : (tm.bp (entryPass e plans).β []).fl (entryPass e plans).r [] =
        tm.fl (entryPass e plans).r [] := by
      show (tm.bp id []).fl _ [] = _
      rw [term_bp_id]
    have ht : ((tm.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
        (okF [flatOf true {} p e plans]) [] = true ∧
        ((tm.bp (entryPass e plans).β []).fl (entryPass e plans).r []).stepC
          (flatCtx [flatOf true {} p e plans]) [] = tm.stepC (entryCtxOf e) [] :=
      tr_x hA tm [] hnil hb hs
    rw [hbp] at ht
    refine ⟨ht.1, ?_, Or.inl hs, ?_, signErr_s1 _ _ _ (static2_copy hA.base) tm [] hs⟩
    · intro s t n n' m
      have h : Agree ((reading (refWorld p e plans) n (entryCtxOf e) [] tm).rd m s t)
          ((reading (flatWorld p e plans) n' (flatCtx [flatOf true {} p e plans]) []
            ((tm.bp (entryPass e plans).β []).fl (entryPass e plans).r [])).rd m s t) :=
        reading_simA hA s t (atomOk_entry _ _ _ _ rfl s t) n n' tm [] m hnil hb hs
      rw [hbp] at h
      exact h
    · intro hSR _ n hn1 hd
      exact reading_ndN hSR n tm [] (by omega) hd hs
  intro tm
  induction tm with
  | ref path x primed =>
    intro hb hw
    by_cases hB : (Term.ref path x primed).s1 (okX c π.oki) [] = true
    · exact hbase _ hb hB
    · have hw' : ((Term.ref path x primed).s1 (okX c π.oki) [] ||
          (!primed && actO e plans path x)) = true := hw
      have hw2 : (!primed && actO e plans path x) = true := by
        rcases (Bool.or_eq_true _ _).mp hw' with h | h
        · exact absurd h hB
        · exact h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw2
      obtain ⟨hprm, hio⟩ := hw2
      subst hprm
      obtain ⟨pl, hpl, hpth, hx⟩ := actO_parts hio
      subst hpth
      subst ew
      subst ew'
      subst efs
      subst ec
      subst eπ
      have hkc : Known e plans (copyCtx e pl) (instPass pl) := Or.inr ⟨pl, hpl, rfl, rfl⟩
      have hAc := flatten_copyA hplan hn hS (plan_closed hplan) _ _ hkc
      obtain ⟨π', act, _, hfa, _, hfq, _, _⟩ := hAc.act x hx
      have hfq' : (flatCtx [flatOf true {} p e plans]).find (flatName pl.inst.name x) =
          .action ⟨flatName pl.inst.name x, [], flStmts π'.r [] (bpStmts π'.β [] act.body)⟩ :=
        hfq
      obtain ⟨hdes, _, _⟩ := plan_facts hplan hn hS pl hpl
      obtain ⟨i0, hi0, hpo⟩ := mapM_mem (planOne p) e.insts plans (plan_mapM hplan) pl hpl
      have hpo1 := (planOne_ok hpo).1
      have hfi : findDecl [e] pl.inst.name = .inst pl.inst :=
        find_of_mem e pl.inst.name (.inst pl.inst) heN (kinds_inst e pl.inst (hpo1 ▸ hi0))
      have hfi' : (entryCtxOf e).find pl.inst.name = .inst pl.inst := hfi
      obtain ⟨hact, hname⟩ := find_action pl.file x act hfa
      have hds : x ∈ pl.file.declNames := by
        rw [← hname]
        exact action_declName pl.file act hact
      have hflR := owner_ren e plans hiN pl hpl x hds false
      have hstc := owner_lookup p e pl hfi (plan_closed hplan pl hpl) x
      have hl : lookupStatic (refWorld p e plans).proj (entryCtxOf e).files
          [⟨pl.inst.name, none⟩] x = .action act := hstc.1.trans hfa
      have h1R : primT (refWorld p e plans).proj (entryCtxOf e).files (keys ([] : Scope))
          (.ref [⟨pl.inst.name, none⟩] x false) = true := by
        simp [primT, hl]
      have h2R : ∀ j, namedT (refWorld p e plans).proj j (entryCtxOf e).files
          (keys ([] : Scope)) (.ref [⟨pl.inst.name, none⟩] x false) = false := by
        intro j
        cases j with
        | zero => rfl
        | succ i => simp [namedT, hl]
      have hsF : (Term.ref ([] : Path) (flatName pl.inst.name x) false).s1
          (okF [flatOf true {} p e plans]) [] = true := by
        simp [Term.s1, okX, okAct, hfq']
      have hnilF : ∀ path y, okF [flatOf true {} p e plans] path y = true → path = [] :=
        fun _ _ hy => okX_nil hy
      have h1F : primT (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
          (keys ([] : Scope)) (.ref [] (flatName pl.inst.name x) false) = true := by
        have h := primT_x (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
          (okF [flatOf true {} p e plans]) hnilF (.ref [] (flatName pl.inst.name x) false) []
          hsF
        have h' : (Term.ref ([] : Path) (flatName pl.inst.name x) false).stepC
            (flatCtx [flatOf true {} p e plans]) [] = true := by
          simp [Term.stepC, isAct, hfq']
        exact h.trans h'
      have h2F : namedT (flatWorld p e plans).proj deepFuel
          (flatCtx [flatOf true {} p e plans]).files (keys ([] : Scope))
          (.ref [] (flatName pl.inst.name x) false) = false :=
        namedT_g2 _ _ (okF [flatOf true {} p e plans]) (static2_own _ _) deepFuel _ [] hsF
      have hrn : ∀ (n n' : Nat) (s t : St),
          Agree (readName (refWorld p e plans) n (entryCtxOf e) [(pl.inst.name, none)] x false
              s t)
            (readName (flatWorld p e plans) n' (flatCtx [flatOf true {} p e plans]) []
              (flatName pl.inst.name x) false s t) := by
        intro n n' s t
        cases n with
        | zero => exact AgreeR.deepL deep_names _
        | succ n =>
          rw [readName_path]
          cases n with
          | zero =>
            rw [show descend (refWorld p e plans) 0 (entryCtxOf e) [(pl.inst.name, none)] =
              .error "depth: the instances are too deep" from rfl]
            exact AgreeR.deepL deep_insts _
          | succ n =>
            cases n with
            | zero =>
              have hd1 : descend (refWorld p e plans) (0 + 1) (entryCtxOf e)
                  [(pl.inst.name, none)] = .error "depth: the instances are too deep" := by
                simp only [descend, hfi', child] <;> rfl
              rw [hd1]
              exact AgreeR.deepL deep_insts _
            | succ n =>
              have hd2 : descend (refWorld p e plans) (n + 1 + 1) (entryCtxOf e)
                  [(pl.inst.name, none)] = pure (copyCtx e pl) := hdes n
              rw [hd2]
              exact act_read_sim hAc (n + 1 + 1) n' x false s t hx
      have hev : ∀ (n n' : Nat) (s t : St),
          Agree (eval .scopeFirst (decls (refWorld p e plans) n (entryCtxOf e)) termFuel [] s t
              (.ref [⟨pl.inst.name, none⟩] x false))
            (eval .scopeFirst
              (decls (flatWorld p e plans) n' (flatCtx [flatOf true {} p e plans])) termFuel []
              s t (.ref [] (flatName pl.inst.name x) false)) := by
        intro n n' s t
        have e1 : eval .scopeFirst (decls (refWorld p e plans) n (entryCtxOf e)) termFuel [] s t
            (.ref [⟨pl.inst.name, none⟩] x false) =
            (decls (refWorld p e plans) n (entryCtxOf e)).read [(pl.inst.name, none)] x false
              s t := eval_ref_path _ 99999 s t _ _
        have e2 : eval .scopeFirst
            (decls (flatWorld p e plans) n' (flatCtx [flatOf true {} p e plans])) termFuel [] s t
            (.ref [] (flatName pl.inst.name x) false) =
            (decls (flatWorld p e plans) n' (flatCtx [flatOf true {} p e plans])).read []
              (flatName pl.inst.name x) false s t := eval_ref_own _ 99999 s t _
        rw [e1, e2]
        cases n with
        | zero => exact AgreeR.deepL deep_names _
        | succ n =>
          cases n' with
          | zero => exact AgreeR.deepR deep_names _
          | succ n' => exact hrn n n' s t
      show ResA e plans (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) (entryPass e plans) N (.ref [⟨pl.inst.name, none⟩] x false)
      unfold ResA
      rw [hflR]
      refine ⟨hsF, ?_, Or.inr ⟨h1R, h1F⟩, ?_, rfl⟩
      · intro s t n n' m
        cases n with
        | zero =>
          rw [show reading (refWorld p e plans) 0 (entryCtxOf e) []
            (.ref [⟨pl.inst.name, none⟩] x false) = RF.deep from rfl, refuse_deep]
          exact AgreeR.deepL deep_formula _
        | succ n =>
          cases n' with
          | zero =>
            rw [show reading (flatWorld p e plans) 0 (flatCtx [flatOf true {} p e plans]) []
              (.ref [] (flatName pl.inst.name x) false) = RF.deep from rfl, refuse_deep]
            exact AgreeR.deepR deep_formula _
          | succ n' =>
            rw [reading_ref _ n _ [] _ _ false h1R (h2R deepFuel),
              reading_ref _ n' _ [] _ _ false h1F h2F]
            simp only [RF.rd]
            exact atomOk_entry _ _ _ _ rfl s t n n' m _ _
              (Agree.bind (hev n n' s t) (fun _ => Agree.rfl))
      · intro hSR hSC n hn1 _
        have h4 := hSR.four
        have e0 : (Term.ref ([⟨pl.inst.name, none⟩] : Path) x false).depth = 0 := rfl
        obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 + 1 + 1 + 1 := ⟨n - 5, by omega⟩
        rw [reading_ref _ (i + 1 + 1 + 1 + 1 + 1) _ [] _ _ false h1R (h2R deepFuel)]
        refine ⟨fun s => frame_nd _ _ hSR.nomaps hSR.noinst _ (by omega) s, fun s t => ?_⟩
        refine NoDeep.bind ?_ (fun v _ => asBool_nd v)
        have e1 : eval .scopeFirst
            (decls (refWorld p e plans) (i + 1 + 1 + 1 + 1 + 1) (entryCtxOf e)) termFuel [] s t
            (.ref [⟨pl.inst.name, none⟩] x false) =
            (decls (refWorld p e plans) (i + 1 + 1 + 1 + 1 + 1) (entryCtxOf e)).read
              [(pl.inst.name, none)] x false s t := eval_ref_path _ 99999 s t _ _
        rw [e1]
        show NoDeep (readName (refWorld p e plans) (i + 1 + 1 + 1 + 1) (entryCtxOf e)
          [(pl.inst.name, none)] x false s t)
        rw [readName_path]
        have hd2 : descend (refWorld p e plans) (i + 1 + 1 + 1) (entryCtxOf e)
            [(pl.inst.name, none)] = pure (copyCtx e pl) := hdes (i + 1)
        rw [hd2]
        have hrd := ((hSC pl hpl).reads (i + 1 + 1 + 1 + 1) (by omega) [] x
          (okX_of_act hx)).2 false s t
        exact hrd
  | un op a0 ih =>
    intro hb hw
    cases op with
    | neg => exact hbase _ hb hw
    | not =>
      by_cases hB : (Term.un .not a0).s1 (okX c π.oki) [] = true
      · exact hbase _ hb hB
      · have hw' : ((Term.un .not a0).s1 (okX c π.oki) [] || a0.s2a e plans c π.oki) = true := hw
        have hwa : a0.s2a e plans c π.oki = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        have e1 : (Term.un Op1.not a0).depth = a0.depth + 1 := rfl
        have hba : ∀ z, z ∈ a0.binders → π.B z :=
          fun z hz => hb z (by simpa [Term.binders] using hz)
        obtain ⟨hsa, hRa, hpa, hNa, hga⟩ := ih hba hwa
        have hPa : primT w.proj c.files [] a0 = true ∧
            primT w'.proj (flatCtx fs).files [] (a0.fl π.r []) = true := by
          rcases hpa with h | h
          · exact absurd (show (Term.un .not a0).s1 (okX c π.oki) [] = true from h) hB
          · exact h
        have h1 : primT w.proj c.files (keys ([] : Scope)) (.un .not a0) = true := hPa.1
        have h1' : primT w'.proj (flatCtx fs).files (keys ([] : Scope))
            (.un .not (a0.fl π.r [])) = true := hPa.2
        refine ⟨hsa, ?_, Or.inr ⟨hPa.1, hPa.2⟩, ?_, (signErr_not _ _ _ _).trans hga⟩
        · intro s t n n' m
          cases n with
          | zero =>
            rw [show reading w 0 c [] (.un .not a0) = RF.deep from rfl, refuse_deep]
            exact AgreeR.deepL deep_formula _
          | succ n =>
            cases n' with
            | zero =>
              rw [show reading w' 0 (flatCtx fs) [] ((Term.un .not a0).fl π.r []) =
                RF.deep from rfl, refuse_deep]
              exact AgreeR.deepR deep_formula _
            | succ n' =>
              show Agree ((reading w (n + 1) c [] (.un .not a0)).rd m s t)
                ((reading w' (n' + 1) (flatCtx fs) [] (.un .not (a0.fl π.r []))).rd m s t)
              rw [reading_notP w n c [] a0 h1, reading_notP w' n' (flatCtx fs) [] _ h1']
              simp only [RF.rd]
              exact Agree.bind (hRa s t n n' (swapMode m)) (fun _ => Agree.rfl)
        · intro hSR hSC n hn1 hd
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_notP w (n + 1) c [] a0 h1]
          exact hNa hSR hSC n (by omega) (by omega)
  | bin op a0 b0 iha ihb =>
    intro hb hw
    have hba : ∀ z, z ∈ a0.binders → π.B z :=
      fun z hz => hb z (by simp [Term.binders, hz])
    have hbb : ∀ z, z ∈ b0.binders → π.B z :=
      fun z hz => hb z (by simp [Term.binders, hz])
    have e1 : (Term.bin op a0 b0).depth = max a0.depth b0.depth + 1 := rfl
    by_cases hB : (Term.bin op a0 b0).s1 (okX c π.oki) [] = true
    · exact hbase _ hb hB
    · have hbin : (op = .and ∨ op = .or ∨ op = .imp) →
          (a0.s2a e plans c π.oki && b0.s2a e plans c π.oki) = true →
          ResA e plans w w' fs c π N (.bin op a0 b0) := by
        intro hop hw2
        simp only [Bool.and_eq_true] at hw2
        obtain ⟨hsa, hRa, hpa, hNa, hga⟩ := iha hba hw2.1
        obtain ⟨hsb, hRb, hpb, hNb, hgb⟩ := ihb hbb hw2.2
        have hP : (primT w.proj c.files [] a0 || primT w.proj c.files [] b0) = true ∧
            (primT w'.proj (flatCtx fs).files [] (a0.fl π.r []) ||
              primT w'.proj (flatCtx fs).files [] (b0.fl π.r [])) = true := by
          rcases hpa with h1 | h1
          · rcases hpb with h2 | h2
            · exfalso
              apply hB
              simp only [Term.s1, h1, h2, Bool.and_self]
            · exact ⟨by rw [h2.1, Bool.or_true], by rw [h2.2, Bool.or_true]⟩
          · exact ⟨by rw [h1.1, Bool.true_or], by rw [h1.2, Bool.true_or]⟩
        have h1 : primT w.proj c.files (keys ([] : Scope)) (.bin op a0 b0) = true := hP.1
        have h1' : primT w'.proj (flatCtx fs).files (keys ([] : Scope))
            (.bin op (a0.fl π.r []) (b0.fl π.r [])) = true := hP.2
        have hsF : (Term.bin op (a0.fl π.r []) (b0.fl π.r [])).s1 (okF fs) [] = true := by
          simp only [Term.s1, hsa, hsb, Bool.and_self]
        refine ⟨hsF, ?_, Or.inr ⟨h1, h1'⟩, ?_, signErr_conn _ _ _ op hop a0 b0 hga hgb⟩
        · intro s t n n' m
          cases n with
          | zero =>
            rw [show reading w 0 c [] (.bin op a0 b0) = RF.deep from rfl, refuse_deep]
            exact AgreeR.deepL deep_formula _
          | succ n =>
            cases n' with
            | zero =>
              rw [show reading w' 0 (flatCtx fs) [] ((Term.bin op a0 b0).fl π.r []) =
                RF.deep from rfl, refuse_deep]
              exact AgreeR.deepR deep_formula _
            | succ n' =>
              rcases hop with rfl | rfl | rfl
              · show Agree ((reading w (n + 1) c [] (.bin .and a0 b0)).rd m s t)
                  ((reading w' (n' + 1) (flatCtx fs) []
                    (.bin .and (a0.fl π.r []) (b0.fl π.r []))).rd m s t)
                rw [reading_andP w n c [] a0 b0 h1, reading_andP w' n' (flatCtx fs) [] _ _ h1']
                simp only [RF.rd]
                exact Agree.bind (hRa s t n n' m)
                  (fun x => AgreeR.cond x (hRb s t n n' m) Agree.rfl)
              · show Agree ((reading w (n + 1) c [] (.bin .or a0 b0)).rd m s t)
                  ((reading w' (n' + 1) (flatCtx fs) []
                    (.bin .or (a0.fl π.r []) (b0.fl π.r []))).rd m s t)
                rw [reading_orP w n c [] a0 b0 h1, reading_orP w' n' (flatCtx fs) [] _ _ h1']
                simp only [RF.rd]
                exact Agree.bind (hRa s t n n' m)
                  (fun x => AgreeR.cond x Agree.rfl (hRb s t n n' m))
              · show Agree ((reading w (n + 1) c [] (.bin .imp a0 b0)).rd m s t)
                  ((reading w' (n' + 1) (flatCtx fs) []
                    (.bin .imp (a0.fl π.r []) (b0.fl π.r []))).rd m s t)
                rw [reading_impP w n c [] a0 b0 h1, reading_impP w' n' (flatCtx fs) [] _ _ h1']
                simp only [RF.rd]
                exact Agree.bind (Agree.bind (hRa s t n n' (swapMode m)) (fun _ => Agree.rfl))
                  (fun x => AgreeR.cond x Agree.rfl (hRb s t n n' m))
        · intro hSR hSC n hn1 hd
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          have hna := hNa hSR hSC n (by omega) (by omega)
          have hnb := hNb hSR hSC n (by omega) (by omega)
          rcases hop with rfl | rfl | rfl
          · rw [reading_andP w (n + 1) c [] a0 b0 h1]
            exact ⟨hna, hnb⟩
          · rw [reading_orP w (n + 1) c [] a0 b0 h1]
            exact ⟨hna, hnb⟩
          · rw [reading_impP w (n + 1) c [] a0 b0 h1]
            exact ⟨hna, hnb⟩
      have hor : ∀ (x y : Bool), (x || y) = true → x ≠ true → y = true := by
        intro x y h hx
        rcases (Bool.or_eq_true _ _).mp h with h' | h'
        · exact absurd h' hx
        · exact h'
      cases op with
      | and =>
        have hw' : ((Term.bin .and a0 b0).s1 (okX c π.oki) [] ||
            (a0.s2a e plans c π.oki && b0.s2a e plans c π.oki)) = true := hw
        exact hbin (Or.inl rfl) (hor _ _ hw' hB)
      | or =>
        have hw' : ((Term.bin .or a0 b0).s1 (okX c π.oki) [] ||
            (a0.s2a e plans c π.oki && b0.s2a e plans c π.oki)) = true := hw
        exact hbin (Or.inr (Or.inl rfl)) (hor _ _ hw' hB)
      | imp =>
        have hw' : ((Term.bin .imp a0 b0).s1 (okX c π.oki) [] ||
            (a0.s2a e plans c π.oki && b0.s2a e plans c π.oki)) = true := hw
        exact hbin (Or.inr (Or.inr rfl)) (hor _ _ hw' hB)
      | _ => exact absurd hw hB
  | _ =>
    intro hb hw
    exact hbase _ hb hw

end Talia.Ref
