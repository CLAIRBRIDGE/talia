import Talia.Ref.Named
import Talia.Ref.EntryAct
import Talia.Ref.ActO

/-!
# Stage S2: the owner reads a step invariant of an instance

Limit first. This file covers a formula of the ENTRY that reads a step invariant `P` of a
plain instance `a` by the path (`a.P`), where `P` has a body of stage S1 with a primed name
(kind K1, `invS`), and the read stands under `!`, `&&`, `||`, `=>`, beside terms of the wider
stage of the entry and beside tests `a.go` of actions of plain instances (the base is
`Term.s2a` with `tw_ownerA`, `ActO.lean`; since the eighteenth part, case D). The later parts
add a formula of the owner read by its name (K3, K4, `tw_ownerF`). It does not cover a read
under an arm of `if`, in the body of a `let` or of a quantifier.

- `invO`, `Term.s2o`: the names and the formulas.
- `owner_reading`, `owner_walk` (`owner_ren` is in `ActO.lean`): the rename of the owner gives `a__P`; the
  reference reads `a.P` as the declaration of `P` in the copy; the walk of the owner leaves
  `a__P` at a framed place and writes `!unchanged_a && a__P` at an angle place.
- `tw_ownerN`: the reading of the walked formula agrees (the leaf is `name_rd` of the copy).
-/

namespace Talia.Ref

/-! ## The names and the formulas -/

/-- A STEP INVARIANT OF A PLAIN INSTANCE, READ BY THE OWNER (`a.P`): the path is one plain
instance of the entry, and the name is a step invariant of its module whose body is a term of
stage S1 with a primed name (`invS` in the copy). -/
def invO (e : File) (plans : List Plan) (path : Path) (x : String) : Bool :=
  match path with
  | [seg] => seg.index.isNone &&
      plans.any (fun pl => pl.inst.name == seg.name &&
        (invS (copyCtx e pl) (fun _ _ => false) x || invS2 (copyCtx e pl) (fun _ _ => false) x))
  | _ => false

/-- What `invO` says. -/
theorem invO_parts {e : File} {plans : List Plan} {path : Path} {x : String}
    (h : invO e plans path x = true) :
    ∃ pl, pl ∈ plans ∧ path = [⟨pl.inst.name, none⟩] ∧
      (invS (copyCtx e pl) (fun _ _ => false) x ||
        invS2 (copyCtx e pl) (fun _ _ => false) x) = true := by
  cases path with
  | nil => simp [invO] at h
  | cons seg rest =>
    cases rest with
    | cons _ _ => simp [invO] at h
    | nil =>
      obtain ⟨nm, idx⟩ := seg
      simp only [invO, Bool.and_eq_true, List.any_eq_true, Option.isNone_iff_eq_none,
        beq_iff_eq] at h
      obtain ⟨hi, pl, hpl, hnm, hinv⟩ := h
      subst hi
      subst hnm
      exact ⟨pl, hpl, rfl, hinv⟩

/-- A FORMULA OF THE OWNER THAT MAY READ A STEP INVARIANT OF AN INSTANCE: a formula of
`Term.s2a` (a term of the wider stage of the entry, a test `a.go`, and `!`, `&&`, `||`, `=>`
over them; since the eighteenth part, case D), or a read `a.P` (`invO`), or `!`, `&&`, `||`,
`=>` over such formulas.
These are the places where the reference and the walk know the sign of the read. -/
def Term.s2o (e : File) (plans : List Plan) (c : Ctx) (oki : Path → String → Bool) : Term → Bool
  | .un .not a => (Term.un .not a).s2a e plans c oki || a.s2o e plans c oki
  | .bin .and a b =>
    (Term.bin .and a b).s2a e plans c oki || (a.s2o e plans c oki && b.s2o e plans c oki)
  | .bin .or a b =>
    (Term.bin .or a b).s2a e plans c oki || (a.s2o e plans c oki && b.s2o e plans c oki)
  | .bin .imp a b =>
    (Term.bin .imp a b).s2a e plans c oki || (a.s2o e plans c oki && b.s2o e plans c oki)
  | .ref path x primed =>
    (Term.ref path x primed).s2a e plans c oki || (!primed && invO e plans path x)
  | tm => tm.s2a e plans c oki

/-! ## Lists -/

/-- A lookup finds the value of a key whose entries all have that value. -/
theorem lookup_unique {β : Type} : ∀ (l : List (String × β)) (k : String) (v : β),
    (k, v) ∈ l → (∀ v', (k, v') ∈ l → v' = v) → l.lookup k = some v
  | [], _, _, h, _ => by simp at h
  | (k0, v0) :: l, k, v, h, hu => by
    cases e : (k == k0) with
    | true =>
      have hk : k = k0 := by simpa using e
      subst hk
      have hv := hu v0 (by simp)
      simp [hv]
    | false =>
      simp only [List.lookup_cons, e]
      have hne : k ≠ k0 := by simpa using e
      refine lookup_unique l k v ?_ (fun v' hv' => hu v' (by simp [hv']))
      rcases List.mem_cons.mp h with h1 | h1
      · cases h1
        exact absurd rfl hne
      · exact h1

/-- In a list of lists with distinct entries, an entry is in one list only. -/
theorem flatMap_nodup_eq {α β : Type} : ∀ (l : List α) (f : α → List β),
    (l.flatMap f).Nodup → ∀ a b, a ∈ l → b ∈ l → ∀ v, v ∈ f a → v ∈ f b → a = b
  | [], _, _, a, _, ha, _, _, _, _ => by simp at ha
  | x :: xs, f, hnd, a, b, ha, hb, v, hva, hvb => by
    rw [List.flatMap_cons] at hnd
    have h2 := List.nodup_append.mp hnd
    rcases List.mem_cons.mp ha with ha1 | ha1
    · rcases List.mem_cons.mp hb with hb1 | hb1
      · rw [ha1, hb1]
      · subst ha1
        exact absurd rfl (h2.2.2 v hva v (List.mem_flatMap.mpr ⟨b, hb1, hvb⟩))
    · rcases List.mem_cons.mp hb with hb1 | hb1
      · subst hb1
        exact absurd rfl (h2.2.2 v hvb v (List.mem_flatMap.mpr ⟨a, ha1, hva⟩))
      · exact flatMap_nodup_eq xs f h2.2.1 a b ha1 hb1 v hva hvb

/-! ## The read `a.P` on the two sides -/

/-- The framed step invariants of the instances with `unchanged` of each instance, in the
names of the flat module: the table of the walk of the owner (`ownerTW`). -/
def ownerFrames (plans : List Plan) : List (String × Term) :=
  plans.flatMap (fun pl =>
    (framedNames true (bpFile pl.file)).map (fun x => (flatName pl.inst.name x,
      unchOf ((bpFile pl.file).states.map (fun d => flatName pl.inst.name d.name)))))


/-- `ownerT` at a term with one operand. -/
theorem ownerT_un (p : Project) (j : Nat) (files : List File) (bs : List String) (op : Op1)
    (a : Term) : ownerT p (j + 1) files bs (.un op a) = ownerT p j files bs a := rfl

/-- `ownerT` at a term with two operands. -/
theorem ownerT_bin (p : Project) (j : Nat) (files : List File) (bs : List String) (op : Op2)
    (a b : Term) :
    ownerT p (j + 1) files bs (.bin op a b) =
      (ownerT p j files bs a || ownerT p j files bs b) := rfl

/-- A READ OF A STEP INVARIANT THROUGH AN INSTANCE READS A STEP INVARIANT BY NAME, at each
depth above 0. -/
theorem owner_namedT (p : Project) (files : List File) (a x : String) (pr : Property)
    (fs' : List File) (hl : lookupStatic p files [⟨a, none⟩] x = .prop pr)
    (hk : pr.kind = .invariant) (htm : tmplAt p files [a] = some fs')
    (hp : primT p fs' [] pr.body = true) :
    ∀ j, 0 < j → namedT p j files [] (.ref [⟨a, none⟩] x false) = true := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp [namedT, hl, hk, htm, hp]

/-- A READ OF A STEP INVARIANT THROUGH AN INSTANCE IS A READ OF A STEP INVARIANT OF AN INSTANCE
(`ownerT`: the static test of a formula of the owner), at each depth above 0. -/
theorem owner_ownerT (p : Project) (files : List File) (a x : String) (pr : Property)
    (fs' : List File) (i : Inst) (hl : lookupStatic p files [⟨a, none⟩] x = .prop pr)
    (hk : pr.kind = .invariant) (htm : tmplAt p files [a] = some fs')
    (hfi : findDecl files a = .inst i) (hp : primT p fs' [] pr.body = true) :
    ∀ j, 0 < j → ownerT p j files [] (.ref [⟨a, none⟩] x false) = true := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp [ownerT, hl, hk, htm, instAt, hfi, hp]

/-- THE READING OF `a.P` BY THE OWNER IS THE DECLARATION OF `P` IN THE COPY `a`, from the
depth 3 on (the copy is found from the depth 2 on). -/
theorem owner_reading (w : World) (c c' : Ctx) (a x : String) (pr : Property)
    (fs' : List File) (n : Nat) (hl : lookupStatic w.proj c.files [⟨a, none⟩] x = .prop pr)
    (hk : pr.kind = .invariant) (htm : tmplAt w.proj c.files [a] = some fs')
    (hp : primT w.proj fs' [] pr.body = true)
    (hdes : descend w (n + 1 + 1) c [(a, none)] = pure c') :
    reading w (n + 1 + 1 + 1) c [] (.ref [⟨a, none⟩] x false) = declared w (n + 1 + 1) c' pr := by
  have h1 : primT w.proj c.files (keys ([] : Scope)) (.ref [⟨a, none⟩] x false) = false := by
    simp [primT, hl]
  have h2 : namedT w.proj deepFuel c.files (keys ([] : Scope)) (.ref [⟨a, none⟩] x false) =
      true :=
    owner_namedT w.proj c.files a x pr fs' hl hk htm hp deepFuel (by unfold deepFuel; omega)
  have hr : resolvePath .scopeFirst (decls w (n + 1 + 1) c) ([] : Scope) #[] #[]
      [⟨a, none⟩] = .ok [(a, none)] := rfl
  have hdes' : descend w (n + 1 + 1) c [(a, none)] = .ok c' := hdes
  simp only [reading, h1, h2, hl, hr, hdes', Bool.not_false, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- THE WALK OF THE OWNER AT `a__P`, for a step invariant `P` of a plain instance `a` (a step
name of its template, `stepNames_copy`): the name at a framed place, `!unchanged_a && a__P` at an angle
place. The table of the walk has the name with `unchanged` of its instance (the names of the
properties of the flat file are distinct), and the name is no formula of the owner. -/
theorem owner_walk {p : Project} {e : File} {plans : List Plan}
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (pl : Plan) (hpl : pl ∈ plans)
    (pr : Property) (hpr : pr ∈ pl.file.props) (hk : pr.kind = .invariant)
    (hin : pr.name ∈ stepNames true (bpFile pl.file)) :
    (entryW plans e).names.isEmpty = false ∧
    (entryW plans e).names.contains (flatName pl.inst.name pr.name) = true ∧
    ∀ (k : Nat) (inside : List String) (ev neg : Bool),
      tw (entryW plans e) (k + 1) inside [] ev neg
          (.ref [] (flatName pl.inst.name pr.name) false) =
        .ok (if ev != neg then
          .bin .and
            (.un .not (unchOf (pl.file.states.map (fun d => flatName pl.inst.name d.name))))
            (.ref [] (flatName pl.inst.name pr.name) false)
          else .ref [] (flatName pl.inst.name pr.name) false) := by
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨hfN, _⟩, _⟩, _⟩, _⟩ := hn'
  have hPN : ((flatOf true {} p e plans).props.map (·.name)).Nodup :=
    nodup_right _ _ (nodup_left _ _ (nodup_left _ _ hfN))
  rw [flat_prop_names] at hPN
  have hIN := nodup_right _ _ hPN
  have hdis := (List.nodup_append.mp hPN).2.2
  have hmemF : pr.name ∈ framedNames true (bpFile pl.file) := by
    show pr.name ∈ ((bpFile pl.file).props.filter (fun q => q.kind == .invariant &&
      (stepNames true (bpFile pl.file)).contains q.name)).map (·.name)
    refine List.mem_map.mpr ⟨bpProp (bName pl.file.declNames) pr,
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨pr, hpr, rfl⟩, ?_⟩, rfl⟩
    show (pr.kind == PropKind.invariant &&
      (stepNames true (bpFile pl.file)).contains pr.name) = true
    rw [hk]
    simp [hin, show (PropKind.invariant == PropKind.invariant) = true from rfl]
  have hst : (bpFile pl.file).states.map (fun d => flatName pl.inst.name d.name) =
      pl.file.states.map (fun d => flatName pl.inst.name d.name) := by
    rw [show (bpFile pl.file).states = pl.file.states.map (fun d =>
      ({ d with range := d.range.map (fun r => (r.1.bp (bName pl.file.declNames) [],
        r.2.bp (bName pl.file.declNames) [])) } : StateDecl)) from rfl, List.map_map]
    rfl
  have hmem : (flatName pl.inst.name pr.name,
      unchOf (pl.file.states.map (fun d => flatName pl.inst.name d.name))) ∈
      ownerFrames plans := by
    refine List.mem_flatMap.mpr ⟨pl, hpl, ?_⟩
    rw [← hst]
    exact List.mem_map.mpr ⟨pr.name, hmemF, rfl⟩
  have hseg : ∀ (q : Plan) (y : String), y ∈ framedNames true (bpFile q.file) →
      flatName q.inst.name y ∈ q.file.props.map (fun r => flatName q.inst.name r.name) := by
    intro q y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (framed_sub q.file y hy)
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  have hfr : (ownerFrames plans).lookup (flatName pl.inst.name pr.name) =
      some (unchOf (pl.file.states.map (fun d => flatName pl.inst.name d.name))) := by
    refine lookup_unique _ _ _ hmem (fun v' hv' => ?_)
    obtain ⟨q, hq, hm2⟩ := List.mem_flatMap.mp hv'
    obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hm2
    have h1 : flatName q.inst.name y = flatName pl.inst.name pr.name := congrArg Prod.fst hyeq
    have h2 : unchOf ((bpFile q.file).states.map (fun d => flatName q.inst.name d.name)) = v' :=
      congrArg Prod.snd hyeq
    have hm3 := hseg q y hy
    rw [h1] at hm3
    have hqe : q = pl := flatMap_nodup_eq plans _ hIN q pl hq hpl _ hm3 (hseg pl pr.name hmemF)
    rw [hqe] at h2
    rw [← h2, hst]
  have hnmem : flatName pl.inst.name pr.name ∈ (entryW plans e).names := by
    show flatName pl.inst.name pr.name ∈ (ownerFrames plans).map (·.1)
    exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  have hnm : (entryW plans e).names.contains (flatName pl.inst.name pr.name) = true := by
    simpa using hnmem
  have hfm : (entryW plans e).formulas.lookup (flatName pl.inst.name pr.name) = none :=
    lookup_absent _ _ (fun kv hkv hkx =>
      hdis kv.1 (entryW_formulas plans e kv hkv) kv.1
        (by rw [hkx]; exact List.mem_flatMap.mpr ⟨pl, hpl, hseg pl pr.name hmemF⟩) rfl)
  refine ⟨?_, hnm, fun k inside ev neg => tw_name _ k inside ev neg _ _ hfm hnm rfl hfr rfl⟩
  cases hE : (entryW plans e).names with
  | nil =>
    rw [hE] at hnmem
    simp at hnmem
  | cons _ _ => rfl

/-! ## The theorem on the readings -/

/-- A formula of the owner and its walked term have no read with no sign: the static refusal
of the reference is none in the entry, and none for the walked term in the flat module. -/
abbrev SgO (w w' : World) (fs : List File) (c : Ctx) (tm T : Term) : Prop :=
  signErr w.proj c.files [] tm = none ∧ signErr w'.proj (flatCtx fs).files [] T = none

/-- A negation has no read with no sign when its operand has none. -/
theorem sgO_not {w w' : World} {fs : List File} {c : Ctx} (a Ta : Term)
    (h : SgO w w' fs c a Ta) : SgO w w' fs c (.un .not a) (.un .not Ta) :=
  ⟨(signErr_not _ _ _ _).trans h.1, (signErr_not _ _ _ _).trans h.2⟩

/-- `&&`, `||` and `=>` have no read with no sign when their operands have none. -/
theorem sgO_bin {w w' : World} {fs : List File} {c : Ctx} (op : Op2)
    (hop : op = .and ∨ op = .or ∨ op = .imp) (a b Ta Tb : Term)
    (ha : SgO w w' fs c a Ta) (hb : SgO w w' fs c b Tb) :
    SgO w w' fs c (.bin op a b) (.bin op Ta Tb) :=
  ⟨signErr_conn _ _ _ op hop a b ha.1 hb.1, signErr_conn _ _ _ op hop Ta Tb ha.2 hb.2⟩

/-- The readings of a formula of the owner and of its walked term agree on the states of the
model, from the depth of the formula plus 3 and of the walked term plus 2 on. -/
abbrev RdO (w w' : World) (fs : List File) (c : Ctx) (Inv : St → Prop) (tm : Term)
    (ev neg : Bool) (T : Term) : Prop :=
  ∀ s t, Inv s → Inv t → ∀ n n', tm.depth + 4 ≤ n → T.depth + 5 ≤ n' →
    Agree ((reading w n c [] tm).rd (modeOf ev neg) s t)
      ((reading w' n' (flatCtx fs) [] T).rd (modeOf ev neg) s t)

/-- A formula of the owner and its walked term read a step invariant by name, at each depth
above their own; the walk of the owner knows a framed step invariant; the formula reads a
step invariant of an instance (`ownerT`); and the formula after the rename `R` reads a framed
step invariant of the walk by its name. -/
abbrev NamedO (w w' : World) (fs : List File) (c : Ctx) (W : TW) (tm R T : Term) : Prop :=
  (∀ j, tm.depth + 1 < j → namedT w.proj j c.files [] tm = true) ∧
  (∀ j, T.depth < j → namedT w'.proj j (flatCtx fs).files [] T = true) ∧
  W.names.isEmpty = false ∧
  (∀ j, tm.depth + 1 < j → ownerT w.proj j c.files [] tm = true) ∧
  (freeNames [] R).any W.names.contains = true

/-- A formula with two operands reads a step invariant by name when one operand does. -/
theorem namedO_bin {w w' : World} {fs : List File} {c : Ctx} {W : TW} (op : Op2)
    (a b Ra Rb Ta Tb : Term)
    (h : NamedO w w' fs c W a Ra Ta ∨ NamedO w w' fs c W b Rb Tb) :
    NamedO w w' fs c W (.bin op a b) (.bin op Ra Rb) (.bin op Ta Tb) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.bin op a b).depth = max a.depth b.depth + 1 := rfl
    rw [namedT_bin]
    rcases h with h | h
    · rw [h.1 i (by omega), Bool.true_or]
    · rw [h.1 i (by omega), Bool.or_true]
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.bin op Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
    rw [namedT_bin]
    rcases h with h | h
    · rw [h.2.1 i (by omega), Bool.true_or]
    · rw [h.2.1 i (by omega), Bool.or_true]
  · rcases h with h | h
    · exact h.2.2.1
    · exact h.2.2.1
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.bin op a b).depth = max a.depth b.depth + 1 := rfl
    rw [ownerT_bin]
    rcases h with h | h
    · rw [h.2.2.2.1 i (by omega), Bool.true_or]
    · rw [h.2.2.2.1 i (by omega), Bool.or_true]
  · show (freeNames [] Ra ++ freeNames [] Rb).any W.names.contains = true
    rw [List.any_append]
    rcases h with h | h
    · rw [h.2.2.2.2, Bool.true_or]
    · rw [h.2.2.2.2, Bool.or_true]

/-- A negation reads a step invariant by name when its operand does. -/
theorem namedO_not {w w' : World} {fs : List File} {c : Ctx} {W : TW}
    (a Ra Ta : Term) (h : NamedO w w' fs c W a Ra Ta) :
    NamedO w w' fs c W (.un .not a) (.un .not Ra) (.un .not Ta) := by
  refine ⟨?_, ?_, h.2.2.1, ?_, h.2.2.2.2⟩
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.un Op1.not a).depth = a.depth + 1 := rfl
    rw [namedT_un]
    exact h.1 i (by omega)
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.un Op1.not Ta).depth = Ta.depth + 1 := rfl
    rw [namedT_un]
    exact h.2.1 i (by omega)
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.un Op1.not a).depth = a.depth + 1 := rfl
    rw [ownerT_un]
    exact h.2.2.2.1 i (by omega)

/-- The readings of a formula of the owner and of its walked term do not end at the depth
bound, from a depth on: the depth of the formula, the bound `N` on the reads, the bound `M` on
the bodies of the step invariants of the instances, and for the walked term the bound `D` on
`unchanged` of an instance. -/
abbrev NdO (w w' : World) (fs : List File) (c : Ctx) (N M D : Nat) (tm T : Term) : Prop :=
  (∀ n, tm.depth + N + M + 2 ≤ n → (reading w (n + 1) c [] tm).nd) ∧
  (∀ n, T.depth + N + M + D + 3 ≤ n → (reading w' (n + 1) (flatCtx fs) [] T).nd)

/-- The depth twin of `tw_ownerN`, with what it needs: the entry, each copy and the flat
module are safe with the bound `N` on their reads, and the body of each invariant of the
module of an instance is at most `M` deep. -/
abbrev NdPO (e : File) (plans : List Plan) (w w' : World) (fs : List File) (c : Ctx)
    (oki : Path → String → Bool) (N M D : Nat) (tm T : Term) : Prop :=
  SafeN w c (okX c oki) N →
  (∀ pl, pl ∈ plans → SafeN w (copyCtx e pl) (okX (copyCtx e pl) (fun _ _ => false)) N) →
  SafeN w' (flatCtx fs) (okF fs) N →
  (∀ pl, pl ∈ plans → ∀ x pr, (copyCtx e pl).find x = .prop pr → pr.kind = .invariant →
    pr.body.depth + 3 ≤ M) →
  M + D + 2 < 100000 → NdO w w' fs c N M D tm T

/-- THE LEAF OF A READ `a.x` BY THE OWNER, where `x` is an invariant of the module of a plain
instance whose body is the name of an invariant of `invS` (K2 with one link: `qk { a.upn }` with
`upn { up }`). The reference reads `a.x` as the declaration of `x` in the copy; the walk of the
owner leaves `a__x` at a framed place and writes `!unchanged_a && a__x` at an angle place; the
leaf of K2 in the copy (`name_rd2`) gives the two places. -/
theorem tw_ownerK2 {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (N M D : Nat) (hD : ∀ pl, pl ∈ plans → pl.file.states.length ≤ D)
    (pl : Plan) (hpl : pl ∈ plans) (x : String)
    (hinv2 : invS2 (copyCtx e pl) (fun _ _ => false) x = true)
    (hinv : (invS (copyCtx e pl) (fun _ _ => false) x ||
      invS2 (copyCtx e pl) (fun _ _ => false) x) = true)
    (ev neg : Bool) (k : Nat) (inside : List String) (hk0 : 0 < k) :
    ∃ T, tw (entryW plans e) k inside [] ev neg
        ((Term.ref [⟨pl.inst.name, none⟩] x false).fl (entryPass e plans).r []) = .ok T ∧
      T.depth ≤ (Term.ref [⟨pl.inst.name, none⟩] x false).depth + D + 2 ∧
      RdO (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans] (entryCtxOf e)
        (InvS1 e plans) (.ref [⟨pl.inst.name, none⟩] x false) ev neg T ∧
      NdPO e plans (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) (entryPass e plans).oki N M D (.ref [⟨pl.inst.name, none⟩] x false) T ∧
      ((Term.ref [⟨pl.inst.name, none⟩] x false).s2a e plans
          (entryCtxOf e) (entryPass e plans).oki = true ∨
        NamedO (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
          (entryCtxOf e) (entryW plans e) (.ref [⟨pl.inst.name, none⟩] x false)
          ((Term.ref [⟨pl.inst.name, none⟩] x false).fl (entryPass e plans).r []) T) ∧
      SgO (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans] (entryCtxOf e)
        (.ref [⟨pl.inst.name, none⟩] x false) T := by
  have hF : deepFuel = 100000 := rfl
  have hTF : termFuel = 100000 := rfl
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨_, heN⟩, _⟩, _⟩, hiN⟩ := hn'
  have hd : (Term.ref ([⟨pl.inst.name, none⟩] : Path) x false).depth < k := hk0
  obtain ⟨prx, y, hf, hk, hbx, hy⟩ := invS2_parts hinv2
  obtain ⟨pry, hfy, hky, hsy, hpy⟩ := invS_parts hy
  have hkc : Known e plans (copyCtx e pl) (instPass pl) := Or.inr ⟨pl, hpl, rfl, rfl⟩
  have hA' := flatten_copyA hplan hn hS (plan_closed hplan) _ _ hkc
  have hc' := hA'.base
  have hr' := known_ren hkc
  obtain ⟨hdes, hplN, hins⟩ := plan_facts hplan hn hS pl hpl
  obtain ⟨i0, hi0, hpo⟩ := mapM_mem (planOne p) e.insts plans (plan_mapM hplan) pl hpl
  have hpo1 := (planOne_ok hpo).1
  have hfi : findDecl [e] pl.inst.name = .inst pl.inst :=
    find_of_mem e pl.inst.name (.inst pl.inst) heN (kinds_inst e pl.inst (hpo1 ▸ hi0))
  obtain ⟨hprx, hname⟩ := find_prop pl.file x prx hf
  subst hname
  obtain ⟨hpry, hnamey⟩ := find_prop pl.file y pry hfy
  subst hnamey
  have hNm := names_copy (p := p) hplan hn hS pl hpl
  have hxN : (invS (copyCtx e pl) (instPass pl).oki prx.name ||
      invS2 (copyCtx e pl) (instPass pl).oki prx.name) = true := by
    simp only [show invS2 (copyCtx e pl) (instPass pl).oki prx.name = true from hinv2,
      Bool.or_true]
  have hyN : (invS (copyCtx e pl) (instPass pl).oki pry.name ||
      invS2 (copyCtx e pl) (instPass pl).oki pry.name) = true := by
    simp only [show invS (copyCtx e pl) (instPass pl).oki pry.name = true from hy,
      Bool.true_or]
  obtain ⟨_, prx', hf'x, hk'x, hpr'x⟩ := hNm.flat prx.name prx hf hk hxN
  obtain ⟨hbby, pry', hf'y, hk'y, hpr'y⟩ := hNm.flat pry.name pry hfy hky hyN
  have hreny := hNm.ren pry.name hyN
  have hpr'x2 : prx'.body = .bin .or (unchOf ((copyCtx e pl).states.map
      (fun d => flatName pl.inst.name d.name))) (.ref [] (flatName pl.inst.name pry.name) false) := by
    rw [hpr'x, hbx]
    simp [Term.bp, Term.fl, hreny]
  have hcs : (copyCtx e pl).states = pl.file.states := by
    simp [Ctx.states, copyCtx, Ctx.files]
  have hci : (copyCtx e pl).insts = [] := by simp [Ctx.insts, copyCtx, Ctx.files, hins]
  have hcne : (copyCtx e pl).states ≠ [] := by
    rw [hcs]
    exact planOne_states hpo
  have hstates : ∀ d, d ∈ (copyCtx e pl).states → okS (copyCtx e pl) [] d.name = true :=
    fun d hd => by
      have hd' : d ∈ pl.file.states := hcs ▸ hd
      have hfd : (copyCtx e pl).find d.name = .state d :=
        find_of_mem pl.file d.name (.state d) hplN (kinds_state pl.file d hd')
      simp [okS, hfd]
  have hds : prx.name ∈ pl.file.declNames := prop_declName pl.file prx hprx
  have hflR := owner_ren e plans hiN pl hpl prx.name hds false
  obtain ⟨_, hinx⟩ := (stepNames_copyN hplan hn hS pl hpl prx.name prx hf hk hinv).2
  obtain ⟨hWne, hWnm, htwN⟩ := owner_walk (e := e) hn pl hpl prx hprx hk hinx
  have hstc := owner_lookup p e pl hfi (plan_closed hplan pl hpl) prx.name
  have hl : lookupStatic (refWorld p e plans).proj (entryCtxOf e).files
      [⟨pl.inst.name, none⟩] prx.name = .prop prx := hstc.1.trans hf
  have hly : lookupStatic (refWorld p e plans).proj (copyCtx e pl).files [] pry.name =
      .prop pry := (lookup_own _ _ _).trans hfy
  have hprimRy : primT (refWorld p e plans).proj (copyCtx e pl).files [] pry.body = true := by
    rw [primT_xp _ _ _ (xpath_copy hc') pry.body [] hsy, hpy]
  have hnRy := namedT_inv (refWorld p e plans).proj (copyCtx e pl) pry.name pry hfy hky hprimRy
  have h1y : primT (refWorld p e plans).proj [pl.file] [] (.ref [] pry.name false) = false := by
    have h : findDecl [pl.file] pry.name = .prop pry := hfy
    simp [primT, lookupStatic, tmplAt, h]
  have hnRy' : ∀ j, 0 < j → namedT (refWorld p e plans).proj j [pl.file] []
      (.ref [] pry.name false) = true := hnRy
  have htm : tmplAt (refWorld p e plans).proj (entryCtxOf e).files [pl.inst.name] =
      some [pl.file] := hstc.2
  have hnR : ∀ j, 1 < j → namedT (refWorld p e plans).proj j (entryCtxOf e).files []
      (.ref [⟨pl.inst.name, none⟩] prx.name false) = true := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp [namedT, hl, hk, htm, hbx, h1y, hnRy' i (by omega)]
  have hoR : ∀ j, 1 < j → ownerT (refWorld p e plans).proj j (entryCtxOf e).files []
      (.ref [⟨pl.inst.name, none⟩] prx.name false) = true := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hfi' : findDecl (entryCtxOf e).files pl.inst.name = .inst pl.inst := hfi
    simp [ownerT, hl, hk, htm, instAt, hfi', hbx, h1y, hnRy' i (by omega)]
  have hfree : (freeNames [] (Term.ref ([] : Path) (flatName pl.inst.name prx.name)
      false)).any (entryW plans e).names.contains = true := by
    show ([flatName pl.inst.name prx.name].any (entryW plans e).names.contains) = true
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    exact hWnm
  have hrd : ∀ j, reading (refWorld p e plans) (j + 1 + 1 + 1) (entryCtxOf e) []
      (.ref [⟨pl.inst.name, none⟩] prx.name false) =
      declared (refWorld p e plans) (j + 1 + 1) (copyCtx e pl) prx := by
    intro j
    have h1 : primT (refWorld p e plans).proj (entryCtxOf e).files (keys ([] : Scope))
        (.ref [⟨pl.inst.name, none⟩] prx.name false) = false := by
      simp [primT, hl]
    have h2 : namedT (refWorld p e plans).proj deepFuel (entryCtxOf e).files
        (keys ([] : Scope)) (.ref [⟨pl.inst.name, none⟩] prx.name false) = true :=
      hnR deepFuel (by unfold deepFuel; omega)
    have hr : resolvePath .scopeFirst (decls (refWorld p e plans) (j + 1 + 1) (entryCtxOf e))
        ([] : Scope) #[] #[] [⟨pl.inst.name, none⟩] = .ok [(pl.inst.name, none)] := rfl
    have hdes' : descend (refWorld p e plans) (j + 1 + 1) (entryCtxOf e)
        [(pl.inst.name, none)] = .ok (copyCtx e pl) := hdes j
    simp only [reading, h1, h2, hl, hr, hdes', Bool.not_false, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] <;> rfl
  have hlx : lookupStatic (refWorld p e plans).proj (copyCtx e pl).files [] prx.name =
      .prop prx := (lookup_own _ _ _).trans hf
  have hnRc' : ∀ i, 0 < i → namedT (refWorld p e plans).proj (i + 1) (copyCtx e pl).files []
      (.ref [] prx.name false) = true := by
    intro i hi
    have h1c : primT (refWorld p e plans).proj (copyCtx e pl).files []
        (.ref [] pry.name false) = false := by simp [primT, hly]
    simp [namedT, hlx, hk, tmplAt, hbx, h1c, hnRy i hi]
  have hnRc : namedT (refWorld p e plans).proj deepFuel (copyCtx e pl).files
      (keys ([] : Scope)) (.ref [] prx.name false) = true := hnRc' 99999 (by omega)
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (instPass pl).B z :=
    fun z hz => by simp [keys] at hz
  have ht : ((pry.body.bp (instPass pl).β []).fl (instPass pl).r []).s1
      (okF [flatOf true {} p e plans]) [] = true ∧
      ((pry.body.bp (instPass pl).β []).fl (instPass pl).r []).stepC
        (flatCtx [flatOf true {} p e plans]) [] = pry.body.stepC (copyCtx e pl) [] :=
    tr_x hA' pry.body [] hnil hbby hsy
  have hsU0 : (unchOf ((copyCtx e pl).states.map
      (fun d => flatName pl.inst.name d.name))).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true :=
    unch_s1 _ _ (fun z hz => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz
      obtain ⟨d', hd', hdk⟩ := hc'.stateq d.name (hstates d hd)
      have hd2 : findDecl [flatOf true {} p e plans] (flatName pl.inst.name d.name) =
          .state d' := hd'
      simp [okS, Ctx.find, flatCtx, Ctx.files, hd2])
  have hsUx : (unchOf ((copyCtx e pl).states.map
      (fun d => flatName pl.inst.name d.name))).s1
      (okF [flatOf true {} p e plans]) [] = true := s1_wideX (s1_wide hsU0)
  have hUd : (unchOf ((copyCtx e pl).states.map
      (fun d => flatName pl.inst.name d.name))).depth ≤ D := by
    have h := unch_depth ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name))
    rw [List.length_map] at h
    have hlen : (copyCtx e pl).states.length = pl.file.states.length := by rw [hcs]
    exact Nat.le_trans h (by rw [hlen]; exact hD pl hpl)
  have hUe : unchOf (pl.file.states.map (fun d => flatName pl.inst.name d.name)) =
      unchOf ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name)) := by
    rw [hcs]
  have hys : (copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name) ≠ [] :=
    fun h => hcne (List.map_eq_nil_iff.mp h)
  have hprimFy : primT (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
      [] pry'.body = true := by
    have h := primT_x (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
      (okF [flatOf true {} p e plans]) (fun _ _ h => okX_nil h) _ [] ht.1
    rw [ht.2, hpy] at h
    rw [hpr'y]
    simp only [primT, h, Bool.or_true]
  have g1 := primT_x (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
    (okF [flatOf true {} p e plans]) (fun _ _ h => okX_nil h) _ [] hsUx
  rw [unch_stepC _ _ _ hys] at g1
  have hprimFx : primT (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
      [] prx'.body = true := by
    rw [hpr'x2]
    simp only [primT, g1, Bool.true_or]
  have hnF := namedT_inv (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
    (flatName pl.inst.name prx.name) prx' hf'x hk'x hprimFx
  have hnFy := namedT_inv (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
    (flatName pl.inst.name pry.name) pry' hf'y hk'y hprimFy
  have e0 : (Term.ref ([⟨pl.inst.name, none⟩] : Path) prx.name false).depth = 0 := rfl
  have hdB' : ((pry.body.bp (instPass pl).β []).fl (instPass pl).r []).depth =
      pry.body.depth := by
    rw [depth_fl _ hr', depth_bp]
  have hsP'y : pry'.body.s1 (okF [flatOf true {} p e plans]) [] = true := by
    rw [hpr'y]
    simp only [Term.s1, hsUx, ht.1, Bool.and_self]
  have hNR := name_rd2 hA' pl.inst.name rfl hci hcne hstates prx.name pry.name prx pry prx'
    pry' hf hk hbx hfy hky hbby hsy hpy hf'x hk'x hpr'x2 hf'y hk'y hpr'y
  -- the declarations in the copy and in the flat module, for the depth twin
  have hstepR : isStep (refWorld p e plans).proj (copyCtx e pl).files prx.body = true := by
    rw [hbx]
    simp only [isStep, hnRy deepFuel (by rw [hF]; omega), Bool.or_true]
  have hoRc : formulaT (refWorld p e plans).proj (copyCtx e pl).files prx.body = false := by
    rw [hbx]
    have hown : ownerT (refWorld p e plans).proj deepFuel (copyCtx e pl).files []
        (.ref [] pry.name false) = false := by
      rw [show deepFuel = 99999 + 1 from rfl, ownerT_own _ _ _ _ hly hky,
        ownerT_g2 _ _ _ (static2_copy hc') 99999 pry.body [] hsy]
    simp only [formulaT, hown, Bool.and_false]
  have hstepF : isStep (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
      prx'.body = true := by
    simp only [isStep, hprimFx, Bool.true_or]
  have hlFy : lookupStatic (flatWorld p e plans).proj
      (flatCtx [flatOf true {} p e plans]).files [] (flatName pl.inst.name pry.name) =
      .prop pry' := (lookup_own _ _ _).trans hf'y
  have hoF : formulaT (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
      prx'.body = false := by
    rw [hpr'x2]
    have hownU := ownerT_g2 (flatWorld p e plans).proj
      (flatCtx [flatOf true {} p e plans]).files (okF [flatOf true {} p e plans])
      (static2_own _ _) 99999 _ [] hsUx
    have hownY : ownerT (flatWorld p e plans).proj 99999
        (flatCtx [flatOf true {} p e plans]).files []
        (.ref [] (flatName pl.inst.name pry.name) false) = false := by
      rw [show (99999 : Nat) = 99998 + 1 from rfl, ownerT_own _ _ _ _ hlFy hk'y,
        ownerT_g2 _ _ (okF [flatOf true {} p e plans]) (static2_own _ _) 99998 pry'.body []
          hsP'y]
    have e : ownerT (flatWorld p e plans).proj deepFuel
        (flatCtx [flatOf true {} p e plans]).files []
        (.bin .or (unchOf ((copyCtx e pl).states.map
          (fun d => flatName pl.inst.name d.name)))
          (.ref [] (flatName pl.inst.name pry.name) false)) =
        (ownerT (flatWorld p e plans).proj 99999 (flatCtx [flatOf true {} p e plans]).files []
          (unchOf ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name))) ||
         ownerT (flatWorld p e plans).proj 99999 (flatCtx [flatOf true {} p e plans]).files []
          (.ref [] (flatName pl.inst.name pry.name) false)) := rfl
    simp only [formulaT, e, hownU, hownY, Bool.or_self, Bool.and_false]
  have hnamedOr : namedT (flatWorld p e plans).proj deepFuel
      (flatCtx [flatOf true {} p e plans]).files []
      (.bin .or (unchOf ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name)))
        (.ref [] (flatName pl.inst.name pry.name) false)) = true := by
    rw [show deepFuel = 99999 + 1 from rfl, namedT_bin, hnFy 99999 (by omega), Bool.or_true]
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have htw := htwN k inside ev neg
  rw [hUe] at htw
  have hRref : ∀ (hSC : ∀ pl, pl ∈ plans →
        SafeN (refWorld p e plans) (copyCtx e pl) (okX (copyCtx e pl) (fun _ _ => false)) N)
      (hM : ∀ pl, pl ∈ plans → ∀ x pr, (copyCtx e pl).find x = .prop pr →
        pr.kind = .invariant → pr.body.depth + 3 ≤ M) (_ : M + D + 2 < 100000) (n : Nat),
      (Term.ref ([⟨pl.inst.name, none⟩] : Path) prx.name false).depth + N + M + 2 ≤ n →
      (reading (refWorld p e plans) (n + 1) (entryCtxOf e) []
        (.ref [⟨pl.inst.name, none⟩] prx.name false)).nd := by
    intro hSC hM hMb n hn
    have hMy := hM pl hpl pry.name pry hfy hky
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 + 1 := ⟨n - 3, by omega⟩
    rw [hrd (i + 1), declared_step _ (i + 1 + 1) _ prx hstepR hoRc]
    simp only [RF.nd]
    refine ⟨fun s => frame_nd _ _ (hSC pl hpl).nomaps (hSC pl hpl).noinst (i + 1 + 1)
      (by omega) s, fun s t => RF.rd_nd _ ?_ .framed s t⟩
    rw [hbx, reading_inv _ i _ pry.name pry hfy hky hprimRy]
    exact declared_ndN (hSC pl hpl) pry i (by omega) (by rw [hTF]; omega) hsy
  have hndF : ∀ (hSF : SafeN (flatWorld p e plans) (flatCtx [flatOf true {} p e plans])
        (okF [flatOf true {} p e plans]) N)
      (hM : ∀ pl, pl ∈ plans → ∀ x pr, (copyCtx e pl).find x = .prop pr →
        pr.kind = .invariant → pr.body.depth + 3 ≤ M) (_ : M + D + 2 < 100000) (n : Nat),
      N + M + D + 3 ≤ n →
      (reading (flatWorld p e plans) (n + 1) (flatCtx [flatOf true {} p e plans]) []
        (.ref [] (flatName pl.inst.name prx.name) false)).nd := by
    intro hSF hM hMb n hn
    have hMy := hM pl hpl pry.name pry hfy hky
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 + 1 + 1 := ⟨n - 4, by omega⟩
    rw [reading_inv _ (i + 1 + 1 + 1) _ (flatName pl.inst.name prx.name) prx' hf'x hk'x
        hprimFx, declared_step _ (i + 1 + 1 + 1) _ prx' hstepF hoF]
    simp only [RF.nd]
    refine ⟨fun s => frame_nd _ _ hSF.nomaps hSF.noinst (i + 1 + 1 + 1) (by omega) s,
      fun s t => RF.rd_nd _ ?_ .framed s t⟩
    rw [hpr'x2, reading_orN _ (i + 1 + 1) _ [] _ _ hnamedOr]
    simp only [RF.nd]
    refine ⟨reading_ndN hSF (i + 1) _ [] (by omega) (by rw [hTF]; omega) hsUx, ?_⟩
    rw [reading_inv _ i _ (flatName pl.inst.name pry.name) pry' hf'y hk'y hprimFy]
    have hdP : pry'.body.depth ≤ max (unchOf ((copyCtx e pl).states.map
        (fun d => flatName pl.inst.name d.name))).depth pry.body.depth + 1 := by
      rw [hpr'y]
      simp only [Term.depth, hdB']
      omega
    exact declared_ndN hSF pry' i (by omega) (by rw [hTF]; omega) hsP'y
  rw [hflR]
  cases hm : (ev != neg) with
  | false =>
    have hmode : modeOf ev neg = .framed := by simp [modeOf, hm]
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at htw
    refine ⟨.ref [] (flatName pl.inst.name prx.name) false, htw, Nat.zero_le _, ?_, ?_,
      Or.inr ⟨fun j hj => hnR j (by omega), fun j hj => hnF j (by omega), hWne,
        fun j hj => hoR j (by omega), hfree⟩, rfl, rfl⟩
    · intro s t hs' ht' n n' hn' hn''
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 + 1 := ⟨n - 3, by omega⟩
      rw [hmode, hrd j, ← reading_name (refWorld p e plans) (j + 1) (copyCtx e pl) prx.name
        prx hf hnRc]
      exact (hNR s t (slots_copy p e plans pl hpl s hs')
        (slots_copy p e plans pl hpl t ht')).1 (j + 1 + 1 + 1) n' (by omega) (by omega)
    · intro hSR hSC hSF hM hMb
      exact ⟨hRref hSC hM hMb, fun n hn => hndF hSF hM hMb n (by omega)⟩
  | true =>
    have hmode : modeOf ev neg = .angle := by simp [modeOf, hm]
    simp only [hm, ↓reduceIte] at htw
    have hsN : (Term.un .not (unchOf ((copyCtx e pl).states.map
        (fun d => flatName pl.inst.name d.name)))).s1 (okF [flatOf true {} p e plans]) [] =
        true := by
      simp only [Term.s1]
      exact hsUx
    have e1 : (Term.bin .and (.un .not (unchOf ((copyCtx e pl).states.map
        (fun d => flatName pl.inst.name d.name))))
        (.ref [] (flatName pl.inst.name prx.name) false)).depth =
        (unchOf ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name))).depth +
          2 := by
      simp only [Term.depth]
      omega
    have eN : (Term.un Op1.not (unchOf ((copyCtx e pl).states.map
        (fun d => flatName pl.inst.name d.name)))).depth =
        (unchOf ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name))).depth +
          1 := rfl
    have hnmF : ∀ j, (Term.bin .and (.un .not (unchOf ((copyCtx e pl).states.map
        (fun d => flatName pl.inst.name d.name))))
        (.ref [] (flatName pl.inst.name prx.name) false)).depth < j →
        namedT (flatWorld p e plans).proj j (flatCtx [flatOf true {} p e plans]).files []
          (.bin .and (.un .not (unchOf ((copyCtx e pl).states.map
            (fun d => flatName pl.inst.name d.name))))
            (.ref [] (flatName pl.inst.name prx.name) false)) = true := by
      intro j hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [namedT_bin, hnF i (by omega), Bool.or_true]
    refine ⟨_, htw, by omega, ?_, ?_,
      Or.inr ⟨fun j hj => hnR j (by omega), hnmF, hWne, fun j hj => hoR j (by omega), hfree⟩,
      rfl, signErr_conn _ _ _ .and (Or.inl rfl) _ _
        ((signErr_not _ _ _ _).trans (signErr_s1 _ _ _
          (static2_own (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]))
          _ [] hsUx)) rfl⟩
    · intro s t hs' ht' n n' hn' hn''
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 + 1 := ⟨n - 3, by omega⟩
      rw [hmode, hrd j, ← reading_name (refWorld p e plans) (j + 1) (copyCtx e pl) prx.name
        prx hf hnRc]
      exact (hNR s t (slots_copy p e plans pl hpl s hs')
        (slots_copy p e plans pl hpl t ht')).2 (j + 1 + 1 + 1) n' (by omega) (by omega)
    · intro hSR hSC hSF hM hMb
      refine ⟨hRref hSC hM hMb, ?_⟩
      intro n hn
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
      rw [reading_andN (flatWorld p e plans) (j + 1 + 1) (flatCtx [flatOf true {} p e plans])
        [] _ _ (hnmF deepFuel (by rw [hF]; omega))]
      simp only [RF.nd]
      exact ⟨reading_ndN hSF (j + 1) _ [] (by omega) (by rw [hTF]; omega) hsN,
        hndF hSF hM hMb (j + 1) (by omega)⟩

/-- THE READING OF A WALKED FORMULA OF THE OWNER THAT READS STEP INVARIANTS OF ITS INSTANCES
(`tw_ownerN`), for a formula of `Term.s2o` of the entry: a formula of `Term.s2a` (a term of
the wider stage of the entry and tests `a.go` of actions of plain instances; the walk keeps it,
`tw_owner`; `tw_ownerA`), a read `a.P` of a step invariant of a plain instance, and `!`, `&&`,
`||`, `=>` over them (so `a.go` beside `a.P` in one property: case D). The walk of the owner runs after the
rename of the owner and gives a term `T`, at most `D` and two levels deeper (`D` bounds the
count of the states of an instance); on each step between states of the model the reading of
the reference at the place `(ev, neg)` agrees with the reading of `T` in the flat module
(`RdO`); in safe contexts the two readings do not end at the depth bound (`NdPO`); and the
formula is a term of the wider stage, or the two sides read a step invariant by name
(`NamedO`). The leaf `a.P` is the declaration of `P` in the copy `a` (`owner_reading`), and
`name_rd` of the copy gives the two places. -/
theorem tw_ownerN {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (N M D : Nat) (hD : ∀ pl, pl ∈ plans → pl.file.states.length ≤ D)
    (w w' : World) (fs : List File) (c : Ctx) (π : Pass) (W : TW)
    (ew : w = refWorld p e plans) (ew' : w' = flatWorld p e plans)
    (efs : fs = [flatOf true {} p e plans]) (ec : c = entryCtxOf e)
    (eπ : π = entryPass e plans) (eW : W = entryW plans e) :
    ∀ (tm : Term) (ev neg : Bool) (k : Nat) (inside : List String),
      (∀ z, z ∈ tm.binders → π.B z) → tm.s2o e plans c π.oki = true → tm.depth < k →
      tm.depth + D + 2 < 100000 →
      ∃ T, tw W k inside [] ev neg (tm.fl π.r []) = .ok T ∧
        T.depth ≤ tm.depth + D + 2 ∧
        RdO w w' fs c (InvS1 e plans) tm ev neg T ∧
        NdPO e plans w w' fs c π.oki N M D tm T ∧
        (tm.s2a e plans c π.oki = true ∨ NamedO w w' fs c W tm (tm.fl π.r []) T) ∧
        SgO w w' fs c tm T := by
  have hF : deepFuel = 100000 := rfl
  have hTF : termFuel = 100000 := rfl
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨hfN, heN⟩, _⟩, _⟩, hiN⟩ := hn'
  have hk0 : Known e plans (entryCtxOf e) (entryPass e plans) := Or.inl ⟨rfl, rfl⟩
  have hA := flatten_copyA hplan hn hS (plan_closed hplan) _ _ hk0
  have hr0 := known_ren hk0
  have hbase : ∀ (tm : Term) (ev neg : Bool) (k : Nat) (inside : List String),
      (∀ z, z ∈ tm.binders → π.B z) → tm.s2a e plans c π.oki = true → tm.depth < k →
      tm.depth + D + 2 < 100000 →
      ∃ T, tw W k inside [] ev neg (tm.fl π.r []) = .ok T ∧
        T.depth ≤ tm.depth + D + 2 ∧
        RdO w w' fs c (InvS1 e plans) tm ev neg T ∧
        NdPO e plans w w' fs c π.oki N M D tm T ∧
        (tm.s2a e plans c π.oki = true ∨ NamedO w w' fs c W tm (tm.fl π.r []) T) ∧
        SgO w w' fs c tm T := by
    intro tm ev neg k inside hb hs hd hdd
    obtain ⟨hsF, hAg, _, hndR, hsgR⟩ :=
      tw_ownerA hplan hn hS N w w' fs c π ew ew' efs ec eπ tm hb hs
    subst ew
    subst ew'
    subst efs
    subst ec
    subst eπ
    subst eW
    have hdT : (tm.fl (entryPass e plans).r []).depth = tm.depth := depth_fl _ hr0 tm []
    refine ⟨tm.fl (entryPass e plans).r [], ?_, ?_, ?_, ?_, Or.inl hs, hsgR,
      signErr_s1 _ _ _ (static2_own (flatWorld p e plans).proj
        (flatCtx [flatOf true {} p e plans])) _ [] hsF⟩
    · exact tw_owner (entryW plans e) rfl _ (entryW_okA hfN) _ k inside [] ev neg hsF
        (by rw [hdT]; exact hd)
    · rw [hdT]
      omega
    · intro s t _ _ n n' _ _
      exact hAg s t n n' _
    · intro hSR hSC hSF _ _
      exact ⟨fun n hn => hndR hSR hSC n (by omega) (by rw [hTF]; omega),
        fun n hn => reading_ndN hSF n _ [] (by rw [hdT]; omega) (by rw [hdT, hTF]; omega) hsF⟩
  intro tm
  induction tm with
  | ref path x primed =>
    intro ev neg k inside hb hw hd hdd
    by_cases hB : (Term.ref path x primed).s2a e plans c π.oki = true
    · exact hbase _ ev neg k inside hb hB hd hdd
    · have hw' : ((Term.ref path x primed).s2a e plans c π.oki ||
          (!primed && invO e plans path x)) = true := hw
      have hw2 : (!primed && invO e plans path x) = true := by
        rcases (Bool.or_eq_true _ _).mp hw' with h | h
        · exact absurd h hB
        · exact h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw2
      obtain ⟨hprm, hio⟩ := hw2
      subst hprm
      obtain ⟨pl, hpl, hpth, hinv⟩ := invO_parts hio
      subst hpth
      subst ew
      subst ew'
      subst efs
      subst ec
      subst eπ
      subst eW
      rcases (Bool.or_eq_true _ _).mp hinv with hinv1 | hinv2
      · obtain ⟨pr, hf, hk, hs, hp⟩ := invS_parts hinv1
        have hkc : Known e plans (copyCtx e pl) (instPass pl) := Or.inr ⟨pl, hpl, rfl, rfl⟩
        have hA' := flatten_copyA hplan hn hS (plan_closed hplan) _ _ hkc
        have hc' := hA'.base
        have hr' := known_ren hkc
        obtain ⟨hdes, hplN, hins⟩ := plan_facts hplan hn hS pl hpl
        obtain ⟨i0, hi0, hpo⟩ := mapM_mem (planOne p) e.insts plans (plan_mapM hplan) pl hpl
        have hpo1 := (planOne_ok hpo).1
        have hfi : findDecl [e] pl.inst.name = .inst pl.inst :=
          find_of_mem e pl.inst.name (.inst pl.inst) heN (kinds_inst e pl.inst (hpo1 ▸ hi0))
        obtain ⟨hprm', hname⟩ := find_prop pl.file x pr hf
        subst hname
        have hNm := names_copy (p := p) hplan hn hS pl hpl
        obtain ⟨hbb, pr', hf', hk', hpr'⟩ := hNm.flat pr.name pr hf hk
          (by simp only [show invS (copyCtx e pl) (instPass pl).oki pr.name = true from hinv1,
            Bool.true_or])
        have hcs : (copyCtx e pl).states = pl.file.states := by
          simp [Ctx.states, copyCtx, Ctx.files]
        have hci : (copyCtx e pl).insts = [] := by simp [Ctx.insts, copyCtx, Ctx.files, hins]
        have hcne : (copyCtx e pl).states ≠ [] := by
          rw [hcs]
          exact planOne_states hpo
        have hstates : ∀ d, d ∈ (copyCtx e pl).states → okS (copyCtx e pl) [] d.name = true :=
          fun d hd => by
            have hd' : d ∈ pl.file.states := hcs ▸ hd
            have hfd : (copyCtx e pl).find d.name = .state d :=
              find_of_mem pl.file d.name (.state d) hplN (kinds_state pl.file d hd')
            simp [okS, hfd]
        have hds : pr.name ∈ pl.file.declNames := prop_declName pl.file pr hprm'
        have hflR := owner_ren e plans hiN pl hpl pr.name hds false
        obtain ⟨hWne, hWnm, htwN⟩ := owner_walk (e := e) hn pl hpl pr hprm' hk
          (stepNames_copy hplan hn hS pl hpl pr hprm' hk hs hp)
        have hstc := owner_lookup p e pl hfi (plan_closed hplan pl hpl) pr.name
        have hl : lookupStatic (refWorld p e plans).proj (entryCtxOf e).files
            [⟨pl.inst.name, none⟩] pr.name = .prop pr := hstc.1.trans hf
        have hprimR : primT (refWorld p e plans).proj (copyCtx e pl).files [] pr.body = true := by
          rw [primT_xp _ _ _ (xpath_copy hc') pr.body [] hs, hp]
        have hnR := owner_namedT (refWorld p e plans).proj (entryCtxOf e).files pl.inst.name
          pr.name pr [pl.file] hl hk hstc.2 hprimR
        have hoR := owner_ownerT (refWorld p e plans).proj (entryCtxOf e).files pl.inst.name
          pr.name pr [pl.file] pl.inst hl hk hstc.2 hfi hprimR
        have hfree : (freeNames [] (Term.ref ([] : Path) (flatName pl.inst.name pr.name) false)).any
            (entryW plans e).names.contains = true := by
          show ([flatName pl.inst.name pr.name].any (entryW plans e).names.contains) = true
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          exact hWnm
        have hrd : ∀ j, reading (refWorld p e plans) (j + 1 + 1 + 1) (entryCtxOf e) []
            (.ref [⟨pl.inst.name, none⟩] pr.name false) =
            declared (refWorld p e plans) (j + 1 + 1) (copyCtx e pl) pr :=
          fun j => owner_reading _ _ _ pl.inst.name pr.name pr [pl.file] j hl hk hstc.2 hprimR
            (hdes j)
        have hnil : ∀ z, z ∈ keys ([] : Scope) → (instPass pl).B z :=
          fun z hz => by simp [keys] at hz
        have ht : ((pr.body.bp (instPass pl).β []).fl (instPass pl).r []).s1
            (okF [flatOf true {} p e plans]) [] = true ∧
            ((pr.body.bp (instPass pl).β []).fl (instPass pl).r []).stepC
              (flatCtx [flatOf true {} p e plans]) [] = pr.body.stepC (copyCtx e pl) [] :=
          tr_x hA' pr.body [] hnil hbb hs
        have hsU0 : (unchOf ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name))).s1
            (okS (flatCtx [flatOf true {} p e plans])) [] = true :=
          unch_s1 _ _ (fun y hy => by
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
            obtain ⟨d', hd', hdk⟩ := hc'.stateq d.name (hstates d hd)
            have hd2 : findDecl [flatOf true {} p e plans] (flatName pl.inst.name d.name) =
                .state d' := hd'
            simp [okS, Ctx.find, flatCtx, Ctx.files, hd2])
        have hsUx : (unchOf ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name))).s1
            (okF [flatOf true {} p e plans]) [] = true := s1_wideX (s1_wide hsU0)
        have hUd : (unchOf ((copyCtx e pl).states.map
            (fun d => flatName pl.inst.name d.name))).depth ≤ D := by
          have h := unch_depth ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name))
          rw [List.length_map] at h
          have hlen : (copyCtx e pl).states.length = pl.file.states.length := by rw [hcs]
          exact Nat.le_trans h (by rw [hlen]; exact hD pl hpl)
        have hUe : unchOf (pl.file.states.map (fun d => flatName pl.inst.name d.name)) =
            unchOf ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name)) := by
          rw [hcs]
        have hprimF : primT (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files []
            pr'.body = true := by
          have h := primT_x (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
            (okF [flatOf true {} p e plans]) (fun _ _ h => okX_nil h) _ [] ht.1
          rw [ht.2, hp] at h
          rw [hpr']
          simp only [primT, h, Bool.or_true]
        have hnF := namedT_inv (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
          (flatName pl.inst.name pr.name) pr' hf' hk' hprimF
        have e0 : (Term.ref ([⟨pl.inst.name, none⟩] : Path) pr.name false).depth = 0 := rfl
        have e0' : (Term.ref ([] : Path) (flatName pl.inst.name pr.name) false).depth = 0 := rfl
        have hdB' : ((pr.body.bp (instPass pl).β []).fl (instPass pl).r []).depth =
            pr.body.depth := by
          rw [depth_fl _ hr', depth_bp]
        have hsP' : pr'.body.s1 (okF [flatOf true {} p e plans]) [] = true := by
          rw [hpr']
          simp only [Term.s1, hsUx, ht.1, Bool.and_self]
        have hNR := name_rd hA' pl.inst.name rfl hci hcne hstates pr.name pr pr' hf hk hbb hs hp
          hf' hk' hpr'
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have htw := htwN k inside ev neg
        rw [hUe] at htw
        have hRref : ∀ (hSC : ∀ pl, pl ∈ plans →
              SafeN (refWorld p e plans) (copyCtx e pl) (okX (copyCtx e pl) (fun _ _ => false)) N)
            (hM : ∀ pl, pl ∈ plans → ∀ x pr, (copyCtx e pl).find x = .prop pr →
              pr.kind = .invariant → pr.body.depth + 3 ≤ M) (_ : M + D + 2 < 100000) (n : Nat),
            (Term.ref ([⟨pl.inst.name, none⟩] : Path) pr.name false).depth + N + M + 2 ≤ n →
            (reading (refWorld p e plans) (n + 1) (entryCtxOf e) []
              (.ref [⟨pl.inst.name, none⟩] pr.name false)).nd := by
          intro hSC hM hMb n hn
          have hMx : pr.body.depth ≤ M := by have := hM pl hpl pr.name pr hf hk; omega
          obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
          rw [hrd j]
          exact declared_ndN (hSC pl hpl) pr (j + 1) (by omega) (by rw [hTF]; omega) hs
        rw [hflR]
        cases hm : (ev != neg) with
        | false =>
          have hmode : modeOf ev neg = .framed := by simp [modeOf, hm]
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at htw
          refine ⟨.ref [] (flatName pl.inst.name pr.name) false, htw, Nat.zero_le _, ?_, ?_,
            Or.inr ⟨fun j hj => hnR j (by omega), fun j hj => hnF j (by omega), hWne,
              fun j hj => hoR j (by omega), hfree⟩, rfl, rfl⟩
          · intro s t hs' ht' n n' hn' hn''
            obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 + 1 := ⟨n - 3, by omega⟩
            rw [hmode, hrd j, ← reading_inv (refWorld p e plans) (j + 1) (copyCtx e pl) pr.name pr
              hf hk hprimR]
            exact (hNR s t (slots_copy p e plans pl hpl s hs')
              (slots_copy p e plans pl hpl t ht')).1 (j + 1 + 1 + 1) n' (by omega) (by omega)
          · intro _ hSC hSF hM hMb
            have hMx : pr.body.depth ≤ M := by have := hM pl hpl pr.name pr hf hk; omega
            have hdP' : pr'.body.depth ≤ D + M + 1 := by
              rw [hpr']
              simp only [Term.depth]
              omega
            refine ⟨hRref hSC hM hMb, ?_⟩
            intro n hn
            obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
            rw [reading_inv (flatWorld p e plans) j (flatCtx [flatOf true {} p e plans])
              (flatName pl.inst.name pr.name) pr' hf' hk' hprimF]
            exact declared_ndN hSF pr' j (by omega) (by rw [hTF]; omega) hsP'
        | true =>
          have hmode : modeOf ev neg = .angle := by simp [modeOf, hm]
          simp only [hm, ↓reduceIte] at htw
          have e1 : (Term.bin .and (.un .not (unchOf ((copyCtx e pl).states.map
              (fun d => flatName pl.inst.name d.name))))
              (.ref [] (flatName pl.inst.name pr.name) false)).depth =
              (unchOf ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name))).depth +
                2 := by
            simp only [Term.depth]
            omega
          have hsN : (Term.un .not (unchOf ((copyCtx e pl).states.map
              (fun d => flatName pl.inst.name d.name)))).s1 (okF [flatOf true {} p e plans]) [] =
              true := by
            simp only [Term.s1]
            exact hsUx
          have eN : (Term.un Op1.not (unchOf ((copyCtx e pl).states.map
              (fun d => flatName pl.inst.name d.name)))).depth =
              (unchOf ((copyCtx e pl).states.map (fun d => flatName pl.inst.name d.name))).depth +
                1 := rfl
          have hnmF : ∀ j, (Term.bin .and (.un .not (unchOf ((copyCtx e pl).states.map
              (fun d => flatName pl.inst.name d.name))))
              (.ref [] (flatName pl.inst.name pr.name) false)).depth < j →
              namedT (flatWorld p e plans).proj j (flatCtx [flatOf true {} p e plans]).files []
                (.bin .and (.un .not (unchOf ((copyCtx e pl).states.map
                  (fun d => flatName pl.inst.name d.name))))
                  (.ref [] (flatName pl.inst.name pr.name) false)) = true := by
            intro j hj
            obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            rw [namedT_bin, hnF i (by omega), Bool.or_true]
          refine ⟨_, htw, by omega, ?_, ?_,
            Or.inr ⟨fun j hj => hnR j (by omega), hnmF, hWne, fun j hj => hoR j (by omega), hfree⟩,
            rfl, signErr_conn _ _ _ .and (Or.inl rfl) _ _
              ((signErr_not _ _ _ _).trans (signErr_s1 _ _ _
                (static2_own (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]))
                _ [] hsUx)) rfl⟩
          · intro s t hs' ht' n n' hn' hn''
            obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 + 1 := ⟨n - 3, by omega⟩
            rw [hmode, hrd j, ← reading_inv (refWorld p e plans) (j + 1) (copyCtx e pl) pr.name pr
              hf hk hprimR]
            exact (hNR s t (slots_copy p e plans pl hpl s hs')
              (slots_copy p e plans pl hpl t ht')).2 (j + 1 + 1 + 1) n' (by omega) (by omega)
          · intro _ hSC hSF hM hMb
            have hMx : pr.body.depth ≤ M := by have := hM pl hpl pr.name pr hf hk; omega
            have hdP' : pr'.body.depth ≤ D + M + 1 := by
              rw [hpr']
              simp only [Term.depth]
              omega
            refine ⟨hRref hSC hM hMb, ?_⟩
            intro n hn
            obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
            rw [reading_andN (flatWorld p e plans) (j + 1 + 1) (flatCtx [flatOf true {} p e plans])
              [] _ _ (hnmF deepFuel (by rw [hF]; omega))]
            simp only [RF.nd]
            refine ⟨reading_ndN hSF (j + 1) _ [] (by omega) (by rw [hTF]; omega) hsN, ?_⟩
            rw [reading_inv (flatWorld p e plans) j (flatCtx [flatOf true {} p e plans])
              (flatName pl.inst.name pr.name) pr' hf' hk' hprimF]
            exact declared_ndN hSF pr' j (by omega) (by rw [hTF]; omega) hsP'
      · exact tw_ownerK2 hplan hn hS N M D hD pl hpl x hinv2 hinv ev neg k inside
          (Nat.lt_of_le_of_lt (Nat.zero_le _) hd)
  | un op a0 ih =>
    intro ev neg k inside hb hw hd hdd
    cases op with
    | neg => exact hbase _ ev neg k inside hb hw hd hdd
    | not =>
      by_cases hB : (Term.un .not a0).s2a e plans c π.oki = true
      · exact hbase _ ev neg k inside hb hB hd hdd
      · have hw' : ((Term.un .not a0).s2a e plans c π.oki || a0.s2o e plans c π.oki) = true := hw
        have hwa : a0.s2o e plans c π.oki = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have e1 : (Term.un Op1.not a0).depth = a0.depth + 1 := rfl
        have hba : ∀ z, z ∈ a0.binders → π.B z :=
          fun z hz => hb z (by simpa [Term.binders] using hz)
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga⟩ :=
          ih ev (!neg) k inside hba hwa (by omega) (by omega)
        have e2 : (Term.un Op1.not Ta).depth = Ta.depth + 1 := rfl
        have hNa : NamedO w w' fs c W a0 (a0.fl π.r []) Ta := by
          rcases hna with h | h
          · exact absurd (by simp only [Term.s2a, h, Bool.or_true]) hB
          · exact h
        have hNN : NamedO w w' fs c W (Term.un .not a0) ((Term.un .not a0).fl π.r []) (Term.un .not Ta) := namedO_not a0 (a0.fl π.r []) Ta hNa
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2.1 deepFuel (by rw [hF]; omega)
        refine ⟨.un .not Ta, ?_, ?_, ?_, fun hSR hSC hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgO_not a0 Ta hga⟩
        · simp only [Term.fl, tw, hTa]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.un .not a0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) [] (.un .not Ta)).rd (modeOf ev neg) s t)
          rw [reading_notN w n c [] a0 hnR, reading_notN w' n' (flatCtx fs) [] _ hnF]
          simp only [RF.rd]
          have h := hAa s t hss hst n n' (by omega) (by omega)
          rw [modeOf_not] at h
          exact Agree.bind h (fun _ => Agree.rfl)
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_notN w (n + 1) c [] a0 hnR]
          simp only [RF.nd]
          exact (hDa hSR hSC hSF hM hMb).1 n (by omega)
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_notN w' (n + 1) (flatCtx fs) [] _ hnF]
          simp only [RF.nd]
          exact (hDa hSR hSC hSF hM hMb).2 n (by omega)
  | bin op a0 b0 iha ihb =>
    intro ev neg k inside hb hw hd hdd
    have hba : ∀ z, z ∈ a0.binders → π.B z :=
      fun z hz => hb z (by simp [Term.binders, hz])
    have hbb : ∀ z, z ∈ b0.binders → π.B z :=
      fun z hz => hb z (by simp [Term.binders, hz])
    have e1 : (Term.bin op a0 b0).depth = max a0.depth b0.depth + 1 := rfl
    by_cases hB : (Term.bin op a0 b0).s2a e plans c π.oki = true
    · exact hbase _ ev neg k inside hb hB hd hdd
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      cases op with
      | and =>
        have hw' : ((Term.bin .and a0 b0).s2a e plans c π.oki ||
            (a0.s2o e plans c π.oki && b0.s2o e plans c π.oki)) = true := hw
        have hw2 : (a0.s2o e plans c π.oki && b0.s2o e plans c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        simp only [Bool.and_eq_true] at hw2
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga⟩ :=
          iha ev neg k inside hba hw2.1 (by omega) (by omega)
        obtain ⟨Tb, hTb, hdb, hAb, hDb, hnb, hgb⟩ :=
          ihb ev neg k inside hbb hw2.2 (by omega) (by omega)
        have e2 : (Term.bin Op2.and Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
        have hNN : NamedO w w' fs c W (Term.bin .and a0 b0) ((Term.bin .and a0 b0).fl π.r []) (Term.bin .and Ta Tb) := by
          refine namedO_bin .and a0 b0 (a0.fl π.r []) (b0.fl π.r []) Ta Tb ?_
          rcases hna with h1 | h1
          · rcases hnb with h2 | h2
            · exfalso
              apply hB
              simp only [Term.s2a, h1, h2, Bool.and_self, Bool.or_true]
            · exact Or.inr h2
          · exact Or.inl h1
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2.1 deepFuel (by rw [hF]; omega)
        refine ⟨.bin .and Ta Tb, ?_, ?_, ?_, fun hSR hSC hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgO_bin .and (Or.inl rfl) a0 b0 Ta Tb hga hgb⟩
        · simp only [Term.fl, tw, hTa, hTb]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.bin .and a0 b0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) [] (.bin .and Ta Tb)).rd (modeOf ev neg) s t)
          rw [reading_andN w n c [] a0 b0 hnR, reading_andN w' n' (flatCtx fs) [] _ _ hnF]
          simp only [RF.rd]
          exact Agree.bind (hAa s t hss hst n n' (by omega) (by omega))
            (fun x => AgreeR.cond x (hAb s t hss hst n n' (by omega) (by omega)) Agree.rfl)
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_andN w (n + 1) c [] a0 b0 hnR]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).1 n (by omega),
            (hDb hSR hSC hSF hM hMb).1 n (by omega)⟩
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_andN w' (n + 1) (flatCtx fs) [] _ _ hnF]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).2 n (by omega),
            (hDb hSR hSC hSF hM hMb).2 n (by omega)⟩
      | or =>
        have hw' : ((Term.bin .or a0 b0).s2a e plans c π.oki ||
            (a0.s2o e plans c π.oki && b0.s2o e plans c π.oki)) = true := hw
        have hw2 : (a0.s2o e plans c π.oki && b0.s2o e plans c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        simp only [Bool.and_eq_true] at hw2
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga⟩ :=
          iha ev neg k inside hba hw2.1 (by omega) (by omega)
        obtain ⟨Tb, hTb, hdb, hAb, hDb, hnb, hgb⟩ :=
          ihb ev neg k inside hbb hw2.2 (by omega) (by omega)
        have e2 : (Term.bin Op2.or Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
        have hNN : NamedO w w' fs c W (Term.bin .or a0 b0) ((Term.bin .or a0 b0).fl π.r []) (Term.bin .or Ta Tb) := by
          refine namedO_bin .or a0 b0 (a0.fl π.r []) (b0.fl π.r []) Ta Tb ?_
          rcases hna with h1 | h1
          · rcases hnb with h2 | h2
            · exfalso
              apply hB
              simp only [Term.s2a, h1, h2, Bool.and_self, Bool.or_true]
            · exact Or.inr h2
          · exact Or.inl h1
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2.1 deepFuel (by rw [hF]; omega)
        refine ⟨.bin .or Ta Tb, ?_, ?_, ?_, fun hSR hSC hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgO_bin .or (Or.inr (Or.inl rfl)) a0 b0 Ta Tb hga hgb⟩
        · simp only [Term.fl, tw, hTa, hTb]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.bin .or a0 b0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) [] (.bin .or Ta Tb)).rd (modeOf ev neg) s t)
          rw [reading_orN w n c [] a0 b0 hnR, reading_orN w' n' (flatCtx fs) [] _ _ hnF]
          simp only [RF.rd]
          exact Agree.bind (hAa s t hss hst n n' (by omega) (by omega))
            (fun x => AgreeR.cond x Agree.rfl (hAb s t hss hst n n' (by omega) (by omega)))
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_orN w (n + 1) c [] a0 b0 hnR]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).1 n (by omega),
            (hDb hSR hSC hSF hM hMb).1 n (by omega)⟩
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_orN w' (n + 1) (flatCtx fs) [] _ _ hnF]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).2 n (by omega),
            (hDb hSR hSC hSF hM hMb).2 n (by omega)⟩
      | imp =>
        have hw' : ((Term.bin .imp a0 b0).s2a e plans c π.oki ||
            (a0.s2o e plans c π.oki && b0.s2o e plans c π.oki)) = true := hw
        have hw2 : (a0.s2o e plans c π.oki && b0.s2o e plans c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        simp only [Bool.and_eq_true] at hw2
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga⟩ :=
          iha ev (!neg) k inside hba hw2.1 (by omega) (by omega)
        obtain ⟨Tb, hTb, hdb, hAb, hDb, hnb, hgb⟩ :=
          ihb ev neg k inside hbb hw2.2 (by omega) (by omega)
        have e2 : (Term.bin Op2.imp Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
        have hNN : NamedO w w' fs c W (Term.bin .imp a0 b0) ((Term.bin .imp a0 b0).fl π.r []) (Term.bin .imp Ta Tb) := by
          refine namedO_bin .imp a0 b0 (a0.fl π.r []) (b0.fl π.r []) Ta Tb ?_
          rcases hna with h1 | h1
          · rcases hnb with h2 | h2
            · exfalso
              apply hB
              simp only [Term.s2a, h1, h2, Bool.and_self, Bool.or_true]
            · exact Or.inr h2
          · exact Or.inl h1
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2.1 deepFuel (by rw [hF]; omega)
        refine ⟨.bin .imp Ta Tb, ?_, ?_, ?_, fun hSR hSC hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgO_bin .imp (Or.inr (Or.inr rfl)) a0 b0 Ta Tb hga hgb⟩
        · simp only [Term.fl, tw, hTa, hTb]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.bin .imp a0 b0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) [] (.bin .imp Ta Tb)).rd (modeOf ev neg) s t)
          rw [reading_impN w n c [] a0 b0 hnR, reading_impN w' n' (flatCtx fs) [] _ _ hnF]
          simp only [RF.rd]
          have h := hAa s t hss hst n n' (by omega) (by omega)
          rw [modeOf_not] at h
          exact Agree.bind (Agree.bind h (fun _ => Agree.rfl))
            (fun x => AgreeR.cond x Agree.rfl (hAb s t hss hst n n' (by omega) (by omega)))
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_impN w (n + 1) c [] a0 b0 hnR]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).1 n (by omega),
            (hDb hSR hSC hSF hM hMb).1 n (by omega)⟩
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_impN w' (n + 1) (flatCtx fs) [] _ _ hnF]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).2 n (by omega),
            (hDb hSR hSC hSF hM hMb).2 n (by omega)⟩
      | _ => exact absurd hw hB
  | _ =>
    intro ev neg k inside hb hw hd hdd
    exact hbase _ ev neg k inside hb hw hd hdd

/-! ## A formula of the owner read by its name (K3, K4)

An invariant `q` of the owner whose body reads a step invariant of an instance (`q { a.up }`,
`qm { a.up && x' != x }`) is a name for a formula over reads. The reference reads the name as `declared`: framed "the owner is
unchanged, or the body with each read framed"; angle the reading of the body at the place of
the name (`formulaT`). The walk of the owner has the body of `q` in its table (`formRound`):
at an angle place it walks the body in the place of the name; at a framed place it leaves the
name, and the flat module declares `q` with the body walked as under `always` (`twInv`). -/

/-- A NAME OF A FORMULA OF THE OWNER: an invariant of the entry whose body is a formula of
`Term.s2o` and no term of the wider stage, so it reads a step invariant of an instance
directly (kinds K3 and K4, with no chain of names). -/
def formO (e : File) (plans : List Plan) (x : String) : Bool :=
  match (entryCtxOf e).find x with
  | .prop q =>
    (match q.kind with
      | .invariant =>
        q.body.s2o e plans (entryCtxOf e) (entryOki plans) &&
          !q.body.s2a e plans (entryCtxOf e) (entryOki plans)
      | _ => false)
  | _ => false

/-- What `formO` says. -/
theorem formO_parts {e : File} {plans : List Plan} {x : String} (h : formO e plans x = true) :
    ∃ q, (entryCtxOf e).find x = .prop q ∧ q.kind = .invariant ∧
      q.body.s2o e plans (entryCtxOf e) (entryOki plans) = true ∧
      q.body.s2a e plans (entryCtxOf e) (entryOki plans) = false := by
  cases hf : (entryCtxOf e).find x with
  | prop q =>
    cases hk : q.kind with
    | invariant =>
      simp only [formO, hf, hk, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨q, rfl, hk, h.1, h.2⟩
    | _ => simp [formO, hf, hk] at h
  | _ => simp [formO, hf] at h

/-- The body of an ALIAS: the name of a formula of the owner (`formO`), with no path and no
prime. -/
def aliasBody (e : File) (plans : List Plan) : Term → Bool
  | .ref path y primed => path.isEmpty && !primed && formO e plans y
  | _ => false

/-- AN ALIAS OF A FORMULA OF THE OWNER: an invariant of the entry whose body is exactly the name
of a formula of the owner (`invariant r { q }` with `invariant q { a.up }`): the first link of a
chain of names. -/
def aliasO (e : File) (plans : List Plan) (x : String) : Bool :=
  match (entryCtxOf e).find x with
  | .prop r =>
    (match r.kind with
      | .invariant => aliasBody e plans r.body
      | _ => false)
  | _ => false

/-- What `aliasO` says. -/
theorem aliasO_parts {e : File} {plans : List Plan} {x : String} (h : aliasO e plans x = true) :
    ∃ r y, (entryCtxOf e).find x = .prop r ∧ r.kind = .invariant ∧ r.body = .ref [] y false ∧
      formO e plans y = true := by
  cases hf : (entryCtxOf e).find x with
  | prop r =>
    cases hk : r.kind with
    | invariant =>
      cases hb : r.body with
      | ref path y primed =>
        simp only [aliasO, hf, hk, hb, aliasBody, Bool.and_eq_true, List.isEmpty_iff,
          Bool.not_eq_true'] at h
        obtain ⟨⟨hp, hpr⟩, hfo⟩ := h
        subst hp
        subst hpr
        exact ⟨r, y, rfl, hk, hb, hfo⟩
      | _ => simp [aliasO, hf, hk, hb, aliasBody] at h
    | _ => simp [aliasO, hf, hk] at h
  | _ => simp [aliasO, hf] at h

/-- An alias is no formula of the owner: its body, a name with no path, is a term of the wider
stage or no formula of `Term.s2o`. -/
theorem alias_not_formO {e : File} {plans : List Plan} {x : String}
    (h : aliasO e plans x = true) : formO e plans x = false := by
  obtain ⟨r, y, hf, hk, hb, _⟩ := aliasO_parts h
  have hs : (Term.ref [] y false).s2o e plans (entryCtxOf e) (entryOki plans) =
      (Term.ref [] y false).s2a e plans (entryCtxOf e) (entryOki plans) := by
    simp [Term.s2o, invO]
  simp only [formO, hf, hk, hb, hs]
  cases (Term.ref [] y false).s2a e plans (entryCtxOf e) (entryOki plans) <;> rfl

/-- A SIDE OF `==`, `!=`, `<=>` OF THE OWNER (the reading of both signs): a Boolean literal, or a
formula that is no formula of `Term.s2a` (it reads a step invariant of an instance or a formula
of the owner by name). -/
def Term.sideO (e : File) (plans : List Plan) (c : Ctx) (oki : Path → String → Bool)
    (a : Term) : Bool :=
  a.isBoolLit || !(a.s2a e plans c oki)

/-- A FORMULA OF THE OWNER THAT MAY READ A FORMULA BY ITS NAME: a formula of `Term.s2o`, or the
name of a formula of the owner (`formO`) or of an alias of one (`aliasO`), or `!`, `&&`, `||`,
`=>` over such formulas, or `==`, `!=`, `<=>` over two such formulas that are sides of the owner
(`Term.sideO`) and not both formulas of `Term.s2a` (since the nineteenth part). -/
def Term.s2f (e : File) (plans : List Plan) (c : Ctx) (oki : Path → String → Bool) : Term → Bool
  | .bin .eq a b => (Term.bin .eq a b).s2o e plans c oki ||
    (a.s2f e plans c oki && b.s2f e plans c oki && a.sideO e plans c oki &&
      b.sideO e plans c oki && !(a.s2a e plans c oki && b.s2a e plans c oki))
  | .bin .ne a b => (Term.bin .ne a b).s2o e plans c oki ||
    (a.s2f e plans c oki && b.s2f e plans c oki && a.sideO e plans c oki &&
      b.sideO e plans c oki && !(a.s2a e plans c oki && b.s2a e plans c oki))
  | .bin .iff a b => (Term.bin .iff a b).s2o e plans c oki ||
    (a.s2f e plans c oki && b.s2f e plans c oki && a.sideO e plans c oki &&
      b.sideO e plans c oki && !(a.s2a e plans c oki && b.s2a e plans c oki))
  | .un .not a => (Term.un .not a).s2o e plans c oki || a.s2f e plans c oki
  | .bin .and a b =>
    (Term.bin .and a b).s2o e plans c oki || (a.s2f e plans c oki && b.s2f e plans c oki)
  | .bin .or a b =>
    (Term.bin .or a b).s2o e plans c oki || (a.s2f e plans c oki && b.s2f e plans c oki)
  | .bin .imp a b =>
    (Term.bin .imp a b).s2o e plans c oki || (a.s2f e plans c oki && b.s2f e plans c oki)
  | .ref path x primed =>
    (Term.ref path x primed).s2o e plans c oki ||
      (path.isEmpty && !primed && (formO e plans x || aliasO e plans x))
  | tm => tm.s2o e plans c oki

/-! ### The table of the formulas -/

/-- A round of the formulas keeps each entry that the table has. -/
theorem formRound_keep (names : List String) : ∀ (props : List Property)
    (acc : List (String × Term)) (k : String) (v : Term),
    acc.lookup k = some v → (formRound names props acc).lookup k = some v := by
  intro props
  induction props with
  | nil => intro acc k v h; exact h
  | cons q qs ih =>
    intro acc k v h
    show (formRound names qs (if q.kind == .invariant && (acc.lookup q.name).isNone &&
        (freeNames [] q.body).any (fun x => names.contains x || (acc.lookup x).isSome)
      then acc ++ [(q.name, q.body)] else acc)).lookup k = some v
    refine ih _ k v ?_
    split
    · rw [List.lookup_append, h]
      rfl
    · exact h

/-- A ROUND OF THE FORMULAS ADDS AN INVARIANT THAT READS A FRAMED STEP INVARIANT OF AN INSTANCE
BY ITS NAME, with its body: the names of the properties are distinct, so no entry before it has
its name. -/
theorem formRound_adds (names : List String) (q : Property) (hk : q.kind = .invariant)
    (hany : (freeNames [] q.body).any (fun x => names.contains x) = true) :
    ∀ (props : List Property) (acc : List (String × Term)), (props.map (·.name)).Nodup →
      q ∈ props → acc.lookup q.name = none →
      (formRound names props acc).lookup q.name = some q.body := by
  intro props
  induction props with
  | nil => intro acc _ h; simp at h
  | cons p ps ih =>
    intro acc hnd hq hacc
    simp only [List.map_cons, List.nodup_cons] at hnd
    show (formRound names ps (if p.kind == .invariant && (acc.lookup p.name).isNone &&
        (freeNames [] p.body).any (fun x => names.contains x || (acc.lookup x).isSome)
      then acc ++ [(p.name, p.body)] else acc)).lookup q.name = some q.body
    rcases List.mem_cons.mp hq with h1 | h1
    · subst h1
      have h2 : (freeNames [] q.body).any
          (fun x => names.contains x || (acc.lookup x).isSome) = true := by
        obtain ⟨x, hx, hx2⟩ := List.any_eq_true.mp hany
        exact List.any_eq_true.mpr ⟨x, hx, by rw [hx2]; rfl⟩
      have hc : (q.kind == .invariant && (acc.lookup q.name).isNone &&
          (freeNames [] q.body).any
            (fun x => names.contains x || (acc.lookup x).isSome)) = true := by
        rw [hk, hacc, h2]
        rfl
      rw [if_pos hc]
      refine formRound_keep names ps _ q.name q.body ?_
      rw [List.lookup_append, hacc]
      simp
    · have hne : p.name ≠ q.name :=
        fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨q, h1, rfl⟩)
      refine ih _ hnd.2 h1 ?_
      split
      · rw [List.lookup_append, hacc]
        have hb : (q.name == p.name) = false := by simpa using (Ne.symm hne)
        simp [List.lookup, hb]
      · exact hacc

/-- The rounds of the formulas keep each entry that the table has. -/
theorem formIter_keep (names : List String) (props : List Property) (k : String) (v : Term) :
    ∀ (n : Nat) (acc : List (String × Term)), acc.lookup k = some v →
      (iter (formRound names props) n acc).lookup k = some v
  | 0, _, h => h
  | n + 1, acc, h =>
    formIter_keep names props k v n _ (formRound_keep names props acc k v h)

/-- THE TABLE OF THE WALK OF THE OWNER HAS THE BODY OF A FORMULA under its name: an invariant
of the entry whose body after the rename reads a framed step invariant of an instance by its
name. -/
theorem owner_table {p : Project} {e : File} {plans : List Plan}
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (prq : Property)
    (hprq : prq ∈ e.props) (hkq : prq.kind = .invariant)
    (hany : (freeNames [] (entryPropS plans prq).body).any
      (entryW plans e).names.contains = true) :
    (entryW plans e).formulas.lookup prq.name = some (entryPropS plans prq).body := by
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨_, heN⟩, _⟩, _⟩, _⟩ := hn'
  have hPNe : (e.props.map (·.name)).Nodup :=
    nodup_right _ _ (nodup_left _ _ (nodup_left _ _ heN))
  have hnd : ((e.props.map (entryPropS plans)).map (·.name)).Nodup := by
    rw [List.map_map]
    exact hPNe
  have hkq' : (entryPropS plans prq).kind = .invariant := hkq
  have h1 := formRound_adds (entryW plans e).names (entryPropS plans prq) hkq' hany
    (e.props.map (entryPropS plans)) [] hnd (List.mem_map.mpr ⟨prq, hprq, rfl⟩) rfl
  exact formIter_keep (entryW plans e).names (e.props.map (entryPropS plans)) _ _
    (e.props.map (entryPropS plans)).length _ h1

/-- Each entry of a round of the formulas satisfies `Q` when each property of the list (with
its body) and each entry before does. -/
theorem formRound_vals (names : List String) (Q : String × Term → Prop) :
    ∀ (props : List Property) (acc : List (String × Term)),
      (∀ q, q ∈ props → Q (q.name, q.body)) → (∀ kv, kv ∈ acc → Q kv) →
      ∀ kv, kv ∈ formRound names props acc → Q kv := by
  intro props
  induction props with
  | nil => intro acc _ ha kv h; exact ha kv h
  | cons q qs ih =>
    intro acc hp ha kv h
    have h' : kv ∈ formRound names qs
        (if q.kind == .invariant && (acc.lookup q.name).isNone &&
            (freeNames [] q.body).any (fun x => names.contains x || (acc.lookup x).isSome)
          then acc ++ [(q.name, q.body)] else acc) := h
    refine ih _ (fun q' hq' => hp q' (List.mem_cons_of_mem _ hq')) ?_ kv h'
    intro kv2 hkv2
    split at hkv2
    · rcases List.mem_append.mp hkv2 with h1 | h1
      · exact ha kv2 h1
      · have e1 : kv2 = (q.name, q.body) := by simpa using h1
        subst e1
        exact hp q (by simp)
    · exact ha kv2 hkv2

/-- A ROUND OF THE FORMULAS ADDS AN INVARIANT WHOSE BODY READS BY NAME A FORMULA THAT THE TABLE
HAS ALREADY (the second link of a chain), with its body. -/
theorem formRound_addsY (names : List String) (q : Property) (hk : q.kind = .invariant)
    (y : String) (hy : y ∈ freeNames [] q.body) :
    ∀ (props : List Property) (acc : List (String × Term)), (props.map (·.name)).Nodup →
      q ∈ props → acc.lookup q.name = none → (acc.lookup y).isSome = true →
      (formRound names props acc).lookup q.name = some q.body := by
  intro props
  induction props with
  | nil => intro acc _ h; simp at h
  | cons p ps ih =>
    intro acc hnd hq hacc hay
    simp only [List.map_cons, List.nodup_cons] at hnd
    show (formRound names ps (if p.kind == .invariant && (acc.lookup p.name).isNone &&
        (freeNames [] p.body).any (fun x => names.contains x || (acc.lookup x).isSome)
      then acc ++ [(p.name, p.body)] else acc)).lookup q.name = some q.body
    rcases List.mem_cons.mp hq with h1 | h1
    · subst h1
      have h2 : (freeNames [] q.body).any
          (fun x => names.contains x || (acc.lookup x).isSome) = true :=
        List.any_eq_true.mpr ⟨y, hy, by rw [hay, Bool.or_true]⟩
      have hc : (q.kind == .invariant && (acc.lookup q.name).isNone &&
          (freeNames [] q.body).any
            (fun x => names.contains x || (acc.lookup x).isSome)) = true := by
        rw [hk, hacc, h2]
        rfl
      rw [if_pos hc]
      refine formRound_keep names ps _ q.name q.body ?_
      rw [List.lookup_append, hacc]
      simp
    · have hne : p.name ≠ q.name :=
        fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨q, h1, rfl⟩)
      refine ih _ hnd.2 h1 ?_ ?_
      · split
        · rw [List.lookup_append, hacc]
          have hb : (q.name == p.name) = false := by simpa using (Ne.symm hne)
          simp [List.lookup, hb]
        · exact hacc
      · split
        · rw [List.lookup_append]
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hay
          simp [hv]
        · exact hay

/-- Two members of a list with distinct images under `f` and one image are one member. -/
theorem nodup_map_eq {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).Nodup →
    ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, a, _, ha, _, _ => by simp at ha
  | x :: xs, hnd, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with ha1 | ha1 <;> rcases List.mem_cons.mp hb with hb1 | hb1
    · rw [ha1, hb1]
    · subst ha1
      exact absurd (show f a ∈ xs.map f from hab ▸ List.mem_map.mpr ⟨b, hb1, rfl⟩) hnd.1
    · subst hb1
      exact absurd (show f b ∈ xs.map f from hab.symm ▸ List.mem_map.mpr ⟨a, ha1, rfl⟩) hnd.1
    · exact nodup_map_eq f xs hnd.2 a b ha1 hb1 hab

/-- THE TABLE OF THE WALK OF THE OWNER HAS THE BODY OF AN ALIAS under its name (`r { q }`): the
first round adds the formula `q` that the alias names (`owner_table`); the second round adds the
alias if the first did not; an entry of the table is a property with its body, and the names
of the properties are distinct. -/
theorem owner_table_alias {p : Project} {e : File} {plans : List Plan}
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (prq prr : Property)
    (hprq : prq ∈ e.props) (hkq : prq.kind = .invariant)
    (hany : (freeNames [] (entryPropS plans prq).body).any (entryW plans e).names.contains = true)
    (hprr : prr ∈ e.props) (hkr : prr.kind = .invariant)
    (hry : (entryPropS plans prr).body = .ref [] prq.name false) :
    (entryW plans e).formulas.lookup prr.name = some (entryPropS plans prr).body := by
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨_, heN⟩, _⟩, _⟩, _⟩ := hn'
  have hPNe : (e.props.map (·.name)).Nodup :=
    nodup_right _ _ (nodup_left _ _ (nodup_left _ _ heN))
  have hnd : ((e.props.map (entryPropS plans)).map (·.name)).Nodup := by
    rw [List.map_map]
    exact hPNe
  have hkq' : (entryPropS plans prq).kind = .invariant := hkq
  have hkr' : (entryPropS plans prr).kind = .invariant := hkr
  have hmr : entryPropS plans prr ∈ e.props.map (entryPropS plans) :=
    List.mem_map.mpr ⟨prr, hprr, rfl⟩
  have h1 := formRound_adds (entryW plans e).names (entryPropS plans prq) hkq' hany
    (e.props.map (entryPropS plans)) [] hnd (List.mem_map.mpr ⟨prq, hprq, rfl⟩) rfl
  have h1' : (formRound (entryW plans e).names (e.props.map (entryPropS plans)) []).lookup
      prq.name = some (entryPropS plans prq).body := h1
  have h2 : (formRound (entryW plans e).names (e.props.map (entryPropS plans))
      (formRound (entryW plans e).names (e.props.map (entryPropS plans)) [])).lookup prr.name =
      some (entryPropS plans prr).body := by
    cases h0 : (formRound (entryW plans e).names (e.props.map (entryPropS plans)) []).lookup
        prr.name with
    | some v =>
      have hm := lookup_mem _ _ _ h0
      obtain ⟨q, hq, hqe⟩ := formRound_vals (entryW plans e).names
        (fun kv => ∃ q, q ∈ e.props.map (entryPropS plans) ∧ kv = (q.name, q.body))
        (e.props.map (entryPropS plans)) [] (fun q hq => ⟨q, hq, rfl⟩)
        (fun kv h => by simp at h) _ hm
      have hn1 : q.name = (entryPropS plans prr).name := (congrArg Prod.fst hqe).symm
      have hv : v = q.body := congrArg Prod.snd hqe
      have hqr : q = entryPropS plans prr :=
        nodup_map_eq (·.name) _ hnd q (entryPropS plans prr) hq hmr hn1
      rw [formRound_keep _ _ _ _ _ h0, hv, hqr]
    | none =>
      exact formRound_addsY (entryW plans e).names (entryPropS plans prr) hkr' prq.name
        (by rw [hry]; simp [freeNames]) _ _ hnd hmr h0 (by rw [h1']; rfl)
  obtain ⟨m, hm⟩ : ∃ m, (e.props.map (entryPropS plans)).length = m + 1 :=
    ⟨(e.props.map (entryPropS plans)).length - 1, by
      have := List.length_pos_of_mem hmr
      omega⟩
  show (iter (formRound (entryW plans e).names (e.props.map (entryPropS plans)))
    ((e.props.map (entryPropS plans)).length + 1) []).lookup prr.name = _
  rw [hm]
  exact formIter_keep _ _ _ _ m _ h2

/-! ### The walk at the name of a formula -/

/-- A block with a `let` is at least one level deep. -/
theorem isLet_depth (t : Term) (h : isLet t = true) : 0 < t.depth := by
  cases t with
  | letE x v b =>
    show 0 < max v.depth b.depth + 1
    omega
  | _ => simp [isLet] at h

/-- The rename keeps "is no block with a `let`". -/
theorem isLet_fl (r : Ren) (hr : ∀ path x primed, (r.ref path x primed).depth = 0) (tm : Term)
    (h : isLet tm = false) : isLet (tm.fl r []) = false := by
  cases hl : isLet (tm.fl r []) with
  | false => rfl
  | true =>
    exfalso
    have hd := isLet_depth _ hl
    rw [depth_fl r hr] at hd
    cases tm with
    | letE x v b => simp [isLet] at h
    | un op a => simp [Term.fl, isLet] at hl
    | bin op a b => simp [Term.fl, isLet] at hl
    | ite c0 a b => simp [Term.fl, isLet] at hl
    | range lo hi => simp [Term.fl, isLet] at hl
    | setCons e0 r0 => simp [Term.fl, isLet] at hl
    | quant all x dom body => simp [Term.fl, isLet] at hl
    | _ => exact absurd hd (Nat.lt_irrefl 0)

/-- A formula of `Term.s2o` that is no term of the wider stage is no block with a `let`. -/
theorem isLet_s2o (e : File) (plans : List Plan) (c : Ctx) (oki : Path → String → Bool)
    (tm : Term) (hs : tm.s2o e plans c oki = true) (hn : tm.s2a e plans c oki = false) :
    isLet tm = false := by
  cases tm with
  | letE x v b => exact Bool.noConfusion (hs.symm.trans hn)
  | _ => rfl

/-- The walk of an invariant of the owner on a body that is no block with a `let`: the walk
at a framed place. -/
theorem twInvBody_nolet (W : TW) (t : Term) (h : isLet t = false) :
    twInvBody W [] t = tw W (twFuel + t.depth) [] [] false false t := by
  cases t with
  | letE x v b => simp [isLet] at h
  | _ => rfl

/-- THE WALK AT THE NAME OF A FORMULA OF THE OWNER: at an angle place the walk of the body in
the place of the name; at a framed place the name. ("Where a read would be angle, the reading of the name is the reading of its
formula at the place of the name"). -/
theorem tw_form (W : TW) (j : Nat) (ev neg : Bool) (x : String) (B : Term)
    (hfm : W.formulas.lookup x = some B) (hl : isLet B = false) :
    tw W (j + 1) [] [] ev neg (.ref [] x false) =
      if ev != neg then tw W j [x] [] ev neg B else .ok (.ref [] x false) := by
  cases ev <;> cases neg <;> simp [tw, hfm, hl] <;> rfl

/-- `tw_form` with the names `inside` of the formulas that the walk is inside, when the name is
not one of them. -/
theorem tw_formI (W : TW) (j : Nat) (inside : List String) (ev neg : Bool) (x : String) (B : Term)
    (hin : inside.contains x = false) (hfm : W.formulas.lookup x = some B)
    (hl : isLet B = false) :
    tw W (j + 1) inside [] ev neg (.ref [] x false) =
      if ev != neg then tw W j (x :: inside) [] ev neg B else .ok (.ref [] x false) := by
  have hin' : x ∉ inside := by simpa using hin
  cases ev <;> cases neg <;> simp [tw, hfm, hl, hin'] <;> rfl

/-- THE WALK REFUSES THE NAME OF A FORMULA OF THE OWNER IN THE CONDITION OF AN `if`, in a
property (the walk is strict, since 2026-11-13 also in an invariant): the name is a name
whose reading depends on the sign of its place (`TW.reads`; `first_read` knows the formulas
of the owner), and the condition of an `if` has no sign. -/
theorem tw_form_nosign (W : TW) (j : Nat) (inside : List String)
    (ev neg : Bool) (x : String) (B a b : Term) (hfm : W.formulas.lookup x = some B) :
    tw W (j + 1) inside [] ev neg (.ite (.ref [] x false) a b) = .error stepReadPlacement := by
  have hm : (x, B) ∈ W.formulas := lookup_mem _ _ _ hfm
  have hk : x ∈ W.formulas.map (·.1) := List.mem_map.mpr ⟨(x, B), hm, rfl⟩
  have hr : W.reads.contains x = true := by
    simp [TW.reads, hk]
  have hf : firstRead W.reads [] (.ref [] x false) = true := by
    rw [show firstRead W.reads [] (.ref [] x false) =
      (([] : Path).isEmpty && !([] : List String).contains x && W.reads.contains x) from rfl, hr]
    rfl
  simp [tw, TW.noRead, hf] <;> rfl

/-! ### The reading of the name of a formula -/

/-- A read on a step that changes the frame is the truth of the formula. -/
theorem readStep_diff (m : Mode) (a b : Frame) (F : Res Bool) (h : b ≠ a) :
    readStep m a b F = F := by
  simp only [readStep, if_neg h]
  cases F with
  | error er => rfl
  | ok v =>
    show (Except.ok (decide (m.rd (fun _ _ => v = true) a b)) : Res Bool) = Except.ok v
    rw [rd_changed m a b v h]

/-- A read with the frame unchanged, framed: true, and the formula is not read. -/
theorem readStep_same_framed (a b : Frame) (F : Res Bool) (h : b = a) :
    readStep .framed a b F = (pure true : Res Bool) := by
  subst h
  simp [readStep, Mode.rd]

/-- The name of an invariant whose body reads a step invariant by name reads a step invariant
by name, one level above the body. -/
theorem namedT_name (p : Project) (c : Ctx) (x : String) (pr : Property)
    (hf : c.find x = .prop pr) (hk : pr.kind = .invariant) (j : Nat)
    (hb : namedT p j c.files [] pr.body = true) :
    namedT p (j + 1) c.files [] (.ref [] x false) = true := by
  have hl : lookupStatic p c.files [] x = .prop pr := (lookup_own p c.files x).trans hf
  simp [namedT, hl, hk, tmplAt, hb]

/-- The name of an invariant of the own template whose body reads a step invariant of an
instance reads one, one level above the body. -/
theorem ownerT_name (p : Project) (c : Ctx) (x : String) (pr : Property)
    (hf : c.find x = .prop pr) (hk : pr.kind = .invariant) (j : Nat)
    (hb : ownerT p j c.files [] pr.body = true) :
    ownerT p (j + 1) c.files [] (.ref [] x false) = true := by
  have hl : lookupStatic p c.files [] x = .prop pr := (lookup_own p c.files x).trans hf
  simp [ownerT, hl, hk, tmplAt, instAt, hb]

/-- A STEP INVARIANT OF A CONTEXT WHOSE FRAME IS THE WHOLE MODEL, FRAMED: true on a step that
changes no state, else the framed reading of its body. This holds for the two forms of
`declared` (one step formula; a formula over reads). -/
theorem declared_entry_framed (w : World) (k : Nat) (c : Ctx) (hp : c.path = [])
    (pr : Property) (hst : isStep w.proj c.files pr.body = true) (s t : St) :
    (declared w (k + 1 + 1) c pr).rd .framed s t =
      if t.toList = s.toList then pure true
      else (reading w (k + 1) c [] pr.body).rd .framed s t := by
  simp only [declared, hst, ↓reduceIte]
  split
  · simp only [RF.rd, frame_entry w c hp, pure_bind]
    by_cases hab : t.toList = s.toList
    · rw [readStep_same_framed _ _ _ hab, if_pos hab]
      rfl
    · rw [readStep_diff _ _ _ _ hab, if_neg hab]
      rfl
  · simp only [RF.rd, frame_entry w c hp, pure_bind]
    by_cases hab : t.toList = s.toList
    · rw [readStep_same_framed _ _ _ hab, if_pos hab]
    · rw [readStep_diff _ _ _ _ hab, if_neg hab]

/-- A FORMULA OF THE OWNER READ BY ITS NAME, ANGLE: the reading of its body at the place of the
name (`formulaT`). -/
theorem declared_entry_angle (w : World) (k : Nat) (c : Ctx) (hp : c.path = [])
    (pr : Property) (hst : isStep w.proj c.files pr.body = true)
    (hform : formulaT w.proj c.files pr.body = true) (s t : St) :
    (declared w (k + 1 + 1) c pr).rd .angle s t =
      (reading w (k + 1) c [] pr.body).rd .angle s t := by
  simp only [declared, hst, hform, ↓reduceIte, RF.rd, frame_entry w c hp, pure_bind]
  by_cases hab : t.toList = s.toList
  · rw [readStep_same_angle _ _ _ hab]
    rfl
  · rw [readStep_diff _ _ _ _ hab]
    rfl

/-! ### The theorem with the names of the formulas -/

/-- The readings of a formula of the owner and of its walked term agree on the states of the
model, from the depth of each plus `K` on (`K` covers the body of a formula read by its
name). -/
abbrev RdF (w w' : World) (fs : List File) (c : Ctx) (Inv : St → Prop) (K : Nat) (tm : Term)
    (ev neg : Bool) (T : Term) : Prop :=
  ∀ s t, Inv s → Inv t → ∀ n n', tm.depth + K ≤ n → T.depth + K ≤ n' →
    Agree ((reading w n c [] tm).rd (modeOf ev neg) s t)
      ((reading w' n' (flatCtx fs) [] T).rd (modeOf ev neg) s t)

/-- A formula of the owner and its walked term read a step invariant by name, at each depth
above their own plus `K`; and the walk of the owner knows a framed step invariant. -/
abbrev NamedF (w w' : World) (fs : List File) (c : Ctx) (W : TW) (K : Nat) (tm T : Term) :
    Prop :=
  (∀ j, tm.depth + K < j → namedT w.proj j c.files [] tm = true) ∧
  (∀ j, T.depth + K < j → namedT w'.proj j (flatCtx fs).files [] T = true) ∧
  W.names.isEmpty = false

/-- A formula with two operands reads a step invariant by name when one operand does. -/
theorem namedF_bin {w w' : World} {fs : List File} {c : Ctx} {W : TW} {K : Nat} (op : Op2)
    (a b Ta Tb : Term) (h : NamedF w w' fs c W K a Ta ∨ NamedF w w' fs c W K b Tb) :
    NamedF w w' fs c W K (.bin op a b) (.bin op Ta Tb) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.bin op a b).depth = max a.depth b.depth + 1 := rfl
    rw [namedT_bin]
    rcases h with h | h
    · rw [h.1 i (by omega), Bool.true_or]
    · rw [h.1 i (by omega), Bool.or_true]
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.bin op Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
    rw [namedT_bin]
    rcases h with h | h
    · rw [h.2.1 i (by omega), Bool.true_or]
    · rw [h.2.1 i (by omega), Bool.or_true]
  · rcases h with h | h
    · exact h.2.2
    · exact h.2.2

/-- A negation reads a step invariant by name when its operand does. -/
theorem namedF_not {w w' : World} {fs : List File} {c : Ctx} {W : TW} {K : Nat}
    (a Ta : Term) (h : NamedF w w' fs c W K a Ta) :
    NamedF w w' fs c W K (.un .not a) (.un .not Ta) := by
  refine ⟨?_, ?_, h.2.2⟩
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.un Op1.not a).depth = a.depth + 1 := rfl
    rw [namedT_un]
    exact h.1 i (by omega)
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.un Op1.not Ta).depth = Ta.depth + 1 := rfl
    rw [namedT_un]
    exact h.2.1 i (by omega)

/-- The readings do not end at the depth bound, from a depth on, with the room `K`. -/
abbrev NdF (w w' : World) (fs : List File) (c : Ctx) (N M D K : Nat) (tm T : Term) : Prop :=
  (∀ n, tm.depth + N + M + K ≤ n → (reading w (n + 1) c [] tm).nd) ∧
  (∀ n, T.depth + N + M + D + K ≤ n → (reading w' (n + 1) (flatCtx fs) [] T).nd)

/-- The depth twin of `tw_ownerF`, with what it needs (the premises of `NdPO`). -/
abbrev NdPF (e : File) (plans : List Plan) (w w' : World) (fs : List File) (c : Ctx)
    (oki : Path → String → Bool) (N M D K : Nat) (tm T : Term) : Prop :=
  SafeN w c (okX c oki) N →
  (∀ pl, pl ∈ plans → SafeN w (copyCtx e pl) (okX (copyCtx e pl) (fun _ _ => false)) N) →
  SafeN w' (flatCtx fs) (okF fs) N →
  (∀ pl, pl ∈ plans → ∀ x pr, (copyCtx e pl).find x = .prop pr → pr.kind = .invariant →
    pr.body.depth + 3 ≤ M) →
  M + D + 2 < 100000 → NdF w w' fs c N M D K tm T

/-- THE LEAF OF THE NAME OF A FORMULA OF THE OWNER (`formO`: K3 and K4), as a lemma of its own
with the names `inside` of the formulas that the walk is inside (the name is not in it). At an
angle place the walk writes the walked body of the formula in the place of its name, and the
reference reads the name as the reading of its body at that place (`declared_entry_angle`). At a
framed place the walk leaves the name; the flat module declares the name with the body walked at
a framed place, and on the two sides the name is "no state changes, or the body, framed"
(`declared_entry_framed`). Also: the name reads a step invariant of an instance (`ownerT`), and
the body of the formula after the rename reads a framed step invariant of the walk by name (so
the first round of the table of the walk has it). -/
theorem tw_formLeaf {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (N M D Mf K : Nat) (hD : ∀ pl, pl ∈ plans → pl.file.states.length ≤ D)
    (hMf : ∀ x q, (entryCtxOf e).find x = .prop q → q.body.depth ≤ Mf)
    (hK : Mf + D + 9 ≤ K) (x : String) (ev neg : Bool) (k : Nat)
    (inside : List String) (hin : inside.contains x = false) (hfo : formO e plans x = true)
    (hd : K < k) (hdd : D + 2 * K + 2 < 100000) :
    ∃ T, tw (entryW plans e) k inside [] ev neg (.ref [] x false) = .ok T ∧
      T.depth ≤ K ∧
      RdF (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans] (entryCtxOf e)
        (InvS1 e plans) K (.ref [] x false) ev neg T ∧
      NdPF e plans (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) (entryPass e plans).oki N M D K (.ref [] x false) T ∧
      NamedF (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) (entryW plans e) K (.ref [] x false) T ∧
      SgO (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) (.ref [] x false) T ∧
      (∀ j, K < j → ownerT (refWorld p e plans).proj j (entryCtxOf e).files []
        (.ref [] x false) = true) ∧
      (∀ q, (entryCtxOf e).find x = .prop q →
        (freeNames [] (entryPropS plans q).body).any (entryW plans e).names.contains = true) := by
  have hF : deepFuel = 100000 := rfl
  have hfT : twFuel = 100000 := rfl
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨hfN, heN⟩, _⟩, _⟩, _⟩ := hn'
  have hPN : ((flatOf true {} p e plans).props.map (·.name)).Nodup :=
    nodup_right _ _ (nodup_left _ _ (nodup_left _ _ hfN))
  rw [flat_prop_names] at hPN
  have hdis := (List.nodup_append.mp hPN).2.2
  have hk0 : Known e plans (entryCtxOf e) (entryPass e plans) := Or.inl ⟨rfl, rfl⟩
  have hr0 := known_ren hk0
  obtain ⟨prq, hfq, hkq, hso, hnb⟩ := formO_parts hfo
  obtain ⟨hprq, hname⟩ := find_prop e x prq hfq
  subst hname
  have hbq : ∀ z, z ∈ prq.body.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e prq hprq z (List.mem_append_left _ hz)
  have hMq : prq.body.depth ≤ Mf := hMf prq.name prq hfq
  have hdB : (entryPropS plans prq).body.depth = prq.body.depth := depth_fl _ hr0 prq.body []
  have hlet : isLet (entryPropS plans prq).body = false :=
    isLet_fl _ hr0 prq.body (isLet_s2o e plans _ _ prq.body hso hnb)
  -- the body walked at a framed place: the flat declaration of the name
  obtain ⟨Tf, hTf, hdTf, hRdf, hNdf, hnmf, _⟩ := tw_ownerN hplan hn hS N M D hD _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl prq.body false false
    (twFuel + (entryPropS plans prq).body.depth) [] hbq hso (by rw [hdB, hfT]; omega)
    (by omega)
  have hNNf : NamedO (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
      (entryCtxOf e) (entryW plans e) prq.body
      (prq.body.fl (entryPass e plans).r []) Tf := by
    rcases hnmf with h | h
    · exact Bool.noConfusion (h.symm.trans hnb)
    · exact h
  have hstR : isStep (refWorld p e plans).proj (entryCtxOf e).files prq.body = true := by
    simp only [isStep, hNNf.1 deepFuel (by rw [hF]; omega), Bool.or_true]
  have hformR : formulaT (refWorld p e plans).proj (entryCtxOf e).files prq.body = true := by
    simp only [formulaT, hNNf.1 deepFuel (by rw [hF]; omega),
      hNNf.2.2.2.1 deepFuel (by rw [hF]; omega), Bool.and_self]
  have hnamR : ∀ i, prq.body.depth + 1 < i →
      namedT (refWorld p e plans).proj (i + 1) (entryCtxOf e).files []
        (.ref [] prq.name false) = true :=
    fun i hi => namedT_name _ _ _ prq hfq hkq i (hNNf.1 i hi)
  have hrdR : ∀ i, reading (refWorld p e plans) (i + 1 + 1) (entryCtxOf e) []
      (.ref [] prq.name false) =
      declared (refWorld p e plans) (i + 1) (entryCtxOf e) prq :=
    fun i => reading_name _ i _ _ prq hfq (hnamR 99999 (by omega))
  have hWne : (entryW plans e).names.isEmpty = false := hNNf.2.2.1
  have hE0 : entryProp plans e prq = twInv (entryW plans e) (entryPropS plans prq) := by
    unfold entryProp
    rw [if_neg (by rw [hWne]; exact Bool.false_ne_true), hkq]
  have hEq : entryProp plans e prq =
      { name := prq.name, kind := prq.kind, body := Tf,
        goal := (entryPropS plans prq).goal } := by
    rw [hE0]
    unfold twInv
    rw [show twInvBody (entryW plans e) [] (entryPropS plans prq).body = .ok Tf from
      (twInvBody_nolet _ _ hlet).trans hTf]
    rfl
  have hfq' : (flatCtx [flatOf true {} p e plans]).find prq.name =
      .prop (entryProp plans e prq) := by
    have hm : entryProp plans e prq ∈ (flatOf true {} p e plans).props := by
      rw [flat_props]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨prq, hprq, rfl⟩)
    have h := find_of_mem (flatOf true {} p e plans) (entryProp plans e prq).name
      (.prop (entryProp plans e prq)) hfN (kinds_prop _ _ hm)
    rw [entryProp_name] at h
    exact h
  have hkq' : (entryProp plans e prq).kind = .invariant := by
    rw [hEq]
    exact hkq
  have hbq' : (entryProp plans e prq).body = Tf := by rw [hEq]
  have hstF : isStep (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
      (entryProp plans e prq).body = true := by
    rw [hbq']
    simp only [isStep, hNNf.2.1 deepFuel (by rw [hF]; omega), Bool.or_true]
  have hnamF : ∀ i, Tf.depth < i →
      namedT (flatWorld p e plans).proj (i + 1) (flatCtx [flatOf true {} p e plans]).files []
        (.ref [] prq.name false) = true :=
    fun i hi => namedT_name _ _ _ _ hfq' hkq' i (by rw [hbq']; exact hNNf.2.1 i hi)
  have hrdF : ∀ i, reading (flatWorld p e plans) (i + 1 + 1)
      (flatCtx [flatOf true {} p e plans]) [] (.ref [] prq.name false) =
      declared (flatWorld p e plans) (i + 1) (flatCtx [flatOf true {} p e plans])
        (entryProp plans e prq) :=
    fun i => reading_name _ i _ _ _ hfq' (hnamF 99999 (by omega))
  -- the walk at the name
  have hform := owner_table (p := p) hn prq hprq hkq hNNf.2.2.2.2
  have hownR : ∀ j, K < j → ownerT (refWorld p e plans).proj j (entryCtxOf e).files []
      (.ref [] prq.name false) = true := fun jj hj => by
    obtain ⟨i, rfl⟩ : ∃ i, jj = i + 1 := ⟨jj - 1, by omega⟩
    exact ownerT_name _ _ _ prq hfq hkq i (hNNf.2.2.2.1 i (by omega))
  have hanyR : ∀ q, (entryCtxOf e).find prq.name = .prop q →
      (freeNames [] (entryPropS plans q).body).any (entryW plans e).names.contains = true :=
    fun q hq => by
      have h := hfq.symm.trans hq
      cases h
      exact hNNf.2.2.2.2
  have hnmq : (entryW plans e).names.contains prq.name = false := by
    cases hc : (entryW plans e).names.contains prq.name with
    | false => rfl
    | true =>
      have hmem : prq.name ∈ (entryW plans e).names := by simpa using hc
      exact absurd rfl (hdis prq.name (List.mem_map.mpr ⟨prq, hprq, rfl⟩) prq.name
        (entryW_names plans e _ hmem))
  have hren : (Term.ref [] prq.name false).fl (entryPass e plans).r [] =
      .ref [] prq.name false := rfl
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have htw := tw_formI (entryW plans e) j inside ev neg prq.name _ hin hform hlet
  have e0 : (Term.ref ([] : Path) prq.name false).depth = 0 := rfl
  have hRref : ∀ (hSR : SafeN (refWorld p e plans) (entryCtxOf e)
        (okX (entryCtxOf e) (entryPass e plans).oki) N)
      (hbd : ∀ n, prq.body.depth + N + M + 2 ≤ n →
        (reading (refWorld p e plans) (n + 1) (entryCtxOf e) [] prq.body).nd) (n : Nat),
      (Term.ref ([] : Path) prq.name false).depth + N + M + K ≤ n →
      (reading (refWorld p e plans) (n + 1) (entryCtxOf e) []
        (.ref [] prq.name false)).nd := by
    intro hSR hbd n hn1
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 := ⟨n - 2, by omega⟩
    rw [hrdR (i + 1)]
    simp only [declared, hstR, hformR, ↓reduceIte, RF.nd]
    exact ⟨⟨fun s => frame_nd _ _ hSR.nomaps hSR.noinst (i + 1) (by omega) s,
      fun _ _ => NoDeep.ok _⟩, hbd i (by omega)⟩
  cases hm : (ev != neg) with
  | true =>
    have hmode : modeOf ev neg = .angle := by simp [modeOf, hm]
    obtain ⟨Ta, hTa, hdTa, hRda, hNda, hnma, hsga⟩ := tw_ownerN hplan hn hS N M D hD _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl prq.body ev neg j (prq.name :: inside) hbq hso (by omega) (by omega)
    have hNNa : NamedO (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) (entryW plans e) prq.body
        (prq.body.fl (entryPass e plans).r []) Ta := by
      rcases hnma with h | h
      · exact Bool.noConfusion (h.symm.trans hnb)
      · exact h
    rw [hm] at htw
    simp only [↓reduceIte] at htw
    refine ⟨Ta, htw.trans hTa, by omega, ?_, ?_, ⟨?_, ?_, hNNa.2.2.1⟩, ⟨rfl, hsga.2⟩, hownR, hanyR⟩
    · intro s t hs' ht' n n' hn1 hn2
      obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 + 1 := ⟨n - 3, by omega⟩
      rw [hmode, hrdR (i + 1), declared_entry_angle _ i _ rfl prq hstR hformR s t]
      have h := hRda s t hs' ht' (i + 1) n' (by omega) (by omega)
      rw [hmode] at h
      exact h
    · intro hSR hSC hSF hM hMb
      obtain ⟨h1, h2⟩ := hNda hSR hSC hSF hM hMb
      exact ⟨hRref hSR h1, fun n hn1 => h2 n (by omega)⟩
    · intro jj hj
      obtain ⟨i, rfl⟩ : ∃ i, jj = i + 1 := ⟨jj - 1, by omega⟩
      exact hnamR i (by omega)
    · intro jj hj
      exact hNNa.2.1 jj (by omega)
  | false =>
    have hmode : modeOf ev neg = .framed := by simp [modeOf, hm]
    rw [hm] at htw
    simp only [Bool.false_eq_true, ↓reduceIte] at htw
    refine ⟨.ref [] prq.name false, htw, Nat.zero_le _, ?_, ?_,
      ⟨?_, ?_, hNNf.2.2.1⟩, ⟨rfl, rfl⟩, hownR, hanyR⟩
    · intro s t hs' ht' n n' hn1 hn2
      obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 + 1 := ⟨n - 3, by omega⟩
      obtain ⟨i', rfl⟩ : ∃ i', n' = i' + 1 + 1 + 1 := ⟨n' - 3, by omega⟩
      rw [hmode, hrdR (i + 1), hrdF (i' + 1),
        declared_entry_framed _ i _ rfl prq hstR s t,
        declared_entry_framed _ i' _ rfl _ hstF s t, hbq']
      by_cases hab : t.toList = s.toList
      · rw [if_pos hab, if_pos hab]
        exact Agree.rfl
      · rw [if_neg hab, if_neg hab]
        exact hRdf s t hs' ht' (i + 1) (i' + 1) (by omega) (by omega)
    · intro hSR hSC hSF hM hMb
      obtain ⟨h1, h2⟩ := hNdf hSR hSC hSF hM hMb
      refine ⟨hRref hSR h1, fun n hn1 => ?_⟩
      obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 := ⟨n - 2, by omega⟩
      rw [hrdF (i + 1)]
      have hfr : ∀ s, NoDeep (frame (flatWorld p e plans) (i + 1)
          (flatCtx [flatOf true {} p e plans]) s) :=
        fun s => frame_nd _ _ hSF.nomaps hSF.noinst (i + 1) (by omega) s
      have hbd : (reading (flatWorld p e plans) (i + 1) (flatCtx [flatOf true {} p e plans]) []
          (entryProp plans e prq).body).nd := by
        rw [hbq']
        exact h2 i (by omega)
      simp only [declared, hstF, ↓reduceIte]
      split
      · simp only [RF.nd]
        exact ⟨⟨hfr, fun _ _ => NoDeep.ok _⟩, hbd⟩
      · simp only [RF.nd]
        exact ⟨hfr, fun s t => RF.rd_nd _ hbd .framed s t⟩
    · intro jj hj
      obtain ⟨i, rfl⟩ : ∃ i, jj = i + 1 := ⟨jj - 1, by omega⟩
      exact hnamR i (by omega)
    · intro jj hj
      obtain ⟨i, rfl⟩ : ∃ i, jj = i + 1 := ⟨jj - 1, by omega⟩
      exact hnamF i (by omega)

/-- THE LEAF OF AN ALIAS OF A FORMULA OF THE OWNER (`aliasO`: `invariant r { q }` with `q` a
formula of `formO`), the chain `r { q }`. At an angle place the walk writes for `r` the walk of
its body `q` with `r` inside, which is the walked body of `q` (`tw_formLeaf` with the inside
`[r]`); the reference reads `r` as the reading of its body `q` at that place
(`declared_entry_angle`), so the two agree by the leaf of `q` with two levels less of room. At a
framed place the walk leaves `r`; the flat module declares `r` with its body `q` (the walk at a
framed place leaves `q`), and on the two sides `r` is "no state changes, or `q`, framed"
(`declared_entry_framed`), so the two agree by the leaf of `q` at a framed place. -/
theorem tw_aliasLeaf {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (N M D Mf K : Nat) (hD : ∀ pl, pl ∈ plans → pl.file.states.length ≤ D)
    (hMf : ∀ x q, (entryCtxOf e).find x = .prop q → q.body.depth ≤ Mf)
    (hK : Mf + D + 11 ≤ K) (x : String) (ev neg : Bool) (k : Nat)
    (hal : aliasO e plans x = true) (hd : K < k) (hdd : D + 2 * K + 2 < 100000) :
    ∃ T, tw (entryW plans e) k [] [] ev neg (.ref [] x false) = .ok T ∧
      T.depth ≤ K ∧
      RdF (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans] (entryCtxOf e)
        (InvS1 e plans) K (.ref [] x false) ev neg T ∧
      NdPF e plans (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) (entryPass e plans).oki N M D K (.ref [] x false) T ∧
      NamedF (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) (entryW plans e) K (.ref [] x false) T ∧
      SgO (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) (.ref [] x false) T ∧
      ((entryW plans e).formulas.lookup x).isSome = true := by
  have hF : deepFuel = 100000 := rfl
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨hfN, _⟩, _⟩, _⟩, _⟩ := hn'
  have hk0 : Known e plans (entryCtxOf e) (entryPass e plans) := Or.inl ⟨rfl, rfl⟩
  have hr0 := known_ren hk0
  have hnf := alias_not_formO hal
  obtain ⟨prr, y, hfr, hkr, hry, hfoy⟩ := aliasO_parts hal
  obtain ⟨hprr, hnamer⟩ := find_prop e x prr hfr
  subst hnamer
  obtain ⟨prq, hfq, hkq, hso, hnb⟩ := formO_parts hfoy
  obtain ⟨hprq, hnameq⟩ := find_prop e y prq hfq
  subst hnameq
  have hxy : prq.name ≠ prr.name := fun h => by
    rw [h, hnf] at hfoy
    cases hfoy
  have hc : [prr.name].contains prq.name = false := by
    cases h : [prr.name].contains prq.name with
    | false => rfl
    | true => exact absurd (by simpa using h) hxy
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 2 := ⟨K - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e0r : (Term.ref ([] : Path) prr.name false).depth = 0 := rfl
  have e0q : (Term.ref ([] : Path) prq.name false).depth = 0 := rfl
  have hry' : (entryPropS plans prr).body = .ref [] prq.name false := by
    show prr.body.fl _ [] = _
    rw [hry]
    rfl
  obtain ⟨Tq, hTq, hdTq, hRdq, hNdq, hNmq, hsgq, hownq, hanyq⟩ := tw_formLeaf hplan hn hS N M D Mf
    K' hD hMf (by omega) prq.name ev neg j [prr.name] hc hfoy (by omega) (by omega)
  have hform := owner_table_alias (p := p) hn prq prr hprq hkq (hanyq prq hfq) hprr hkr hry'
  have htw := tw_formI (entryW plans e) j [] ev neg prr.name _ rfl hform (by rw [hry']; rfl)
  rw [hry'] at htw
  -- the reference: `r` is its declaration, a formula over reads
  have hnamq : ∀ i, K' < i → namedT (refWorld p e plans).proj i (entryCtxOf e).files []
      (.ref [] prq.name false) = true := fun i hi => hNmq.1 i (by omega)
  have hstR : isStep (refWorld p e plans).proj (entryCtxOf e).files prr.body = true := by
    rw [hry]
    simp only [isStep, hnamq deepFuel (by rw [hF]; omega), Bool.or_true]
  have hformR : formulaT (refWorld p e plans).proj (entryCtxOf e).files prr.body = true := by
    rw [hry]
    simp only [formulaT, hnamq deepFuel (by rw [hF]; omega), hownq deepFuel (by rw [hF]; omega),
      Bool.and_self]
  have hnamR : ∀ i, K' < i → namedT (refWorld p e plans).proj (i + 1) (entryCtxOf e).files []
      (.ref [] prr.name false) = true :=
    fun i hi => namedT_name _ _ _ prr hfr hkr i (by rw [hry]; exact hnamq i hi)
  have hrdR : ∀ i, reading (refWorld p e plans) (i + 1 + 1) (entryCtxOf e) []
      (.ref [] prr.name false) = declared (refWorld p e plans) (i + 1) (entryCtxOf e) prr :=
    fun i => reading_name _ i _ _ prr hfr (hnamR 99999 (by omega))
  have hRref : ∀ (hSR : SafeN (refWorld p e plans) (entryCtxOf e)
        (okX (entryCtxOf e) (entryPass e plans).oki) N)
      (hbd : ∀ n, (Term.ref ([] : Path) prq.name false).depth + N + M + K' ≤ n →
        (reading (refWorld p e plans) (n + 1) (entryCtxOf e) [] (.ref [] prq.name false)).nd)
      (n : Nat), (Term.ref ([] : Path) prr.name false).depth + N + M + (K' + 2) ≤ n →
      (reading (refWorld p e plans) (n + 1) (entryCtxOf e) [] (.ref [] prr.name false)).nd := by
    intro hSR hbd n hn1
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 := ⟨n - 2, by omega⟩
    rw [hrdR (i + 1)]
    simp only [declared, hstR, hformR, ↓reduceIte, RF.nd]
    refine ⟨⟨fun s => frame_nd _ _ hSR.nomaps hSR.noinst (i + 1) (by omega) s,
      fun _ _ => NoDeep.ok _⟩, ?_⟩
    rw [hry]
    exact hbd i (by omega)
  cases hm : (ev != neg) with
  | true =>
    have hmode : modeOf ev neg = .angle := by simp [modeOf, hm]
    rw [hm] at htw
    simp only [↓reduceIte] at htw
    refine ⟨Tq, htw.trans hTq, by omega, ?_, ?_,
      ⟨?_, fun jj hj => hNmq.2.1 jj (by omega), hNmq.2.2⟩, ⟨rfl, hsgq.2⟩, by rw [hform]; rfl⟩
    · intro s t hs' ht' n n' hn1 hn2
      obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 + 1 := ⟨n - 3, by omega⟩
      rw [hmode, hrdR (i + 1), declared_entry_angle _ i _ rfl prr hstR hformR s t, hry]
      have h := hRdq s t hs' ht' (i + 1) n' (by omega) (by omega)
      rw [hmode] at h
      exact h
    · intro hSR hSC hSF hM hMb
      obtain ⟨h1, h2⟩ := hNdq hSR hSC hSF hM hMb
      exact ⟨hRref hSR h1, fun n hn1 => h2 n (by omega)⟩
    · intro jj hj
      obtain ⟨i, rfl⟩ : ∃ i, jj = i + 1 := ⟨jj - 1, by omega⟩
      exact hnamR i (by omega)
  | false =>
    have hmode : modeOf ev neg = .framed := by simp [modeOf, hm]
    rw [hm] at htw
    simp only [Bool.false_eq_true, ↓reduceIte] at htw
    have hletq : isLet (entryPropS plans prq).body = false :=
      isLet_fl _ hr0 prq.body (isLet_s2o e plans _ _ prq.body hso hnb)
    have hTq' : Tq = .ref [] prq.name false := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h := tw_formI (entryW plans e) j' [prr.name] ev neg prq.name _ hc
        (owner_table (p := p) hn prq hprq hkq (hanyq prq hfq)) hletq
      rw [hm] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [h] at hTq
      exact (Except.ok.inj hTq).symm
    subst hTq'
    -- the flat module: `r` is declared with its body `q`
    have hWne : (entryW plans e).names.isEmpty = false := hNmq.2.2
    have hqfr : (entryW plans e).formulas.lookup prq.name =
        some (entryPropS plans prq).body :=
      owner_table (p := p) hn prq hprq hkq (hanyq prq hfq)
    have htwf : twInvBody (entryW plans e) [] (entryPropS plans prr).body =
        .ok (.ref [] prq.name false) := by
      rw [twInvBody_nolet _ _ (by rw [hry']; rfl), hry',
        show twFuel + (Term.ref ([] : Path) prq.name false).depth = 99999 + 1 from rfl,
        tw_formI _ 99999 [] false false prq.name _ rfl hqfr hletq]
      rfl
    have hE0 : entryProp plans e prr =
        twInv (entryW plans e) (entryPropS plans prr) := by
      unfold entryProp
      rw [if_neg (by rw [hWne]; exact Bool.false_ne_true), hkr]
    have hEq : entryProp plans e prr =
        { name := prr.name, kind := prr.kind, body := .ref [] prq.name false,
          goal := (entryPropS plans prr).goal } := by
      rw [hE0]
      unfold twInv
      rw [htwf]
      rfl
    have hfr' : (flatCtx [flatOf true {} p e plans]).find prr.name =
        .prop (entryProp plans e prr) := by
      have hm : entryProp plans e prr ∈ (flatOf true {} p e plans).props := by
        rw [flat_props]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨prr, hprr, rfl⟩)
      have h := find_of_mem (flatOf true {} p e plans) (entryProp plans e prr).name
        (.prop (entryProp plans e prr)) hfN (kinds_prop _ _ hm)
      rw [entryProp_name] at h
      exact h
    have hkr' : (entryProp plans e prr).kind = .invariant := by
      rw [hEq]
      exact hkr
    have hbr' : (entryProp plans e prr).body = .ref [] prq.name false := by rw [hEq]
    have hnamFq : ∀ i, K' < i → namedT (flatWorld p e plans).proj i
        (flatCtx [flatOf true {} p e plans]).files [] (.ref [] prq.name false) = true :=
      fun i hi => hNmq.2.1 i (by omega)
    have hstF : isStep (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
        (entryProp plans e prr).body = true := by
      rw [hbr']
      simp only [isStep, hnamFq deepFuel (by rw [hF]; omega), Bool.or_true]
    have hnamF : ∀ i, K' < i → namedT (flatWorld p e plans).proj (i + 1)
        (flatCtx [flatOf true {} p e plans]).files [] (.ref [] prr.name false) = true :=
      fun i hi => namedT_name _ _ _ _ hfr' hkr' i (by rw [hbr']; exact hnamFq i hi)
    have hrdF : ∀ i, reading (flatWorld p e plans) (i + 1 + 1)
        (flatCtx [flatOf true {} p e plans]) [] (.ref [] prr.name false) =
        declared (flatWorld p e plans) (i + 1) (flatCtx [flatOf true {} p e plans])
          (entryProp plans e prr) :=
      fun i => reading_name _ i _ _ _ hfr' (hnamF 99999 (by omega))
    refine ⟨.ref [] prr.name false, htw, Nat.zero_le _, ?_, ?_, ⟨?_, ?_, hNmq.2.2⟩, ⟨rfl, rfl⟩,
      by rw [hform]; rfl⟩
    · intro s t hs' ht' n n' hn1 hn2
      obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 + 1 := ⟨n - 3, by omega⟩
      obtain ⟨i', rfl⟩ : ∃ i', n' = i' + 1 + 1 + 1 := ⟨n' - 3, by omega⟩
      rw [hmode, hrdR (i + 1), hrdF (i' + 1),
        declared_entry_framed _ i _ rfl prr hstR s t,
        declared_entry_framed _ i' _ rfl _ hstF s t, hbr', hry]
      by_cases hab : t.toList = s.toList
      · rw [if_pos hab, if_pos hab]
        exact Agree.rfl
      · rw [if_neg hab, if_neg hab]
        have h := hRdq s t hs' ht' (i + 1) (i' + 1) (by omega) (by omega)
        rw [hmode] at h
        exact h
    · intro hSR hSC hSF hM hMb
      obtain ⟨h1, h2⟩ := hNdq hSR hSC hSF hM hMb
      refine ⟨hRref hSR h1, fun n hn1 => ?_⟩
      obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 := ⟨n - 2, by omega⟩
      rw [hrdF (i + 1)]
      have hfr : ∀ s, NoDeep (frame (flatWorld p e plans) (i + 1)
          (flatCtx [flatOf true {} p e plans]) s) :=
        fun s => frame_nd _ _ hSF.nomaps hSF.noinst (i + 1) (by omega) s
      have hbd : (reading (flatWorld p e plans) (i + 1) (flatCtx [flatOf true {} p e plans]) []
          (entryProp plans e prr).body).nd := by
        rw [hbr']
        exact h2 i (by omega)
      simp only [declared, hstF, ↓reduceIte]
      split
      · simp only [RF.nd]
        exact ⟨⟨hfr, fun _ _ => NoDeep.ok _⟩, hbd⟩
      · simp only [RF.nd]
        exact ⟨hfr, fun s t => RF.rd_nd _ hbd .framed s t⟩
    · intro jj hj
      obtain ⟨i, rfl⟩ : ∃ i, jj = i + 1 := ⟨jj - 1, by omega⟩
      exact hnamR i (by omega)
    · intro jj hj
      obtain ⟨i, rfl⟩ : ∃ i, jj = i + 1 := ⟨jj - 1, by omega⟩
      exact hnamF i (by omega)

/-! ### The reading of both signs at the owner: `==`, `!=`, `<=>` (nineteenth part) -/

/-- A key that a lookup finds is a key of the list. -/
theorem mem_of_lookup {β : Type} : ∀ (l : List (String × β)) (k : String),
    (l.lookup k).isSome = true → k ∈ l.map (·.1)
  | [], _, h => by simp at h
  | (k0, v0) :: l, k, h => by
    cases e : (k == k0) with
    | true =>
      have hk : k = k0 := by simpa using e
      subst hk
      simp
    | false =>
      simp only [List.lookup_cons, e] at h
      simp only [List.map_cons, List.mem_cons]
      exact Or.inr (mem_of_lookup l k h)

/-- A name that the table of the formulas of the walk has is a name whose reading depends on
the sign (`first_read`). -/
theorem firstRead_lookup (W : TW) (x : String) (h : (W.formulas.lookup x).isSome = true) :
    firstRead W.reads [] (.ref [] x false) = true := by
  have hm : x ∈ W.reads := List.mem_append_left _ (mem_of_lookup _ _ h)
  simp [firstRead, hm]

/-- `!` keeps "a formula of `Term.s2a`, or a read whose sign matters". -/
theorem fr7_not (names : List String) (A : Term) (sa s : Bool) (hs : sa = true → s = true)
    (ha : sa = true ∨ firstRead names [] A = true) :
    s = true ∨ firstRead names [] (.un .not A) = true := by
  rcases ha with h | h
  · exact Or.inl (hs h)
  · exact Or.inr h

/-- An operator with two operands keeps "a formula of `Term.s2a`, or a read whose sign
matters". -/
theorem fr7_bin (names : List String) (op : Op2) (A B : Term) (sa sb s : Bool)
    (hs : sa = true → sb = true → s = true)
    (ha : sa = true ∨ firstRead names [] A = true) (hb : sb = true ∨ firstRead names [] B = true) :
    s = true ∨ firstRead names [] (.bin op A B) = true := by
  rcases ha with h1 | h1
  · rcases hb with h2 | h2
    · exact Or.inl (hs h1 h2)
    · exact Or.inr (by
        show (firstRead names [] A || firstRead names [] B) = true
        rw [h2, Bool.or_true])
  · exact Or.inr (by
      show (firstRead names [] A || firstRead names [] B) = true
      rw [h1, Bool.true_or])

/-- A FORMULA OF `Term.s2o` THAT IS NO FORMULA OF `Term.s2a` READS A NAME WHOSE SIGN MATTERS after
the rename of the owner (`first_read`): its leaf `a.P` becomes `a__P`, a framed step invariant
of the walk (`tw_ownerN`, `NamedO`). -/
theorem firstRead_s2o {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (D : Nat) (hD : ∀ pl, pl ∈ plans → pl.file.states.length ≤ D) (hDb : D + 2 < 100000)
    :
    ∀ tm : Term, tm.s2o e plans (entryCtxOf e) (entryPass e plans).oki = true →
      tm.s2a e plans (entryCtxOf e) (entryPass e plans).oki = false →
      firstRead (entryW plans e).reads [] (tm.fl (entryPass e plans).r []) = true := by
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hiN⟩ := hn'
  intro tm
  induction tm with
  | ref path x primed =>
    intro hw hB
    have hw' : ((Term.ref path x primed).s2a e plans (entryCtxOf e) (entryPass e plans).oki ||
        (!primed && invO e plans path x)) = true := hw
    rw [hB, Bool.false_or] at hw'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw'
    obtain ⟨hprm, hio⟩ := hw'
    subst hprm
    obtain ⟨pl, hpl, hpth, hinv⟩ := invO_parts hio
    subst hpth
    have hx : x ∈ pl.file.declNames := by
      rcases (Bool.or_eq_true _ _).mp hinv with h1 | h2
      · obtain ⟨pr, hf, _, _, _⟩ := invS_parts h1
        obtain ⟨hprm', hname⟩ := find_prop pl.file x pr hf
        rw [← hname]
        exact prop_declName pl.file pr hprm'
      · obtain ⟨pr, _, hf, _, _, _⟩ := invS2_parts h2
        obtain ⟨hprm', hname⟩ := find_prop pl.file x pr hf
        rw [← hname]
        exact prop_declName pl.file pr hprm'
    have hfl := owner_ren e plans hiN pl hpl x hx false
    obtain ⟨T, _, _, _, _, hnm, _⟩ := tw_ownerN hplan hn hS 0 0 D hD _ _ _ _ _ _ rfl rfl rfl
      rfl rfl rfl (.ref [⟨pl.inst.name, none⟩] x false) false false 1 []
      (fun z hz => by simp [Term.binders] at hz) hw (by show (0 : Nat) < 1; decide)
      (by show 0 + D + 2 < 100000; omega)
    have hN := hnm.resolve_left (by rw [hB]; exact Bool.false_ne_true)
    have h5 := hN.2.2.2.2
    rw [hfl] at h5 ⊢
    have hm : flatName pl.inst.name x ∈ (entryW plans e).names := by
      simpa [freeNames] using h5
    have hm' : flatName pl.inst.name x ∈ (entryW plans e).reads :=
      List.mem_append_right _ hm
    simp [firstRead, hm']
  | un op a0 ih =>
    intro hw hB
    cases op with
    | neg => exact Bool.noConfusion (hw.symm.trans hB)
    | not =>
      have hw' : ((Term.un .not a0).s2a e plans (entryCtxOf e) (entryPass e plans).oki ||
          a0.s2o e plans (entryCtxOf e) (entryPass e plans).oki) = true := hw
      rw [hB, Bool.false_or] at hw'
      have hB' : ((Term.un .not a0).s1 (okX (entryCtxOf e) (entryPass e plans).oki) [] ||
          a0.s2a e plans (entryCtxOf e) (entryPass e plans).oki) = false := hB
      have ha : a0.s2a e plans (entryCtxOf e) (entryPass e plans).oki = false := by
        cases h : a0.s2a e plans (entryCtxOf e) (entryPass e plans).oki
        · rfl
        · rw [h, Bool.or_true] at hB'
          exact Bool.noConfusion hB'
      exact ih hw' ha
  | bin op a0 b0 iha ihb =>
    intro hw hB
    have key : (a0.s2o e plans (entryCtxOf e) (entryPass e plans).oki &&
          b0.s2o e plans (entryCtxOf e) (entryPass e plans).oki) = true →
        ((Term.bin op a0 b0).s1 (okX (entryCtxOf e) (entryPass e plans).oki) [] ||
          (a0.s2a e plans (entryCtxOf e) (entryPass e plans).oki &&
            b0.s2a e plans (entryCtxOf e) (entryPass e plans).oki)) = false →
        firstRead (entryW plans e).reads [] ((Term.bin op a0 b0).fl (entryPass e plans).r []) =
          true := by
      intro h2 hB'
      simp only [Bool.and_eq_true] at h2
      have hab : (a0.s2a e plans (entryCtxOf e) (entryPass e plans).oki &&
          b0.s2a e plans (entryCtxOf e) (entryPass e plans).oki) = false := by
        cases h : (a0.s2a e plans (entryCtxOf e) (entryPass e plans).oki &&
            b0.s2a e plans (entryCtxOf e) (entryPass e plans).oki)
        · rfl
        · rw [h, Bool.or_true] at hB'
          exact Bool.noConfusion hB'
      show (firstRead (entryW plans e).reads [] (a0.fl (entryPass e plans).r []) ||
        firstRead (entryW plans e).reads [] (b0.fl (entryPass e plans).r [])) = true
      cases ha : a0.s2a e plans (entryCtxOf e) (entryPass e plans).oki with
      | false => rw [iha h2.1 ha, Bool.true_or]
      | true =>
        have hb : b0.s2a e plans (entryCtxOf e) (entryPass e plans).oki = false := by
          rw [ha, Bool.true_and] at hab
          exact hab
        rw [ihb h2.2 hb, Bool.or_true]
    cases op with
    | and =>
      have hw' : ((Term.bin .and a0 b0).s2a e plans (entryCtxOf e) (entryPass e plans).oki ||
          (a0.s2o e plans (entryCtxOf e) (entryPass e plans).oki &&
            b0.s2o e plans (entryCtxOf e) (entryPass e plans).oki)) = true := hw
      rw [hB, Bool.false_or] at hw'
      exact key hw' hB
    | or =>
      have hw' : ((Term.bin .or a0 b0).s2a e plans (entryCtxOf e) (entryPass e plans).oki ||
          (a0.s2o e plans (entryCtxOf e) (entryPass e plans).oki &&
            b0.s2o e plans (entryCtxOf e) (entryPass e plans).oki)) = true := hw
      rw [hB, Bool.false_or] at hw'
      exact key hw' hB
    | imp =>
      have hw' : ((Term.bin .imp a0 b0).s2a e plans (entryCtxOf e) (entryPass e plans).oki ||
          (a0.s2o e plans (entryCtxOf e) (entryPass e plans).oki &&
            b0.s2o e plans (entryCtxOf e) (entryPass e plans).oki)) = true := hw
      rw [hB, Bool.false_or] at hw'
      exact key hw' hB
    | _ => exact Bool.noConfusion (hw.symm.trans hB)
  | _ =>
    intro hw hB
    exact Bool.noConfusion (hw.symm.trans hB)

/-- The result of `tw_ownerF` for one formula, as one proposition (since the nineteenth part:
the walked term is at most three times the depth of the formula with the room `K`, and the
formula is a formula of `Term.s2a` or reads a name whose sign matters). -/
abbrev ResF (e : File) (plans : List Plan) (w w' : World) (fs : List File) (c : Ctx)
    (π : Pass) (W : TW) (N M D K k : Nat) (tm : Term) (ev neg : Bool) : Prop :=
  ∃ T, tw W k [] [] ev neg (tm.fl π.r []) = .ok T ∧
    T.depth ≤ 3 * tm.depth + K ∧
    RdF w w' fs c (InvS1 e plans) K tm ev neg T ∧
    NdPF e plans w w' fs c π.oki N M D K tm T ∧
    (tm.s2a e plans c π.oki = true ∨ NamedF w w' fs c W K tm T) ∧
    SgO w w' fs c tm T ∧
    (tm.s2a e plans c π.oki = true ∨ firstRead W.reads [] (tm.fl π.r []) = true)

/-- THE NEGATED SIDE ON THE FLAT SIDE OF THE OWNER: the negation of the walked side is read as
the negation of its reading, or the side is a Boolean literal. -/
abbrev NegO (w' : World) (fs : List File) (X Tn : Term) : Prop :=
  (∃ b, X = .bool b ∧ Tn = .bool b) ∨
    ∀ n', reading w' (n' + 1) (flatCtx fs) [] (.un .not Tn) =
      .not (reading w' n' (flatCtx fs) [] Tn)

/-- The negation of a side of the owner agrees on the two sides: the reference negates the
reading of the side (`RF.not`, the other mode), the flat side reads the walked negation. -/
theorem negAgreeF {w w' : World} {fs : List File} {c : Ctx} {Inv : St → Prop} {K : Nat}
    (X Tn : Term) (ev neg : Bool) (hF : NegO w' fs X Tn)
    (hAn : RdF w w' fs c Inv K X ev (!neg) Tn) (s t : St) (hss : Inv s) (hst : Inv t)
    (n n' : Nat) (hn : X.depth + K ≤ n) (hn' : Tn.depth + K + 1 ≤ n') (hK : 1 ≤ K) :
    Agree ((RF.not (reading w n c [] X)).rd (modeOf ev neg) s t)
      ((reading w' n' (flatCtx fs) [] (.un .not Tn)).rd (modeOf ev neg) s t) := by
  obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
  rcases hF with ⟨b, rfl, rfl⟩ | hF
  · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have h1 := reading_notBoolV w' n' (flatCtx fs) b (modeOf ev neg) s t
    have h2 := reading_boolV w n c b (swapMode (modeOf ev neg)) s t
    rw [h1]
    simp only [RF.rd, h2]
    exact Agree.rfl
  · rw [hF n']
    simp only [RF.rd]
    have h := hAn s t hss hst n n' hn (by omega)
    rw [modeOf_not] at h
    exact Agree.bind h (fun _ => Agree.rfl)

/-- The depth twin of the negated side of the owner on the flat side. -/
theorem negNdO {w' : World} {fs : List File} {N : Nat} (X Tn : Term)
    (hF : NegO w' fs X Tn) (hSF : SafeN w' (flatCtx fs) (okF fs) N) (K : Nat) (hK : N + 1 ≤ K)
    (hD : ∀ n, Tn.depth + K ≤ n → (reading w' (n + 1) (flatCtx fs) [] Tn).nd)
    (n : Nat) (hn : Tn.depth + K + 1 ≤ n) :
    (reading w' (n + 1) (flatCtx fs) [] (.un .not Tn)).nd := by
  rcases hF with ⟨b, rfl, rfl⟩ | hF
  · exact reading_ndN hSF n (.un .not (.bool b)) [] (by simp only [Term.depth]; omega)
      (by simp only [Term.depth]; decide) rfl
  · rw [hF n]
    simp only [RF.nd]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact hD j (by omega)

/-- A side of the owner, walked at a sign, gives a negated side that `NegO` reads: a literal
stays a literal; a side that is no formula of `Term.s2a` reads a step invariant by name on the
flat side (`NamedF`). -/
theorem negO_of {e : File} {plans : List Plan} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} {W : TW} {K k : Nat} (X : Term) (ev neg : Bool) (hk : 1 ≤ k)
    (hc : X.sideO e plans c π.oki = true) (hX : 3 * X.depth + 2 * K + 3 < 100000)
    (Tn : Term) (hT : tw W k [] [] ev neg (X.fl π.r []) = .ok Tn)
    (hdT : Tn.depth ≤ 3 * X.depth + K)
    (hnm : X.s2a e plans c π.oki = true ∨ NamedF w w' fs c W K X Tn) : NegO w' fs X Tn := by
  by_cases hbl : X.isBoolLit = true
  · cases X with
    | bool b0 =>
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h := tw_bool W j [] [] ev neg b0
      have hb0 : (Term.bool b0).fl π.r [] = .bool b0 := rfl
      rw [hb0, h] at hT
      cases hT
      exact Or.inl ⟨b0, rfl, rfl⟩
    | _ => exact absurd hbl (by simp [Term.isBoolLit])
  · have hs : X.s2a e plans c π.oki = false := by
      have h := hc
      simp only [Term.sideO, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h with h | h
      · exact absurd h hbl
      · exact h
    have hN := hnm.resolve_left (by rw [hs]; exact Bool.false_ne_true)
    refine Or.inr (fun n' => reading_notN w' n' (flatCtx fs) [] _ ?_)
    rw [show deepFuel = 99999 + 1 from rfl, namedT_un]
    exact hN.2.1 99999 (by omega)

/-- THE LEAF OF THE READING OF BOTH SIGNS AT THE OWNER (`==`, `<=>`, `!=` with a side that reads a
step invariant of an instance or a formula of the owner by name), for `tw_ownerF`: from the
results of the walk for the two sides at the two signs, the result for the comparison. The walk
gives `(l && r) || (!ln && !rn)` (`!=`: `(l && !rn) || (!ln && r)`), the reference `RF.sides`
over the readings of the sides; each side agrees at the sign of the place, and its negation
agrees at the other sign (`negAgreeF`). -/
theorem tw_sidesF {e : File} {plans : List Plan} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (W : TW) (N M D K : Nat) (hK1 : 1 ≤ K) (op : Op2) (d : Bool)
    (hop : (op = .eq ∧ d = false) ∨ (op = .iff ∧ d = false) ∨ (op = .ne ∧ d = true))
    (a0 b0 : Term) (k : Nat) (ev neg : Bool)
    (hnb : (a0.s2a e plans c π.oki && b0.s2a e plans c π.oki) = false)
    (hca : a0.sideO e plans c π.oki = true) (hcb : b0.sideO e plans c π.oki = true)
    (hk : 1 ≤ k) (hdd : 3 * (Term.bin op a0 b0).depth + D + 2 * K + 2 < 100000)
    (ha : ResF e plans w w' fs c π W N M D K k a0 ev neg)
    (han : ResF e plans w w' fs c π W N M D K k a0 ev (!neg))
    (hb : ResF e plans w w' fs c π W N M D K k b0 ev neg)
    (hbn : ResF e plans w w' fs c π W N M D K k b0 ev (!neg)) :
    ResF e plans w w' fs c π W N M D K (k + 1) (.bin op a0 b0) ev neg := by
  have hF : deepFuel = 100000 := rfl
  obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga, hfa⟩ := ha
  obtain ⟨Tan, hTan, hdan, hAan, hDan, hnan, hgan, _⟩ := han
  obtain ⟨Tb, hTb, hdb, hAb, hDb, hnb', hgb, hfb⟩ := hb
  obtain ⟨Tbn, hTbn, hdbn, hAbn, hDbn, hnbn, hgbn, _⟩ := hbn
  have e1 : (Term.bin op a0 b0).depth = max a0.depth b0.depth + 1 := rfl
  have hFa : NegO w' fs a0 Tan := negO_of a0 ev (!neg) hk hca (by omega) Tan hTan hdan hnan
  have hFb : NegO w' fs b0 Tbn := negO_of b0 ev (!neg) hk hcb (by omega) Tbn hTbn hdbn hnbn
  have hside : (NamedF w w' fs c W K a0 Ta ∧ NamedF w w' fs c W K a0 Tan ∧
        firstRead W.reads [] (a0.fl π.r []) = true) ∨
      (NamedF w w' fs c W K b0 Tb ∧ NamedF w w' fs c W K b0 Tbn ∧
        firstRead W.reads [] (b0.fl π.r []) = true) := by
    cases hs : a0.s2a e plans c π.oki with
    | false =>
      have hx : ¬ (a0.s2a e plans c π.oki = true) := by rw [hs]; exact Bool.false_ne_true
      exact Or.inl ⟨hna.resolve_left hx, hnan.resolve_left hx, hfa.resolve_left hx⟩
    | true =>
      have hs2 : b0.s2a e plans c π.oki = false := by
        rw [hs, Bool.true_and] at hnb
        exact hnb
      have hx : ¬ (b0.s2a e plans c π.oki = true) := by rw [hs2]; exact Bool.false_ne_true
      exact Or.inr ⟨hnb'.resolve_left hx, hnbn.resolve_left hx, hfb.resolve_left hx⟩
  have hdT := sidesT_depth d Ta Tb Tan Tbn
  have hfr : (firstRead W.reads [] (a0.fl π.r []) || firstRead W.reads [] (b0.fl π.r [])) =
      true := by
    rcases hside with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · rw [h, Bool.true_or]
    · rw [h, Bool.or_true]
  have hNN : NamedF w w' fs c W K (.bin op a0 b0) (sidesT d Ta Tb Tan Tbn) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [namedT_bin]
      rcases hside with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h.1 i (by omega), Bool.true_or]
      · rw [h.1 i (by omega), Bool.or_true]
    · intro j hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 + 1 + 1 := ⟨j - 3, by omega⟩
      cases d <;>
        simp only [sidesT, Bool.false_eq_true, ↓reduceIte, namedT_bin, namedT_un] <;>
        rcases hside with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · rw [h1.2.1 (i + 1) (by omega)]
        simp
      · rw [h1.2.1 (i + 1) (by omega)]
        simp
      · rw [h1.2.1 (i + 1) (by omega)]
        simp
      · rw [h2.2.1 i (by omega)]
        simp
    · rcases hside with ⟨h, _⟩ | ⟨h, _⟩
      · exact h.2.2
      · exact h.2.2
  have hnR := hNN.1 deepFuel (by rw [hF]; omega)
  have hnamF : ((∀ j, 99998 ≤ j → namedT w'.proj j (flatCtx fs).files [] Ta = true) ∧
        (∀ j, 99997 ≤ j → namedT w'.proj j (flatCtx fs).files [] Tan = true)) ∨
      ((∀ j, 99998 ≤ j → namedT w'.proj j (flatCtx fs).files [] Tb = true) ∧
        (∀ j, 99997 ≤ j → namedT w'.proj j (flatCtx fs).files [] Tbn = true)) := by
    rcases hside with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨fun j hj => h1.2.1 j (by omega), fun j hj => h2.2.1 j (by omega)⟩
    · exact Or.inr ⟨fun j hj => h1.2.1 j (by omega), fun j hj => h2.2.1 j (by omega)⟩
  refine ⟨sidesT d Ta Tb Tan Tbn, ?_, by rw [hdT, e1]; omega, ?_,
    fun hSR hSC hSF hM hMb => ⟨fun n hn => ?_, fun n hn => ?_⟩, Or.inr hNN, ⟨?_, ?_⟩,
    Or.inr hfr⟩
  · exact tw_sides W k [] [] ev neg op d hop _ _ Ta Tb Tan Tbn hfr hTa hTb hTan hTbn
  · intro s t hss hst n n' hn hn'
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ j, n' = j + 2 := ⟨n' - 2, by omega⟩
    rw [reading_sidesN w n c [] op d hop a0 b0 hnR,
      reading_sidesT w' n' (flatCtx fs) d _ _ _ _ hnamF]
    have hm := sides_agree d (reading w n c [] a0) (reading w n c [] b0) _ _ _ _ (modeOf ev neg) s t
      (hAa s t hss hst n n' (by omega) (by omega)) (hAb s t hss hst n n' (by omega) (by omega))
      (negAgreeF a0 Tan ev neg hFa hAan s t hss hst n n' (by omega) (by omega) hK1)
      (negAgreeF b0 Tbn ev neg hFb hAbn s t hss hst n n' (by omega) (by omega) hK1)
    cases d <;> exact hm
  · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [reading_sidesN w (n + 1) c [] op d hop a0 b0 hnR]
    exact sides_nd d _ _ ((hDa hSR hSC hSF hM hMb).1 n (by omega))
      ((hDb hSR hSC hSF hM hMb).1 n (by omega))
  · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
    show (reading w' (n + 1 + 2) (flatCtx fs) [] (sidesT d Ta Tb Tan Tbn)).nd
    rw [reading_sidesT w' (n + 1) (flatCtx fs) d _ _ _ _ hnamF]
    have hK' : N + 1 ≤ N + M + D + K := by omega
    have nA := negNdO a0 Tan hFa hSF _ hK'
      (fun j hj => (hDan hSR hSC hSF hM hMb).2 j (by omega)) n (by omega)
    have nB := negNdO b0 Tbn hFb hSF _ hK'
      (fun j hj => (hDbn hSR hSC hSF hM hMb).2 j (by omega)) n (by omega)
    have lA := (hDa hSR hSC hSF hM hMb).2 n (by omega)
    have lB := (hDb hSR hSC hSF hM hMb).2 n (by omega)
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, RF.nd] <;>
      exact ⟨⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩⟩
  · rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [signErr_sides _ _ _ _ a0 b0 (by simp) hnR, hga.1, hgb.1] <;> rfl
  · have hl := hga.2
    have hr' := hgb.2
    have hln := (signErr_not _ _ _ _).trans hgan.2
    have hrn := (signErr_not _ _ _ _).trans hgbn.2
    cases d
    · exact signErr_conn _ _ _ .or (Or.inr (Or.inl rfl)) _ _
        (signErr_conn _ _ _ .and (Or.inl rfl) _ _ hl hr')
        (signErr_conn _ _ _ .and (Or.inl rfl) _ _ hln hrn)
    · exact signErr_conn _ _ _ .or (Or.inr (Or.inl rfl)) _ _
        (signErr_conn _ _ _ .and (Or.inl rfl) _ _ hl hrn)
        (signErr_conn _ _ _ .and (Or.inl rfl) _ _ hln hr')

/-- THE READING OF A WALKED FORMULA OF THE OWNER THAT READS FORMULAS OF THE OWNER BY NAME
(`tw_ownerF`), for a formula of `Term.s2f` of the entry: a formula of `Term.s2o`
(`tw_ownerN`), the name of a formula of the owner (`formO`: K3 and K4 with no chain), and `!`,
`&&`, `||`, `=>` over them, and the name of an alias of such a formula (`aliasO`, the chain `r { q }`:
`tw_aliasLeaf`). At an angle place the walk writes the walked body of the formula in
the place of its name, and the reference reads the name as the reading of its body at that
place (`declared_entry_angle`). At a framed place the walk leaves the name; the flat module
declares the name with the body walked at a framed place, and on the two sides the name is
"no state changes, or the body, framed" (`declared_entry_framed`). `Mf` bounds the depth of
the body of a formula and `K` is the room for it. -/
theorem tw_ownerF {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (N M D Mf K : Nat) (hD : ∀ pl, pl ∈ plans → pl.file.states.length ≤ D)
    (hMf : ∀ x q, (entryCtxOf e).find x = .prop q → q.body.depth ≤ Mf)
    (hK : Mf + D + 11 ≤ K)
    (w w' : World) (fs : List File) (c : Ctx) (π : Pass) (W : TW)
    (ew : w = refWorld p e plans) (ew' : w' = flatWorld p e plans)
    (efs : fs = [flatOf true {} p e plans]) (ec : c = entryCtxOf e)
    (eπ : π = entryPass e plans) (eW : W = entryW plans e) :
    ∀ (tm : Term) (ev neg : Bool) (k : Nat),
      (∀ z, z ∈ tm.binders → π.B z) → tm.s2f e plans c π.oki = true → tm.depth + K < k →
      3 * tm.depth + D + 2 * K + 2 < 100000 →
      ∃ T, tw W k [] [] ev neg (tm.fl π.r []) = .ok T ∧
        T.depth ≤ 3 * tm.depth + K ∧
        RdF w w' fs c (InvS1 e plans) K tm ev neg T ∧
        NdPF e plans w w' fs c π.oki N M D K tm T ∧
        (tm.s2a e plans c π.oki = true ∨ NamedF w w' fs c W K tm T) ∧
        SgO w w' fs c tm T ∧
        (tm.s2a e plans c π.oki = true ∨ firstRead W.reads [] (tm.fl π.r []) = true) := by
  have hF : deepFuel = 100000 := rfl
  have hfT : twFuel = 100000 := rfl
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨hfN, heN⟩, _⟩, _⟩, _⟩ := hn'
  have hPN : ((flatOf true {} p e plans).props.map (·.name)).Nodup :=
    nodup_right _ _ (nodup_left _ _ (nodup_left _ _ hfN))
  rw [flat_prop_names] at hPN
  have hdis := (List.nodup_append.mp hPN).2.2
  have hk0 : Known e plans (entryCtxOf e) (entryPass e plans) := Or.inl ⟨rfl, rfl⟩
  have hr0 := known_ren hk0
  have hbase : ∀ (tm : Term) (ev neg : Bool) (k : Nat),
      (∀ z, z ∈ tm.binders → π.B z) → tm.s2o e plans c π.oki = true → tm.depth + K < k →
      3 * tm.depth + D + 2 * K + 2 < 100000 →
      ∃ T, tw W k [] [] ev neg (tm.fl π.r []) = .ok T ∧
        T.depth ≤ 3 * tm.depth + K ∧
        RdF w w' fs c (InvS1 e plans) K tm ev neg T ∧
        NdPF e plans w w' fs c π.oki N M D K tm T ∧
        (tm.s2a e plans c π.oki = true ∨ NamedF w w' fs c W K tm T) ∧
        SgO w w' fs c tm T ∧
        (tm.s2a e plans c π.oki = true ∨ firstRead W.reads [] (tm.fl π.r []) = true) := by
    intro tm ev neg k hb hs hd hdd
    obtain ⟨T, hT, hdT, hRd, hNd, hnm, hsg⟩ := tw_ownerN hplan hn hS N M D hD w w' fs c π W ew ew'
      efs ec eπ eW tm ev neg k [] hb hs (by omega) (by omega)
    refine ⟨T, hT, by omega, ?_, ?_, ?_, hsg, ?_⟩
    · intro s t hs' ht' n n' hn1 hn2
      exact hRd s t hs' ht' n n' (by omega) (by omega)
    · intro hSR hSC hSF hM hMb
      obtain ⟨h1, h2⟩ := hNd hSR hSC hSF hM hMb
      exact ⟨fun n hn1 => h1 n (by omega), fun n hn1 => h2 n (by omega)⟩
    · rcases hnm with h | h
      · exact Or.inl h
      · exact Or.inr ⟨fun j hj => h.1 j (by omega), fun j hj => h.2.1 j (by omega), h.2.2.1⟩
    · cases hs2 : tm.s2a e plans c π.oki with
      | true => exact Or.inl rfl
      | false =>
        refine Or.inr ?_
        subst ec
        subst eπ
        subst eW
        exact firstRead_s2o hplan hn hS D hD (by omega) tm hs hs2
  intro tm
  induction tm with
  | ref path x primed =>
    intro ev neg k hb hw hd hdd
    by_cases hB : (Term.ref path x primed).s2o e plans c π.oki = true
    · exact hbase _ ev neg k hb hB hd hdd
    · have hw' : ((Term.ref path x primed).s2o e plans c π.oki ||
          (path.isEmpty && !primed && (formO e plans x || aliasO e plans x))) = true := hw
      have hw2 : (path.isEmpty && !primed && (formO e plans x || aliasO e plans x)) = true := by
        rcases (Bool.or_eq_true _ _).mp hw' with h | h
        · exact absurd h hB
        · exact h
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', Bool.or_eq_true] at hw2
      obtain ⟨⟨hpth, hprm⟩, hfo⟩ := hw2
      subst hpth
      subst hprm
      subst ew
      subst ew'
      subst efs
      subst ec
      subst eπ
      subst eW
      have e0 : (Term.ref ([] : Path) x false).depth = 0 := rfl
      rw [show (Term.ref ([] : Path) x false).fl (entryPass e plans).r [] = .ref [] x false from rfl]
      rcases hfo with hfo | hal
      · obtain ⟨T, hT, hdT, hRd, hNd, hNm, hsg, _, hany⟩ := tw_formLeaf hplan hn hS N M D Mf K
          hD hMf (by omega) x ev neg k [] rfl hfo (by omega) (by omega)
        obtain ⟨q, hfq, hkq, _, _⟩ := formO_parts hfo
        obtain ⟨hq, hname⟩ := find_prop e x q hfq
        have ht := owner_table (p := p) hn q hq hkq (hany q hfq)
        rw [hname] at ht
        exact ⟨T, hT, by omega, hRd, hNd, Or.inr hNm, hsg,
          Or.inr (firstRead_lookup _ x (by rw [ht]; rfl))⟩
      · obtain ⟨T, hT, hdT, hRd, hNd, hNm, hsg, hlk⟩ := tw_aliasLeaf hplan hn hS N M D Mf K hD
          hMf hK x ev neg k hal (by omega) (by omega)
        exact ⟨T, hT, by omega, hRd, hNd, Or.inr hNm, hsg, Or.inr (firstRead_lookup _ x hlk)⟩
  | un op a0 ih =>
    intro ev neg k hb hw hd hdd
    cases op with
    | neg => exact hbase _ ev neg k hb hw hd hdd
    | not =>
      by_cases hB : (Term.un .not a0).s2o e plans c π.oki = true
      · exact hbase _ ev neg k hb hB hd hdd
      · have hw' : ((Term.un .not a0).s2o e plans c π.oki || a0.s2f e plans c π.oki) = true := hw
        have hwa : a0.s2f e plans c π.oki = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have e1 : (Term.un Op1.not a0).depth = a0.depth + 1 := rfl
        have hba : ∀ z, z ∈ a0.binders → π.B z :=
          fun z hz => hb z (by simpa [Term.binders] using hz)
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga, hfa7⟩ :=
          ih ev (!neg) k hba hwa (by omega) (by omega)
        have e2 : (Term.un Op1.not Ta).depth = Ta.depth + 1 := rfl
        have hNa : NamedF w w' fs c W K (a0) (Ta) := by
          rcases hna with h | h
          · exact absurd (show (Term.un .not a0).s2o e plans c π.oki = true by
            simp only [Term.s2o, Term.s2a, h, Bool.true_or, Bool.or_true]) hB
          · exact h
        have hNN : NamedF w w' fs c W K (Term.un .not a0) (Term.un .not Ta) := namedF_not a0 Ta hNa
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2.1 deepFuel (by rw [hF]; omega)
        refine ⟨.un .not Ta, ?_, ?_, ?_, fun hSR hSC hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgO_not a0 Ta hga, fr7_not W.reads _ _ _ (fun h => by
            simp only [Term.s2a, h, Bool.or_true]) hfa7⟩
        · simp only [Term.fl, tw, hTa]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.un .not a0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) [] (.un .not Ta)).rd (modeOf ev neg) s t)
          rw [reading_notN w n c [] a0 hnR, reading_notN w' n' (flatCtx fs) [] _ hnF]
          simp only [RF.rd]
          have h := hAa s t hss hst n n' (by omega) (by omega)
          rw [modeOf_not] at h
          exact Agree.bind h (fun _ => Agree.rfl)
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_notN w (n + 1) c [] a0 hnR]
          simp only [RF.nd]
          exact (hDa hSR hSC hSF hM hMb).1 n (by omega)
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_notN w' (n + 1) (flatCtx fs) [] _ hnF]
          simp only [RF.nd]
          exact (hDa hSR hSC hSF hM hMb).2 n (by omega)
  | bin op a0 b0 iha ihb =>
    intro ev neg k hb hw hd hdd
    have hba : ∀ z, z ∈ a0.binders → π.B z :=
      fun z hz => hb z (by simp [Term.binders, hz])
    have hbb : ∀ z, z ∈ b0.binders → π.B z :=
      fun z hz => hb z (by simp [Term.binders, hz])
    have e1 : (Term.bin op a0 b0).depth = max a0.depth b0.depth + 1 := rfl
    by_cases hB : (Term.bin op a0 b0).s2o e plans c π.oki = true
    · exact hbase _ ev neg k hb hB hd hdd
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hsdF : ∀ d : Bool,
          ((op = .eq ∧ d = false) ∨ (op = .iff ∧ d = false) ∨ (op = .ne ∧ d = true)) →
          (a0.s2f e plans c π.oki && b0.s2f e plans c π.oki && a0.sideO e plans c π.oki &&
            b0.sideO e plans c π.oki && !(a0.s2a e plans c π.oki && b0.s2a e plans c π.oki)) =
            true →
          ResF e plans w w' fs c π W N M D K (k + 1) (.bin op a0 b0) ev neg := by
        intro d hop hw2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw2
        obtain ⟨⟨⟨⟨hwa, hwb⟩, hca⟩, hcb⟩, hnb⟩ := hw2
        exact tw_sidesF W N M D K (by omega) op d hop a0 b0 k ev neg hnb hca hcb (by omega) hdd
          (iha ev neg k hba hwa (by omega) (by omega))
          (iha ev (!neg) k hba hwa (by omega) (by omega))
          (ihb ev neg k hbb hwb (by omega) (by omega))
          (ihb ev (!neg) k hbb hwb (by omega) (by omega))
      have pick : ∀ x y : Bool, (x || y) = true → ¬ (x = true) → y = true := by
        intro x y h hx
        rcases (Bool.or_eq_true _ _).mp h with h1 | h1
        · exact absurd h1 hx
        · exact h1
      cases op with
      | eq => exact hsdF false (Or.inl ⟨rfl, rfl⟩) (pick _ _ hw hB)
      | iff => exact hsdF false (Or.inr (Or.inl ⟨rfl, rfl⟩)) (pick _ _ hw hB)
      | ne => exact hsdF true (Or.inr (Or.inr ⟨rfl, rfl⟩)) (pick _ _ hw hB)
      | and =>
        have hw' : ((Term.bin .and a0 b0).s2o e plans c π.oki ||
            (a0.s2f e plans c π.oki && b0.s2f e plans c π.oki)) = true := hw
        have hw2 : (a0.s2f e plans c π.oki && b0.s2f e plans c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        simp only [Bool.and_eq_true] at hw2
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga, hfa7⟩ :=
          iha ev neg k hba hw2.1 (by omega) (by omega)
        obtain ⟨Tb, hTb, hdb, hAb, hDb, hnb, hgb, hfb7⟩ :=
          ihb ev neg k hbb hw2.2 (by omega) (by omega)
        have e2 : (Term.bin Op2.and Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
        have hNN : NamedF w w' fs c W K (Term.bin .and a0 b0) (Term.bin .and Ta Tb) := by
          refine namedF_bin .and a0 b0 Ta Tb ?_
          rcases hna with h1 | h1
          · rcases hnb with h2 | h2
            · exfalso
              apply hB
              simp only [Term.s2o, Term.s2a, h1, h2, Bool.and_self, Bool.true_or, Bool.or_true]
            · exact Or.inr h2
          · exact Or.inl h1
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2.1 deepFuel (by rw [hF]; omega)
        refine ⟨.bin .and Ta Tb, ?_, ?_, ?_, fun hSR hSC hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgO_bin .and (Or.inl rfl) a0 b0 Ta Tb hga hgb,
          fr7_bin W.reads .and _ _ _ _ _ (fun h1 h2 => by
            simp only [Term.s2a, h1, h2, Bool.and_self, Bool.or_true]) hfa7 hfb7⟩
        · simp only [Term.fl, tw, hTa, hTb]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.bin .and a0 b0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) [] (.bin .and Ta Tb)).rd (modeOf ev neg) s t)
          rw [reading_andN w n c [] a0 b0 hnR, reading_andN w' n' (flatCtx fs) [] _ _ hnF]
          simp only [RF.rd]
          exact Agree.bind (hAa s t hss hst n n' (by omega) (by omega))
            (fun x => AgreeR.cond x (hAb s t hss hst n n' (by omega) (by omega)) Agree.rfl)
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_andN w (n + 1) c [] a0 b0 hnR]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).1 n (by omega),
            (hDb hSR hSC hSF hM hMb).1 n (by omega)⟩
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_andN w' (n + 1) (flatCtx fs) [] _ _ hnF]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).2 n (by omega),
            (hDb hSR hSC hSF hM hMb).2 n (by omega)⟩
      | or =>
        have hw' : ((Term.bin .or a0 b0).s2o e plans c π.oki ||
            (a0.s2f e plans c π.oki && b0.s2f e plans c π.oki)) = true := hw
        have hw2 : (a0.s2f e plans c π.oki && b0.s2f e plans c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        simp only [Bool.and_eq_true] at hw2
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga, hfa7⟩ :=
          iha ev neg k hba hw2.1 (by omega) (by omega)
        obtain ⟨Tb, hTb, hdb, hAb, hDb, hnb, hgb, hfb7⟩ :=
          ihb ev neg k hbb hw2.2 (by omega) (by omega)
        have e2 : (Term.bin Op2.or Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
        have hNN : NamedF w w' fs c W K (Term.bin .or a0 b0) (Term.bin .or Ta Tb) := by
          refine namedF_bin .or a0 b0 Ta Tb ?_
          rcases hna with h1 | h1
          · rcases hnb with h2 | h2
            · exfalso
              apply hB
              simp only [Term.s2o, Term.s2a, h1, h2, Bool.and_self, Bool.true_or, Bool.or_true]
            · exact Or.inr h2
          · exact Or.inl h1
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2.1 deepFuel (by rw [hF]; omega)
        refine ⟨.bin .or Ta Tb, ?_, ?_, ?_, fun hSR hSC hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgO_bin .or (Or.inr (Or.inl rfl)) a0 b0 Ta Tb hga hgb,
          fr7_bin W.reads .or _ _ _ _ _ (fun h1 h2 => by
            simp only [Term.s2a, h1, h2, Bool.and_self, Bool.or_true]) hfa7 hfb7⟩
        · simp only [Term.fl, tw, hTa, hTb]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.bin .or a0 b0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) [] (.bin .or Ta Tb)).rd (modeOf ev neg) s t)
          rw [reading_orN w n c [] a0 b0 hnR, reading_orN w' n' (flatCtx fs) [] _ _ hnF]
          simp only [RF.rd]
          exact Agree.bind (hAa s t hss hst n n' (by omega) (by omega))
            (fun x => AgreeR.cond x Agree.rfl (hAb s t hss hst n n' (by omega) (by omega)))
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_orN w (n + 1) c [] a0 b0 hnR]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).1 n (by omega),
            (hDb hSR hSC hSF hM hMb).1 n (by omega)⟩
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_orN w' (n + 1) (flatCtx fs) [] _ _ hnF]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).2 n (by omega),
            (hDb hSR hSC hSF hM hMb).2 n (by omega)⟩
      | imp =>
        have hw' : ((Term.bin .imp a0 b0).s2o e plans c π.oki ||
            (a0.s2f e plans c π.oki && b0.s2f e plans c π.oki)) = true := hw
        have hw2 : (a0.s2f e plans c π.oki && b0.s2f e plans c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        simp only [Bool.and_eq_true] at hw2
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga, hfa7⟩ :=
          iha ev (!neg) k hba hw2.1 (by omega) (by omega)
        obtain ⟨Tb, hTb, hdb, hAb, hDb, hnb, hgb, hfb7⟩ :=
          ihb ev neg k hbb hw2.2 (by omega) (by omega)
        have e2 : (Term.bin Op2.imp Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
        have hNN : NamedF w w' fs c W K (Term.bin .imp a0 b0) (Term.bin .imp Ta Tb) := by
          refine namedF_bin .imp a0 b0 Ta Tb ?_
          rcases hna with h1 | h1
          · rcases hnb with h2 | h2
            · exfalso
              apply hB
              simp only [Term.s2o, Term.s2a, h1, h2, Bool.and_self, Bool.true_or, Bool.or_true]
            · exact Or.inr h2
          · exact Or.inl h1
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2.1 deepFuel (by rw [hF]; omega)
        refine ⟨.bin .imp Ta Tb, ?_, ?_, ?_, fun hSR hSC hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgO_bin .imp (Or.inr (Or.inr rfl)) a0 b0 Ta Tb hga hgb,
          fr7_bin W.reads .imp _ _ _ _ _ (fun h1 h2 => by
            simp only [Term.s2a, h1, h2, Bool.and_self, Bool.or_true]) hfa7 hfb7⟩
        · simp only [Term.fl, tw, hTa, hTb]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.bin .imp a0 b0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) [] (.bin .imp Ta Tb)).rd (modeOf ev neg) s t)
          rw [reading_impN w n c [] a0 b0 hnR, reading_impN w' n' (flatCtx fs) [] _ _ hnF]
          simp only [RF.rd]
          have h := hAa s t hss hst n n' (by omega) (by omega)
          rw [modeOf_not] at h
          exact Agree.bind (Agree.bind h (fun _ => Agree.rfl))
            (fun x => AgreeR.cond x Agree.rfl (hAb s t hss hst n n' (by omega) (by omega)))
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_impN w (n + 1) c [] a0 b0 hnR]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).1 n (by omega),
            (hDb hSR hSC hSF hM hMb).1 n (by omega)⟩
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_impN w' (n + 1) (flatCtx fs) [] _ _ hnF]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSC hSF hM hMb).2 n (by omega),
            (hDb hSR hSC hSF hM hMb).2 n (by omega)⟩
      | _ => exact absurd hw hB
  | _ =>
    intro ev neg k hb hw hd hdd
    exact hbase _ ev neg k hb hw hd hdd

/-! ## The check on a property of the owner, and its flat property -/

/-- THE PROPERTIES OF THE OWNER OF STAGE S2 THAT READ A STEP INVARIANT OF AN INSTANCE: a
temporal property of the entry whose body is a formula of `Term.s2f` (a read `a.P`, the name
of a formula of the owner, `!`, `&&`, `||`, `=>`) and no term of the wider stage (such a term
is in `propS2`), with a decidable bound on its depth (`ownK`); the goal is a term of stage S1
with no primed name. -/
def ownS (e : File) (plans : List Plan) (pr : Property) : Bool :=
  (match pr.kind with
    | .temporal _ =>
      pr.body.s2f e plans (entryCtxOf e) (entryOki plans) &&
        !pr.body.s2a e plans (entryCtxOf e) (entryOki plans) &&
        decide (3 * pr.body.depth + 2 * ownK e plans + (layS1 e plans).length + 4 ≤ 100000)
    | _ => false) &&
    pr.goal.s1 (okW (entryCtxOf e) (entryOki plans)) [] && !pr.goal.hasPrime

/-- What `ownS` says. -/
theorem ownS_parts {e : File} {plans : List Plan} {pr : Property} (h : ownS e plans pr = true) :
    ∃ sh, pr.kind = .temporal sh ∧
      pr.body.s2f e plans (entryCtxOf e) (entryOki plans) = true ∧
      pr.body.s2a e plans (entryCtxOf e) (entryOki plans) = false ∧
      3 * pr.body.depth + 2 * ownK e plans + (layS1 e plans).length + 4 ≤ 100000 ∧
      pr.goal.s1 (okW (entryCtxOf e) (entryOki plans)) [] = true ∧ pr.goal.hasPrime = false := by
  simp only [ownS, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hk, hgs⟩, hgp⟩ := h
  cases hkk : pr.kind with
  | temporal sh =>
    rw [hkk] at hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk
    exact ⟨sh, rfl, hk.1.1, hk.1.2, hk.2, hgs, hgp⟩
  | invariant =>
    rw [hkk] at hk
    cases hk
  | reach =>
    rw [hkk] at hk
    cases hk
  | refused r =>
    rw [hkk] at hk
    cases hk

/-- THE CHECK "NO STATIC REFUSAL ON EITHER SIDE": the property of the entry or of a plain copy
has no read with no sign (`signRefusal`) in the project, and its flat property has none in the
flat project. The check reads the entry and the plans from the project. The program
`talia-ref --stage` counts with it (`s2nosg`); for a property of stage S2 the fact is proved
(`sign_copy`, `sign_entry`, `sign_owner`, `Stage2Jobs.lean`). -/
def sgChk (p : Project) (c : Ctx) (pr : Property) : Bool :=
  match p.files.filter (·.name == p.entry) with
  | [e] =>
    (match plan p e with
      | .ok plans =>
        (signRefusal p c.files pr).isNone &&
          (match c.path with
            | [] =>
              (signRefusal { files := [flatOf true {} p e plans], entry := e.name }
                [flatOf true {} p e plans] (entryProp plans e pr)).isNone
            | [(a, none)] =>
              plans.all (fun pl => pl.inst.name != a ||
                (signRefusal { files := [flatOf true {} p e plans], entry := e.name }
                  [flatOf true {} p e plans] (instProp pl pr)).isNone)
            | _ => false)
      | .error _ => false)
  | _ => false

/-- What `sgChk` says for a property of the entry. -/
theorem sgChk_entry {p : Project} {e : File} {plans : List Plan}
    (he : p.files.filter (·.name == p.entry) = [e]) (hplan : plan p e = .ok plans)
    (pr : Property) (h : sgChk p (entryCtxOf e) pr = true) :
    signRefusal p (entryCtxOf e).files pr = none ∧
      signRefusal { files := [flatOf true {} p e plans], entry := e.name }
        [flatOf true {} p e plans] (entryProp plans e pr) = none := by
  simp only [sgChk, he, hplan, entryCtxOf, Ctx.path, Bool.and_eq_true,
    Option.isNone_iff_eq_none] at h
  exact h

/-- What `sgChk` says for a property of a plain copy. -/
theorem sgChk_copy {p : Project} {e : File} {plans : List Plan}
    (he : p.files.filter (·.name == p.entry) = [e]) (hplan : plan p e = .ok plans)
    (pl : Plan) (hpl : pl ∈ plans) (pr : Property) (h : sgChk p (copyCtx e pl) pr = true) :
    signRefusal p (copyCtx e pl).files pr = none ∧
      signRefusal { files := [flatOf true {} p e plans], entry := e.name }
        [flatOf true {} p e plans] (instProp pl pr) = none := by
  simp only [sgChk, he, hplan, copyCtx, Ctx.path, Bool.and_eq_true,
    Option.isNone_iff_eq_none, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, ?_⟩
  rcases h.2 pl hpl with h1 | h1
  · exact absurd rfl h1
  · exact h1

/-- THE FLAT PROPERTY OF A TEMPORAL PROPERTY OF THE OWNER WHOSE BODY READS A STEP INVARIANT OF
AN INSTANCE (`ownS`): the body is the walked term `Tb` of the body after the rename of the
owner; `Tb` has the reading of the reference at the place of the shape (`RdF`); the two
readings do not end at the depth bound in safe contexts (`NdPF`); and the two bodies read a
step invariant by name (`NamedF`). The goal reads no step and stays. -/
theorem entryProp_owner {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (pr : Property) (hpr : pr ∈ e.props) (sh : TShape)
    (hk : pr.kind = .temporal sh)
    (hso : pr.body.s2f e plans (entryCtxOf e) (entryOki plans) = true)
    (hnb : pr.body.s2a e plans (entryCtxOf e) (entryOki plans) = false)
    (hdep : 3 * pr.body.depth + 2 * ownK e plans + (layS1 e plans).length + 4 ≤ 100000)
    (hgs : pr.goal.s1 (okW (entryCtxOf e) (entryOki plans)) [] = true) (N M : Nat) :
    ∃ Tb, entryProp plans e pr =
        { name := pr.name, kind := pr.kind, body := Tb, goal := (entryPropS plans pr).goal } ∧
      Tb.depth ≤ 3 * pr.body.depth + ownK e plans ∧
      RdF (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans] (entryCtxOf e)
        (InvS1 e plans) (ownK e plans) pr.body (shapePlace sh).1.1 (shapePlace sh).1.2 Tb ∧
      NdPF e plans (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) (entryOki plans) N M (layS1 e plans).length (ownK e plans) pr.body Tb ∧
      NamedF (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) (entryW plans e) (ownK e plans) pr.body Tb ∧
      SgO (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (entryCtxOf e) pr.body Tb := by
  have hk0 : Known e plans (entryCtxOf e) (entryPass e plans) := Or.inl ⟨rfl, rfl⟩
  have hc := flatten_copy hplan hn hS (plan_closed hplan) _ _ hk0
  have hfN : (flatOf true {} p e plans).allNames.Nodup := by
    have h := hn
    simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1
  have hb : ∀ z, z ∈ pr.body.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_left _ hz)
  have hbg : ∀ z, z ∈ pr.goal.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_right _ hz)
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
    fun z hz => by simp [keys] at hz
  have hf : twFuel = 100000 := rfl
  have hr0 := known_ren hk0
  have hdB : (entryPropS plans pr).body.depth = pr.body.depth := depth_fl _ hr0 pr.body []
  have hKe : ownK e plans = propMax e + (layS1 e plans).length + 11 := rfl
  obtain ⟨Tb, hTb, hdT, hRd, hNd, hnm, hsg, _⟩ := tw_ownerF hplan hn hS N M (layS1 e plans).length
    (propMax e) (ownK e plans) (fun pl hpl => lay_len e plans pl hpl)
    (fun x q hq => le_propMax (find_prop e x q hq).1) (by rw [hKe]; omega)
    _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl pr.body
    (shapePlace sh).1.1 (shapePlace sh).1.2 (twFuel + (entryPropS plans pr).body.depth) hb hso
    (by rw [hdB, hf]; omega) (by omega)
  have hNN : NamedF (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
      (entryCtxOf e) (entryW plans e) (ownK e plans) pr.body Tb := by
    rcases hnm with h | h
    · exact Bool.noConfusion (h.symm.trans hnb)
    · exact h
  have hTg : (pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r [] =
      (entryPropS plans pr).goal := by
    show (pr.goal.bp id []).fl _ [] = _
    rw [term_bp_id]
    rfl
  have hTG : ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true :=
    (tr_s1 hc pr.goal [] hnil hbg hgs).1
  rw [hTg] at hTG
  have hg : ∀ ev neg, tw (entryW plans e) (twFuel + (entryPropS plans pr).goal.depth) [] [] ev neg
      (entryPropS plans pr).goal = .ok (entryPropS plans pr).goal :=
    fun ev neg => tw_owner (entryW plans e) rfl _ (entryW_okA hfN) (entryPropS plans pr).goal _
      [] [] ev neg (s1_wideX (s1_wide hTG)) (by rw [hf]; omega)
  have hb' : tw (entryW plans e) (twFuel + (entryPropS plans pr).body.depth) [] []
      (shapePlace sh).1.1 (shapePlace sh).1.2 (entryPropS plans pr).body = .ok Tb := hTb
  have hk' : (entryPropS plans pr).kind = .temporal sh := hk
  have hE0 : entryProp plans e pr = twProp (entryW plans e) (entryPropS plans pr) := by
    unfold entryProp
    rw [if_neg (by rw [hNN.2.2]; exact Bool.false_ne_true), hk]
  refine ⟨Tb, ?_, hdT, hRd, hNd, hNN, hsg⟩
  rw [hE0]
  unfold twProp
  split
  · rename_i sh' heq
    have hsh : sh' = sh := PropKind.temporal.inj (heq.symm.trans hk')
    subst hsh
    dsimp only
    rw [hb', hg]
    rfl
  · rename_i hne
    exact absurd hk' (hne sh)

end Talia.Ref
