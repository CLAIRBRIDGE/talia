import Talia.Ref.System

/-!
# Stage S1: the fair actions of the flat project

The flat project renames the fair line `fair a.go` of a plain instance to the fair line
`a__go` (`entryFile`, the field `fairs`). The fair actions of a model are `fairUnits`: the
step names on the steps of the graph that a fair line matches. `units_s1` states: for a
project of stage S1 whose fair lines name actions that exist (`stageFair`), the fair actions
of the flat model are the fair actions of the reference under their flat names, and the map
of the step names (`mapLabel`) is injective on the step names of the reference. This is the
hypothesis `hu` of `verdictOf_agree` (`Graph.lean`).

The parts:

1. `exec_lab`, `explore_lab`: each step name of the reachable graph names an action of the
   entry or an action of the module of a plain instance (`actS1`);
2. `act_key`: two such step names with one flat name are one step name (the names of the
   flat file are distinct);
3. `fair_match`: a fair line that passes the check matches a step name exactly when its flat
   line matches the flat step name;
4. `units_edges`: the fold of `fairUnits` over the flat steps is the map of the fold over
   the steps of the reference.
-/

namespace Talia.Ref

/-! ## The check on the fair lines -/

/-- The check on one fair line. A line with no path names an action of the entry. A line
`fair a.go` names a plain instance and an action of its module. A line with another path (an
index, two instances) matches no step of a model of stage S1 on either side, so it passes. -/
def fairOk (e : File) (plans : List Plan) (f : Fair) : Bool :=
  match f.path with
  | [] => e.actions.any (·.name == f.name)
  | [⟨a, none⟩] =>
    plans.any (fun pl => pl.inst.name == a && pl.file.actions.any (·.name == f.name))
  | _ => true

/-- THE CHECK ON THE FAIR LINES of the entry: each fair line names an action that exists.
`namesOk` checks only the declared names; a fair line may name no declaration, and then its
flat name may be the flat name of another action (`a.b__go` and the action `go` of the
instance `a__b`). -/
def stageFair (e : File) (plans : List Plan) : Bool := e.fairs.all (fairOk e plans)

/-- The fair line of the flat file (`entryFile`, the field `fairs`). -/
def flatFair (f : Fair) : Fair :=
  match f.path with
  | [⟨a, none⟩] => { path := [], name := flatName a f.name, args := f.args }
  | _ => f

/-- The fair lines of the flat file are the flat fair lines of the entry. -/
theorem flat_fairs (p : Project) (e : File) (plans : List Plan) :
    (flatOf true {} p e plans).fairs = e.fairs.map flatFair := rfl

/-! ## The actions of the model -/

/-- The actions of the model at stage S1, each with the path of its copy: the actions of the
entry, then the actions of the module of each plain instance. -/
def actS1 (e : File) (plans : List Plan) : List (IPath × String) :=
  e.actions.map (fun a => (([] : IPath), a.name)) ++
    plans.flatMap (fun pl => pl.file.actions.map (fun a => ([(pl.inst.name, none)], a.name)))

/-- A step name of stage S1: the name of an action of the entry, or of an action of the
module of a plain instance, with the path of the copy. -/
def GoodL (e : File) (plans : List Plan) (l : Label) : Prop := (l.1, l.2.1) ∈ actS1 e plans

/-- The right part of a list with distinct entries. -/
theorem nodup_right {α : Type} : ∀ (l1 l2 : List α), (l1 ++ l2).Nodup → l2.Nodup
  | [], _, h => h
  | _ :: l1, l2, h => by
    simp only [List.cons_append, List.nodup_cons] at h
    exact nodup_right l1 l2 h.2

/-- The path of an action of the model: no path, or one plain instance. -/
theorem act_shape {e : File} {plans : List Plan} {s : IPath × String}
    (h : s ∈ actS1 e plans) : s.1 = [] ∨ ∃ a, s.1 = [(a, none)] := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    exact Or.inl rfl
  · obtain ⟨pl, _, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2
    exact Or.inr ⟨pl.inst.name, rfl⟩

/-- The flat names of the actions of the model are distinct: they are the names of the
actions of the flat file. -/
theorem act_nodup (p : Project) (e : File) (plans : List Plan)
    (hfN : (flatOf true {} p e plans).allNames.Nodup) :
    ((actS1 e plans).map (fun s => fl2 s.1 s.2)).Nodup := by
  have h0 : (actS1 e plans).map (fun s => fl2 s.1 s.2) =
      (flatOf true {} p e plans).actions.map (·.name) := by
    simp [actS1, flatOf, assemble, entryFile, instFile, bpFile, bpAction, fl2, List.map_flatMap,
      List.flatMap_map, Function.comp_def]
  rw [h0]
  exact nodup_right _ _ (nodup_left _ _ (nodup_left _ _ (nodup_left _ _ (nodup_left _ _
    (nodup_left _ _ hfN)))))

/-- TWO ACTIONS OF THE MODEL WITH ONE FLAT NAME ARE ONE ACTION. -/
theorem act_key (p : Project) {e : File} {plans : List Plan}
    (hfN : (flatOf true {} p e plans).allNames.Nodup) {s s' : IPath × String}
    (h : s ∈ actS1 e plans) (h' : s' ∈ actS1 e plans) (hk : fl2 s.1 s.2 = fl2 s'.1 s'.2) :
    s = s' :=
  inj_of_nodup (fun s : IPath × String => fl2 s.1 s.2) _ (act_nodup p e plans hfN) s s' h h' hk

/-- THE MAP OF THE STEP NAMES IS INJECTIVE on the step names of stage S1. -/
theorem mapLabel_inj (p : Project) {e : File} {plans : List Plan}
    (hfN : (flatOf true {} p e plans).allNames.Nodup) (a b : Label) (ha : GoodL e plans a)
    (hb : GoodL e plans b) (h : mapLabel a = mapLabel b) : a = b := by
  obtain ⟨ap, ax, aa⟩ := a
  obtain ⟨bp, bx, ba⟩ := b
  have ha' : (ap, ax) ∈ actS1 e plans := ha
  have hb' : (bp, bx) ∈ actS1 e plans := hb
  have h' : (([] : IPath), fl2 ap ax, aa) = ([], fl2 bp bx, ba) := h
  have h1 : fl2 ap ax = fl2 bp bx := (Prod.mk.inj (Prod.mk.inj h').2).1
  have h2 : aa = ba := (Prod.mk.inj (Prod.mk.inj h').2).2
  have h3 : (ap, ax) = (bp, bx) := act_key p hfN ha' hb' h1
  cases h3
  rw [h2]

/-- A name that is an action is an action of the file. -/
theorem find_action (f : File) (x : String) (a : Action) (h : findDecl [f] x = .action a) :
    a ∈ f.actions ∧ a.name = x := by
  have hmem : DeclKind.action a ∈ (f.kinds.filter (·.1 == x)).map (·.2) := by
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

/-- An action of a known copy is an action of the model. -/
theorem known_action {e : File} {plans : List Plan} {c : Ctx} {π : Pass} {a : String}
    {act : Action} (hk : Known e plans c π) (hf : c.find a = .action act) :
    (c.path, a) ∈ actS1 e plans := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨pl, hpl, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := find_action e a act hf
    subst h2
    exact List.mem_append_left _ (List.mem_map.mpr ⟨act, h1, rfl⟩)
  · obtain ⟨h1, h2⟩ := find_action pl.file a act hf
    subst h2
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨pl, hpl, List.mem_map.mpr ⟨act, h1, rfl⟩⟩)

/-! ## The step names of a path -/

/-- Each step name of a path satisfies `Q`. -/
def LabPart (Q : IPath × String → Prop) (p : Part) : Prop := ∀ l, l ∈ p.labels → Q (l.1, l.2.1)

/-- Each path of a list. -/
abbrev LabParts (Q : IPath × String → Prop) (ps : List Part) : Prop := ∀ q, q ∈ ps → LabPart Q q

/-- The rest of a list of statements keeps the property on each path. -/
theorem lab_tail {Q : IPath × String → Prop} {F : Part → Res (List Part)}
    (hF : ∀ q, LabPart Q q → AllOk (LabParts Q) (F q)) (ps : List Part) (hps : LabParts Q ps) :
    AllOk (LabParts Q) (do let rs ← ps.mapM F; pure rs.flatten) :=
  AllOk.bind (AllOk.mapM F ps (fun q hq => hF q (hps q hq))) (fun rs hrs =>
    AllOk.ret (fun q hq => by
      obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
      exact hrs l hl q hql))

/-- EACH STEP NAME OF A PATH OF STAGE S1 IS THE NAME OF AN ACTION OF A KNOWN COPY, with the
path of the copy: a call runs an action of a known copy. -/
theorem exec_lab {K : Ctx → Pass → Prop} {w w' : World} {fs : List File}
    (hK : ∀ c π, K c π → Copy K w w' fs c π) (Q : IPath × String → Prop)
    (hA : ∀ c π a act, K c π → c.find a = .action act → Q (c.path, a)) :
    ∀ (n : Nat) (c : Ctx) (π : Pass), K c π → ∀ (stmts : List Stmt) (sc : Scope) (s : St)
      (p : Part), stmtsS1 (okW c π.oki) π.okc (keys sc) stmts = true → LabPart Q p →
      AllOk (LabParts Q) (exec w n c sc stmts s p) := by
  intro n
  induction n with
  | zero =>
    intro c π _ stmts sc s p _ _
    exact AllOk.err _
  | succ n ih =>
    intro c π hk stmts sc s p hs hp
    have hc := hK c π hk
    have hone : LabParts Q [p] := fun q hq => by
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
        · exact AllOk.bind (AllOk.any _) (fun vals _ =>
            ih c π hk rest sc s { p with writes := p.writes ++ vals } hs.2 hp)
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
              exact AllOk.bind (ih c' π' hk' act.body _ s _ (by rw [hkeys]; exact hS)
                  (fun l hl' => by
                    rcases List.mem_append.mp hl' with h | h
                    · exact hp l h
                    · rw [List.mem_singleton.mp h]
                      exact hA c' π' a act hk' hfa))
                (fun ps hps => lab_tail (fun q hq => ih c π hk rest sc s q hs.2 hq) ps hps)
          · rw [hd]
            exact AllOk.err _
      | choose alts =>
        simp only [stmtS1, bindAfter] at hs
        simp only [exec]
        split
        · exact AllOk.ret hone
        · exact AllOk.bind (P := fun pss => ∀ ps, ps ∈ pss → LabParts Q ps)
            (AllOk.mapM _ alts (fun alt halt => ih c π hk [alt] sc s p
              (by simp [stmtsS1, altsS1_mem alts hs.1 alt halt]) hp))
            (fun pss hpss => lab_tail (fun q hq => ih c π hk rest sc s q hs.2 hq) pss.flatten
              (fun q hq => by
                obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
                exact hpss l hl q hql))
      | chooseIn x dom body =>
        simp only [stmtS1, bindAfter, Bool.and_eq_true] at hs
        simp only [exec]
        split
        · exact AllOk.ret hone
        · exact AllOk.bind (AllOk.any _) (fun vs _ =>
            AllOk.bind (P := fun pss => ∀ ps, ps ∈ pss → LabParts Q ps)
              (AllOk.mapM _ vs (fun v _ => ih c π hk body ((x, Val.int v) :: sc) s p hs.1.2 hp))
              (fun pss hpss => lab_tail (fun q hq => ih c π hk rest sc s q hs.2 hq) pss.flatten
                (fun q hq => by
                  obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
                  exact hpss l hl q hql)))

/-- Each step name of each step from a state names an action of a known copy. -/
theorem succ_lab {K : Ctx → Pass → Prop} {w w' : World} {fs : List File}
    (hK : ∀ c π, K c π → Copy K w w' fs c π) (Q : IPath × String → Prop)
    (hA : ∀ c π a act, K c π → c.find a = .action act → Q (c.path, a)) (c : Ctx) (π : Pass)
    (hk : K c π) (stmts : List Stmt) (hs : stmtsS1 (okW c π.oki) π.okc [] stmts = true)
    (s : St) :
    AllOk (fun r : Succ => ∀ o, o ∈ r.outs → ∀ l, l ∈ o.labels → Q (l.1, l.2.1))
      (succFrom w c [] stmts s) := by
  unfold succFrom
  refine AllOk.bind (exec_lab hK Q hA deepFuel c π hk stmts [] s {} hs
    (fun l hl => by simp at hl)) (fun ps hps => ?_)
  refine AllOk.bind
    (P := fun outs : List StepOut => ∀ o, o ∈ outs → ∀ l, l ∈ o.labels → Q (l.1, l.2.1))
    (AllOk.mapM _ _ (fun q hq => ?_)) (fun outs ho => AllOk.ret ho)
  exact AllOk.bind (AllOk.any _) (fun t _ => AllOk.ret (hps q (List.mem_filter.mp hq).1))

/-! ## The step names of the graph -/

/-- `addOuts` keeps a property of the step names of the steps. -/
theorem addOuts_lab (P : Label → Prop) (i : Nat) : ∀ (outs : List StepOut) (st : Array Node)
    (ed : Array Edge), (∀ o, o ∈ outs → ∀ l, l ∈ o.labels → P l) →
    (∀ e, e ∈ ed.toList → ∀ l, l ∈ e.2.2 → P l) →
    ∀ e, e ∈ (addOuts i outs (st, ed)).2.toList → ∀ l, l ∈ e.2.2 → P l
  | [], _, _, _, he => he
  | o :: rest, st, ed, ho, he => by
    have hpush : ∀ j : Nat, ∀ e, e ∈ (ed.push (i, j, o.labels)).toList →
        ∀ l, l ∈ e.2.2 → P l := by
      intro j e hm
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact he e hm
      · exact ho o (by simp)
    simp only [addOuts]
    cases st.findIdx? (fun x => x == (o.next, o.stop)) with
    | some j => exact addOuts_lab P i rest st _ (fun x hx => ho x (by simp [hx])) (hpush j)
    | none => exact addOuts_lab P i rest _ _ (fun x hx => ho x (by simp [hx])) (hpush st.size)

/-- The search keeps a property of the step names of the steps. -/
theorem exploreLoop_lab (P : Label → Prop) (succ : St → Res Succ)
    (hs : ∀ s, AllOk (fun r : Succ => ∀ o, o ∈ r.outs → ∀ l, l ∈ o.labels → P l) (succ s)) :
    ∀ (fuel : Nat) (x : Search), (∀ e, e ∈ x.edges.toList → ∀ l, l ∈ e.2.2 → P l) →
      AllOk (fun y : Search => ∀ e, e ∈ y.edges.toList → ∀ l, l ∈ e.2.2 → P l)
        (exploreLoop succ fuel x)
  | 0, _, h => AllOk.ret h
  | fuel + 1, x, h => by
    by_cases hlt : x.next < x.states.size
    · by_cases hsp : x.states[x.next]!.2 = true
      · simp only [exploreLoop, hlt, hsp, ↓reduceIte]
        exact exploreLoop_lab P succ hs fuel _ h
      have hsf : x.states[x.next]!.2 = false := by simpa using hsp
      simp only [exploreLoop, hlt, hsf, Bool.false_eq_true, ↓reduceIte]
      exact AllOk.bind (hs _) (fun r hr => exploreLoop_lab P succ hs fuel _
        (addOuts_lab P x.next r.outs x.states x.edges hr h))
    · simp only [exploreLoop, hlt, ↓reduceIte]
      exact AllOk.ret h

/-- EACH STEP NAME OF THE REACHABLE GRAPH is a step name that the successor function gives. -/
theorem explore_lab (P : Label → Prop) (budget : Nat) (inits : List St) (succ : St → Res Succ)
    (hs : ∀ s, AllOk (fun r : Succ => ∀ o, o ∈ r.outs → ∀ l, l ∈ o.labels → P l) (succ s)) :
    AllOk (fun g : Graph => ∀ e, e ∈ g.edges.toList → ∀ l, l ∈ e.2.2 → P l)
      (explore budget inits succ) := by
  simp only [explore]
  refine AllOk.bind (exploreLoop_lab P succ hs (budget + 1) _ (fun e h => by simp at h))
    (fun x hx => ?_)
  by_cases hc : (decide (x.next < x.states.size) || decide (x.states.size > budget)) = true
  · simp only [hc, ↓reduceIte]
    exact AllOk.err _
  · simp only [hc]
    exact AllOk.ret hx

/-! ## A fair line and its flat line -/

/-- A FAIR LINE THAT PASSES THE CHECK MATCHES A STEP NAME OF STAGE S1 EXACTLY WHEN ITS FLAT
LINE MATCHES THE FLAT STEP NAME. -/
theorem fair_match (p : Project) {e : File} {plans : List Plan}
    (hfN : (flatOf true {} p e plans).allNames.Nodup) (f : Fair) (l : Label)
    (hf : fairOk e plans f = true) (hl : GoodL e plans l) :
    fairMatches (flatFair f) (mapLabel l) = fairMatches f l := by
  obtain ⟨fp, fn, fa⟩ := f
  obtain ⟨lp, x, args⟩ := l
  have hl' : (lp, x) ∈ actS1 e plans := hl
  cases fp with
  | nil =>
    have hf' : e.actions.any (·.name == fn) = true := hf
    obtain ⟨act, hact, hnm⟩ := action_of_any hf'
    have hin : (([] : IPath), fn) ∈ actS1 e plans :=
      List.mem_append_left _ (List.mem_map.mpr ⟨act, hact, by rw [hnm]⟩)
    rcases act_shape hl' with h0 | ⟨b, h0⟩
    · have h0' : lp = [] := h0
      subst h0'
      rfl
    · have h0' : lp = [(b, none)] := h0
      subst h0'
      have hne : (fn == flatName b x) = false := by
        cases hc : (fn == flatName b x) with
        | false => rfl
        | true =>
          have e1 : fn = flatName b x := by simpa using hc
          cases act_key p hfN hin hl' e1
      show fairMatches ⟨[], fn, fa⟩ ([], flatName b x, args) =
        fairMatches ⟨[], fn, fa⟩ ([(b, none)], x, args)
      simp [fairMatches, hne]
  | cons sg rest =>
    obtain ⟨a, idx⟩ := sg
    cases rest with
    | nil =>
      cases idx with
      | none =>
        have hf' : plans.any (fun pl => pl.inst.name == a &&
            pl.file.actions.any (·.name == fn)) = true := hf
        obtain ⟨pl, hpl, hpp⟩ := List.any_eq_true.mp hf'
        simp only [Bool.and_eq_true] at hpp
        obtain ⟨hnm, hany⟩ := hpp
        obtain ⟨act, hact, han⟩ := action_of_any hany
        have hpa : pl.inst.name = a := by simpa using hnm
        have hin : (([(a, none)] : IPath), fn) ∈ actS1 e plans :=
          List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨pl, hpl, List.mem_map.mpr ⟨act, hact, by rw [han, hpa]⟩⟩)
        show fairMatches ⟨[], flatName a fn, fa⟩ ([], fl2 lp x, args) =
          fairMatches ⟨[⟨a, none⟩], fn, fa⟩ (lp, x, args)
        by_cases hs : (lp, x) = ([(a, none)], fn)
        · cases hs
          simp [fairMatches, fl2]
        · have hne : (flatName a fn == fl2 lp x) = false := by
            cases hc : (flatName a fn == fl2 lp x) with
            | false => rfl
            | true =>
              have e1 : flatName a fn = fl2 lp x := by simpa using hc
              exact absurd (act_key p hfN hl' hin e1.symm) hs
          rcases act_shape hl' with h0 | ⟨b, h0⟩
          · have h0' : lp = [] := h0
            subst h0'
            simp [fairMatches, hne]
          · have h0' : lp = [(b, none)] := h0
            subst h0'
            by_cases h1 : fn = x
            · by_cases h2 : a = b
              · exact absurd (by rw [h1, h2]) hs
              · simp [fairMatches, hne, h2]
            · simp [fairMatches, hne, h1]
      | some i =>
        show fairMatches ⟨[⟨a, some i⟩], fn, fa⟩ ([], fl2 lp x, args) =
          fairMatches ⟨[⟨a, some i⟩], fn, fa⟩ (lp, x, args)
        rcases act_shape hl' with h0 | ⟨b, h0⟩
        · have h0' : lp = [] := h0
          subst h0'
          simp [fairMatches]
        · have h0' : lp = [(b, none)] := h0
          subst h0'
          cases i <;> simp [fairMatches]
    | cons sg2 rest2 =>
      have hflat : flatFair ⟨⟨a, idx⟩ :: sg2 :: rest2, fn, fa⟩ =
          ⟨⟨a, idx⟩ :: sg2 :: rest2, fn, fa⟩ := by
        cases idx <;> rfl
      rw [hflat]
      show fairMatches ⟨⟨a, idx⟩ :: sg2 :: rest2, fn, fa⟩ ([], fl2 lp x, args) =
        fairMatches ⟨⟨a, idx⟩ :: sg2 :: rest2, fn, fa⟩ (lp, x, args)
      rcases act_shape hl' with h0 | ⟨b, h0⟩
      · have h0' : lp = [] := h0
        subst h0'
        simp [fairMatches]
      · have h0' : lp = [(b, none)] := h0
        subst h0'
        simp [fairMatches]

/-! ## The fold of the fair actions -/

/-- One round of `fairUnits`: a step name that a fair line matches joins the fair actions
one time. -/
def unitStep (fairs : List Fair) (acc : List Label) (l : Label) : List Label :=
  if fairs.any (fun f => fairMatches f l) && !acc.contains l then acc ++ [l] else acc

/-- `fairUnits` as a fold over the list of the steps. -/
theorem fairUnits_list (p : Project) (g : Graph) :
    fairUnits p g = g.edges.toList.foldl (fun acc e =>
      e.2.2.foldl (unitStep ((closure p p.entry).flatMap (·.fairs))) acc) [] := by
  rw [Array.foldl_toList]
  rfl

/-- One round of the fold on the two sides. -/
theorem unitStep_map (φ : Label → Label) (P : Label → Prop) (fairs fairs' : List Fair)
    (hm : ∀ l, P l → fairs'.any (fun f => fairMatches f (φ l)) =
      fairs.any (fun f => fairMatches f l))
    (hi : ∀ a b, P a → P b → φ a = φ b → a = b) (acc : List Label) (l : Label)
    (hacc : ∀ a, a ∈ acc → P a) (hl : P l) :
    unitStep fairs' (acc.map φ) (φ l) = (unitStep fairs acc l).map φ ∧
      ∀ a, a ∈ unitStep fairs acc l → P a := by
  unfold unitStep
  rw [hm l hl, contains_map_inj φ l acc (fun a ha h => hi a l (hacc a ha) hl h)]
  by_cases hc : (fairs.any (fun f => fairMatches f l) && !acc.contains l) = true
  · rw [if_pos hc, if_pos hc, List.map_append]
    refine ⟨rfl, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with h | h
    · exact hacc a h
    · rw [List.mem_singleton.mp h]
      exact hl
  · rw [if_neg hc, if_neg hc]
    exact ⟨rfl, hacc⟩

/-- The fold over the step names of one step, on the two sides. -/
theorem units_labels (φ : Label → Label) (P : Label → Prop) (fairs fairs' : List Fair)
    (hm : ∀ l, P l → fairs'.any (fun f => fairMatches f (φ l)) =
      fairs.any (fun f => fairMatches f l))
    (hi : ∀ a b, P a → P b → φ a = φ b → a = b) : ∀ (ls : List Label) (acc : List Label),
    (∀ l, l ∈ ls → P l) → (∀ a, a ∈ acc → P a) →
    (ls.map φ).foldl (unitStep fairs') (acc.map φ) = (ls.foldl (unitStep fairs) acc).map φ ∧
      ∀ a, a ∈ ls.foldl (unitStep fairs) acc → P a
  | [], _, _, hacc => ⟨rfl, hacc⟩
  | l :: ls, acc, hls, hacc => by
    obtain ⟨h1, h2⟩ := unitStep_map φ P fairs fairs' hm hi acc l hacc (hls l (by simp))
    simp only [List.map_cons, List.foldl_cons]
    rw [h1]
    exact units_labels φ P fairs fairs' hm hi ls _ (fun x hx => hls x (by simp [hx])) h2

/-- THE FOLD OF THE FAIR ACTIONS OVER THE FLAT STEPS IS THE MAP OF THE FOLD OVER THE STEPS OF
THE REFERENCE, when the fair lines match the same step names and the map is injective on the
step names. -/
theorem units_edges (φ : Label → Label) (P : Label → Prop) (fairs fairs' : List Fair)
    (hm : ∀ l, P l → fairs'.any (fun f => fairMatches f (φ l)) =
      fairs.any (fun f => fairMatches f l))
    (hi : ∀ a b, P a → P b → φ a = φ b → a = b) : ∀ (es : List Edge) (acc : List Label),
    (∀ e, e ∈ es → ∀ l, l ∈ e.2.2 → P l) → (∀ a, a ∈ acc → P a) →
    (es.map (mapEdge φ)).foldl (fun acc e => e.2.2.foldl (unitStep fairs') acc) (acc.map φ) =
        (es.foldl (fun acc e => e.2.2.foldl (unitStep fairs) acc) acc).map φ ∧
      ∀ a, a ∈ es.foldl (fun acc e => e.2.2.foldl (unitStep fairs) acc) acc → P a
  | [], _, _, hacc => ⟨rfl, hacc⟩
  | ed :: es, acc, hes, hacc => by
    obtain ⟨h1, h2⟩ := units_labels φ P fairs fairs' hm hi ed.2.2 acc (hes ed (by simp)) hacc
    simp only [List.map_cons, List.foldl_cons, mapEdge]
    rw [h1]
    exact units_edges φ P fairs fairs' hm hi es _ (fun x hx => hes x (by simp [hx])) h2

/-- The fair actions of two graphs with the same steps under the map of the step names. -/
theorem fairUnits_map (φ : Label → Label) (P : Label → Prop) (p q : Project) (g g' : Graph)
    (fairs fairs' : List Fair) (hp : (closure p p.entry).flatMap (·.fairs) = fairs)
    (hq : (closure q q.entry).flatMap (·.fairs) = fairs')
    (hed : g'.edges = g.edges.map (mapEdge φ))
    (hm : ∀ l, P l → fairs'.any (fun f => fairMatches f (φ l)) =
      fairs.any (fun f => fairMatches f l))
    (hi : ∀ a b, P a → P b → φ a = φ b → a = b)
    (hP : ∀ e, e ∈ g.edges.toList → ∀ l, l ∈ e.2.2 → P l) :
    fairUnits q g' = (fairUnits p g).map φ ∧ ∀ a, a ∈ fairUnits p g → P a := by
  rw [fairUnits_list, fairUnits_list, hp, hq, hed, Array.toList_map]
  exact units_edges φ P fairs fairs' hm hi g.edges.toList [] hP (fun a h => by simp at h)

/-! ## The model -/

/-- A sequence that gives a value: its first part gives a value. -/
theorem bind_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- WHAT A MODEL IS: its layout, its `step` block, the reachable graph, and the fair actions
of the graph. -/
theorem checkModel_parts {p : Project} {budget : Nat} {m : Model}
    (h : checkModel p budget = .ok m) :
    ∃ lay s0 stmts, layoutOf p = .ok lay ∧ stepBlock p = .ok stmts ∧
      explore budget [s0] (succOf { proj := p, lay := lay } stmts) = .ok m.g ∧
      m.units = fairUnits p m.g := by
  cases hr : projectRefusals p with
  | cons r rest =>
    simp only [checkModel, hr] at h
    cases h
  | nil =>
    simp only [checkModel, hr, pure_bind] at h
    obtain ⟨lay, hlay, h⟩ := bind_ok h
    obtain ⟨s0, _, h⟩ := bind_ok h
    obtain ⟨stmts, hst, h⟩ := bind_ok h
    obtain ⟨g, hg, h⟩ := bind_ok h
    cases h
    exact ⟨lay, s0, stmts, hlay, hst, hg, rfl⟩

/-- S1, THE FAIR ACTIONS. For a project of stage S1 that `flatten` accepts and whose fair
lines name actions that exist (`stageFair`): the fair actions of the flat model are the fair
actions of the reference under their flat names, and the map of the step names is injective
on the step names of the reference. This is the hypothesis `hu` of `verdictOf_agree`. -/
theorem units_s1 {p q : Project} (h : flatten p = .ok q) :
    ∃ e plans, p.files.filter (·.name == p.entry) = [e] ∧ plan p e = .ok plans ∧
      q = { files := [flatOf true {} p e plans], entry := e.name } ∧
      (stageS1Full e plans = true → stageFair e plans = true → ∀ budget m m',
        checkModel p budget = .ok m → checkModel q budget = .ok m' →
        m'.units = m.units.map mapLabel ∧
          ∀ a b, LabelOf m a → LabelOf m b → mapLabel a = mapLabel b → a = b) := by
  obtain ⟨e, plans, he, hplan, hn, hq, hmod⟩ := s1_model h
  refine ⟨e, plans, he, hplan, hq, fun hF hFair budget m m' hm hm' => ?_⟩
  have hu := flatten_uses h he
  subst hq
  have hrel : ModelRel p e plans m m' := by
    rcases hmod hF budget with ⟨m0, m0', h1, h2, hr⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1 | h1⟩
    · rw [hm] at h1
      rw [hm'] at h2
      cases h1
      cases h2
      exact hr
    · rw [hm] at h1
      cases h1
    · rw [hm] at h1
      cases h1
    · rw [hm'] at h1
      cases h1
  obtain ⟨_, _, hg, _⟩ := hrel
  simp only [stageS1Full, Bool.and_eq_true] at hF
  obtain ⟨⟨hS, _⟩, hSt⟩ := hF
  have hclp := closure_entry he hplan hu
  have hclq := closure_flat p e plans
  have hcopy := flatten_copy hplan hn hS (plan_closed hplan)
  have hfN : (flatOf true {} p e plans).allNames.Nodup := by
    have hn' := hn
    simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq] at hn'
    exact hn'.1.1.1.1
  obtain ⟨lay, s0, stmts, hlay, hst, hex, hun⟩ := checkModel_parts hm
  obtain ⟨_, _, _, _, _, _, hun'⟩ := checkModel_parts hm'
  have hl2 : lay = layS1 e plans :=
    Except.ok.inj (hlay.symm.trans (layout_ref he hplan hu hS))
  subst hl2
  have hEp : entryCtx p = entryCtxOf e := by
    simp only [entryCtx, hclp]
    rfl
  rw [stepBlock_one p e hclp] at hst
  have hedges : ∀ ed, ed ∈ m.g.edges.toList → ∀ l, l ∈ ed.2.2 → GoodL e plans l := by
    cases hes : e.step with
    | none =>
      rw [hes] at hst
      cases hst
    | some st =>
      rw [hes] at hst
      cases hst
      have hstage : stmtsS1 (okW (entryCtxOf e) (entryOki plans)) (entryOkc e plans) []
          stmts = true := by
        simpa [stageStep, hes] using hSt
      refine explore_lab (GoodL e plans) budget [s0] _ (fun s => ?_) m.g hex
      have h1 := succ_lab hcopy (fun s => s ∈ actS1 e plans)
        (fun c π a act hk hf => known_action hk hf) (entryCtxOf e) (entryPass e plans)
        (Or.inl ⟨rfl, rfl⟩) stmts hstage s
      rw [← hEp] at h1
      rw [succOf_plain { proj := p, lay := layS1 e plans } _ _ (noConstraint_ref hplan hclp)]
      exact h1
  have hinj : ∀ a b, GoodL e plans a → GoodL e plans b → mapLabel a = mapLabel b → a = b :=
    fun a b ha hb hab => mapLabel_inj p hfN a b ha hb hab
  have hmatch : ∀ l, GoodL e plans l →
      (e.fairs.map flatFair).any (fun f => fairMatches f (mapLabel l)) =
        e.fairs.any (fun f => fairMatches f l) :=
    fun l hl => any_map_congr flatFair _ _ e.fairs (fun f hf =>
      fair_match p hfN f l (List.all_eq_true.mp hFair f hf) hl)
  have hfp : (closure p p.entry).flatMap (·.fairs) = e.fairs := by
    rw [hclp]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hfq : (closure ({ files := [flatOf true {} p e plans], entry := e.name } : Project)
      ({ files := [flatOf true {} p e plans], entry := e.name } : Project).entry).flatMap
      (·.fairs) = e.fairs.map flatFair := by
    rw [show closure ({ files := [flatOf true {} p e plans], entry := e.name } : Project)
      ({ files := [flatOf true {} p e plans], entry := e.name } : Project).entry =
        [flatOf true {} p e plans] from hclq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact flat_fairs p e plans
  have hres := fairUnits_map mapLabel (GoodL e plans) p _ m.g m'.g e.fairs
    (e.fairs.map flatFair) hfp hfq hg.2.2.1 hmatch hinj hedges
  have hgood : ∀ a, LabelOf m a → GoodL e plans a := by
    intro a ha
    rcases ha with h1 | ⟨ed, hed, hl⟩
    · rw [hun] at h1
      exact hres.2 a h1
    · exact hedges ed hed a hl
  rw [hun', hun]
  exact ⟨hres.1, fun a b ha hb hab => hinj a b (hgood a ha) (hgood b hb) hab⟩

/-! ## The two parts of the check are needed -/

/-- THE CHECK ON A FAIR LINE OF AN INSTANCE IS NEEDED. The instances `a` and `a__b`, the fair
line `fair a.b__go` (the module of `a` has no action `b__go`), a step of the action `go` of
`a__b`: the flat line `a__b__go` matches the flat step name, and the line does not match the
step name of the reference. -/
theorem fair_inst_needed :
    fairMatches (flatFair ⟨[⟨"a", none⟩], "b__go", none⟩)
        (mapLabel ([("a__b", none)], "go", [])) = true ∧
      fairMatches ⟨[⟨"a", none⟩], "b__go", none⟩ ([("a__b", none)], "go", []) = false := by
  decide

/-- THE CHECK ON A FAIR LINE OF THE ENTRY IS NEEDED. The instance `a`, the fair line
`fair a__go` (the entry has no action `a__go`), a step of the action `go` of `a`: the flat
line matches the flat step name `a__go`, and the line does not match the step name of the
reference. -/
theorem fair_entry_needed :
    fairMatches (flatFair ⟨[], "a__go", none⟩) (mapLabel ([("a", none)], "go", [])) = true ∧
      fairMatches ⟨[], "a__go", none⟩ ([("a", none)], "go", []) = false := by
  decide

end Talia.Ref
