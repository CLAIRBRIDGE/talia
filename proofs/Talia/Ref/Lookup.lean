import Talia.Ref.Correct

/-!
# The lookups in a file, and what `flatten` returns

The first part of the link of `Link.lean`: the declaration of a name in one file
(`find_of_mem`), facts on lists and on `mapM`, the binder pass with the names unchanged
(`term_bp_id`, `bpStmts_id`), and the parts of an accepted rewrite (`flatten_parts`).
-/

namespace Talia.Ref

/-! ## The declaration of a name in one file -/

/-- Each declaration of a file with its name, in the order of `declsNamed`. -/
def File.kinds (f : File) : List (String × DeclKind) :=
  f.states.map (fun d => (d.name, DeclKind.state d)) ++
    f.consts.map (fun c => (c.1, DeclKind.const c.2)) ++
    f.params.map (fun x => (x, DeclKind.param)) ++
    f.actions.map (fun a => (a.name, DeclKind.action a)) ++
    f.fns.map (fun g => (g.name, DeclKind.fn g)) ++
    f.deriveds.map (fun d => (d.1, DeclKind.derived d.2)) ++
    f.props.map (fun p => (p.name, DeclKind.prop p)) ++
    f.insts.map (fun i => (i.name, DeclKind.inst i)) ++
    f.unread.map (fun o => (o.1, DeclKind.unread o.2))

/-- `declsNamed` of one file reads `kinds`. -/
theorem declsNamed_kinds (f : File) (x : String) :
    declsNamed [f] x = (f.kinds.filter (·.1 == x)).map (·.2) := by
  simp [declsNamed, File.kinds, List.filter_append, List.filter_map, List.map_append,
    Function.comp_def]

/-- The names of `kinds`. -/
theorem kinds_names (f : File) : f.kinds.map (·.1) = f.allNames := by
  simp [File.kinds, File.allNames, List.map_append, Function.comp_def]

/-- In a list with distinct names, the entries with one name are one entry. -/
theorem filter_single {α : Type} (l : List (String × α)) (k : String) (v : α)
    (hn : (l.map (·.1)).Nodup) (hm : (k, v) ∈ l) : (l.filter (·.1 == k)).map (·.2) = [v] := by
  induction l with
  | nil => simp at hm
  | cons p l ih =>
    obtain ⟨k', v'⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with h | h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      subst h1
      subst h2
      have hnil : l.filter (·.1 == k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq hqk
        apply hn.1
        have e : q.1 = k := by simpa using hqk
        exact List.mem_map.mpr ⟨q, hq, e⟩
      simp [hnil]
    · have hne : (k' == k) = false := by
        cases hkk : (k' == k) with
        | false => rfl
        | true =>
          exfalso
          have e : k' = k := by simpa using hkk
          apply hn.1
          exact List.mem_map.mpr ⟨(k, v), h, e.symm⟩
      simp only [List.filter_cons, hne]
      exact ih hn.2 h

/-- THE DECLARATION OF A NAME in a file with distinct names. -/
theorem find_of_mem (f : File) (k : String) (v : DeclKind) (hn : f.allNames.Nodup)
    (hm : (k, v) ∈ f.kinds) : findDecl [f] k = v := by
  have h := filter_single f.kinds k v (by rw [kinds_names]; exact hn) hm
  simp only [findDecl, declsNamed_kinds, h]

/-- A name that is a state is a state of the file. -/
theorem find_state (f : File) (x : String) (d : StateDecl) (h : findDecl [f] x = .state d) :
    d ∈ f.states ∧ d.name = x := by
  have hmem : DeclKind.state d ∈ (f.kinds.filter (·.1 == x)).map (·.2) := by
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

/-! ## Lists -/

/-- The place of an entry in a list is its place in the list of the images, when the
images are distinct. -/
theorem findIdx_map {α β : Type} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β] (φ : α → β) :
    ∀ (l : List α) (q : α), (l.map φ).Nodup → q ∈ l →
      (l.map φ).findIdx? (· == φ q) = l.findIdx? (· == q)
  | [], q, _, h => by simp at h
  | a :: l, q, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases haq : a = q
    · subst haq
      simp [List.findIdx?_cons]
    · have hq : q ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm haq
        · exact h
      have hne : φ a ≠ φ q := fun e => hn.1 (e ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      have e1 : (a == q) = false := by simpa using haq
      have e2 : (φ a == φ q) = false := by simpa using hne
      simp only [List.map_cons, List.findIdx?_cons, e1, e2]
      rw [findIdx_map φ l q hn.2 hq]

/-- Each result of `mapM` comes from an entry of the list. -/
theorem mapM_mem {α β ε : Type} (f : α → Except ε β) : ∀ (l : List α) (l' : List β),
    l.mapM f = .ok l' → ∀ b, b ∈ l' → ∃ a, a ∈ l ∧ f a = .ok b
  | [], l', h, b, hb => by
    simp only [List.mapM_nil] at h
    cases h
    simp at hb
  | a :: l, l', h, b, hb => by
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | error e =>
      rw [hfa] at h
      cases h
    | ok b0 =>
      cases hl : l.mapM f with
      | error e =>
        rw [hfa, hl] at h
        cases h
      | ok bs =>
        rw [hfa, hl] at h
        cases h
        rcases List.mem_cons.mp hb with h1 | h1
        · exact ⟨a, by simp, h1 ▸ hfa⟩
        · obtain ⟨a', ha', hfa'⟩ := mapM_mem f l bs hl b h1
          exact ⟨a', by simp [ha'], hfa'⟩

/-- Two `$local_` names of two names are two names. -/
theorem localName_inj {x z : String} (h : localName x = localName z) : x = z := by
  have h' := congrArg String.data h
  simp only [localName, String.data_append] at h'
  exact String.ext (List.append_cancel_left h')

/-! ## The binder pass with the names unchanged -/

/-- The binder pass with the names unchanged, on an index or an argument. -/
theorem atom_bp_id (bs : List String) : ∀ a : Atom, a.bp id bs = a
  | .int _ => rfl
  | .name x => by simp [Atom.bp]

/-- The same on one step of a path. -/
theorem seg_bp_id (bs : List String) : ∀ g : Seg, g.bp id bs = g
  | ⟨_, none⟩ => rfl
  | ⟨nm, some a⟩ => by simp [Seg.bp, atom_bp_id]

/-- The same on a path. -/
theorem path_bp_id (bs : List String) (path : Path) : path.map (Seg.bp id bs) = path := by
  have h : Seg.bp id bs = id := funext (seg_bp_id bs)
  rw [h, List.map_id]

/-- The same on the arguments of a call. -/
theorem atoms_bp_id (bs : List String) (args : List Atom) : args.map (Atom.bp id bs) = args := by
  have h : Atom.bp id bs = id := funext (atom_bp_id bs)
  rw [h, List.map_id]

/-- THE ENTRY KEEPS ITS BINDERS: the binder pass with the names unchanged changes no term. -/
theorem term_bp_id : ∀ (tm : Term) (bs : List String), tm.bp id bs = tm := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs
    simp only [Term.bp]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      have hp : path = [] := List.isEmpty_iff.mp h.1.1
      have hq : primed = false := by simpa using h.1.2
      rw [hp, hq]
      rfl
    · rw [path_bp_id]
  | call path x args => intro bs; simp only [Term.bp, path_bp_id, atoms_bp_id]
  | enabled path x args => intro bs; simp only [Term.bp, path_bp_id, atoms_bp_id]
  | un op a ih => intro bs; simp only [Term.bp, ih]
  | bin op a b iha ihb => intro bs; simp only [Term.bp, iha, ihb]
  | ite c a b ihc iha ihb => intro bs; simp only [Term.bp, ihc, iha, ihb]
  | letE x v b ihv ihb => intro bs; simp only [Term.bp, ihv, ihb, id]
  | range lo hi iha ihb => intro bs; simp only [Term.bp, iha, ihb]
  | setCons e r iha ihb => intro bs; simp only [Term.bp, iha, ihb]
  | quant all x dom body iha ihb => intro bs; simp only [Term.bp, iha, ihb, id]
  | int v => intro bs; rfl
  | bool b => intro bs; rfl
  | setNil => intro bs; rfl
  | refuse r => intro bs; rfl
  | unreachable r => intro bs; rfl

mutual

/-- The same on one statement. -/
theorem bpStmt_id : ∀ (st : Stmt) (bs : List String), bpStmt id bs st = st
  | .require e, bs => by simp only [bpStmt, term_bp_id]
  | .assert nm e, bs => by simp only [bpStmt, term_bp_id]
  | .letS x e, bs => by simp only [bpStmt, term_bp_id, id]
  | .next ws, bs => by simp [bpStmt, term_bp_id]
  | .call path a args, bs => by simp only [bpStmt, path_bp_id, atoms_bp_id]
  | .choose alts, bs => by simp only [bpStmt, bpAlts_id alts bs]
  | .chooseIn x dom body, bs => by simp only [bpStmt, term_bp_id, bpStmts_id body (x :: bs), id]
  | .refuse r, bs => rfl

/-- The same on the alternatives of a `choose`. -/
theorem bpAlts_id : ∀ (alts : List Stmt) (bs : List String), bpAlts id bs alts = alts
  | [], _ => rfl
  | a :: r, bs => by simp only [bpAlts, bpStmt_id a bs, bpAlts_id r bs]

/-- The same on a list of statements. -/
theorem bpStmts_id : ∀ (stmts : List Stmt) (bs : List String), bpStmts id bs stmts = stmts
  | [], _ => rfl
  | st :: r, bs => by simp only [bpStmts, bpStmt_id st bs, bpStmts_id r _]

end

/-! ## What `flatten` returns -/

/-- What an accepted plan of one `inst` line says. -/
theorem planOne_ok {p : Project} {i : Inst} {pl : Plan} (h : planOne p i = .ok pl) :
    pl.inst = i ∧ i.index = none ∧ i.maps = none ∧
      p.files.filter (·.name == i.module) = [pl.file] ∧ pl.file.insts = [] ∧
      pl.file.uses = [] := by
  unfold planOne at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i hidx hmaps _ m hm hu hi _ _ args _
                cases h
                refine ⟨rfl, ?_, ?_, hm, ?_, by simpa using hu⟩
                · cases hx : i.index with
                  | none => rfl
                  | some v => simp [hx] at hidx
                · cases hx : i.maps with
                  | none => rfl
                  | some v => simp [hx] at hmaps
                · simpa using hi
      · cases h

/-- The module of an accepted plan has a state (`planning.rs:87`). -/
theorem planOne_states {p : Project} {i : Inst} {pl : Plan} (h : planOne p i = .ok pl) :
    pl.file.states ≠ [] := by
  unfold planOne at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i _ _ _ m _ _ _ hst _ args _
                cases h
                intro h0
                apply hst
                have h1 : m.states = [] := h0
                rw [h1]
                rfl
      · cases h

/-- WHAT AN ACCEPTED REWRITE SAYS: the entry file, the plans, the checks on the names, and
the flat project. -/
theorem flatten_parts {p q : Project} (h : flatten p = .ok q) :
    ∃ e plans, p.files.filter (·.name == p.entry) = [e] ∧ plan p e = .ok plans ∧
      namesOk e plans (flatOf true {} p e plans) = true ∧
      q = { files := [flatOf true {} p e plans], entry := e.name } := by
  unfold flatten flattenWith at h
  split at h
  · rename_i e he
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i plans hp
        split at h
        · rename_i hn
          cases h
          exact ⟨e, plans, he, hp, hn, rfl⟩
        · cases h
  · cases h

end Talia.Ref
