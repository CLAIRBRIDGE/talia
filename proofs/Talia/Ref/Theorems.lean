import Talia.Ref.Inst

/-!
# The reference: three groups of theorems

A. `alpha_let`, `alpha_quant` (from `eval_rename`): the evaluator gives one value when the
   name of a binder is changed to a name that does not occur in its scope. So the meaning
   of a term does not depend on the name of a binder: the rule "a module under `inst` means
   what the module alone means" is a rule that the evaluator has.
B. `resolution_agrees`: for a term with no binder named like a declaration, the lookup
   "the declaration first" (the fault) and the lookup of the language
   ("the binder first") give one value. This is the statement that the pass
   `binder_names.rs` of the checker relies on: after it gives each such binder a fresh
   name, the later rewrites may look a name up without its binder.
C. The bridge: the reading of `Sem.lean` on a step is `readAt` of `WriterFrame.lean`
   (`atom_is_readAt`), a negation is the other reading (`not_atom_is_neg`, with
   `neg_read`), a formula with one frame is `TF.polAt` (`rd_is_polAt`), the two shapes of
   a temporal property are `always { eventually { } }` and `eventually { always { } }` of
   `TF.polAt` (`ae_is_polAt`, `ea_is_polAt`), and a step formula that a context writes,
   or that a context declares, is `writerReading`, or `declarerReading`
   (`writer_bridge`, `declarer_bridge`). So the syntax level and the semantic level are
   one system.
-/

namespace Talia.Ref

/-! ## Names in a term -/

/-- A name is a binder of the term. -/
def Term.binds : Term → String → Bool
  | .un _ a, z => a.binds z
  | .bin _ a b, z => a.binds z || b.binds z
  | .ite c a b, z => c.binds z || a.binds z || b.binds z
  | .letE x v b, z => x == z || v.binds z || b.binds z
  | .range lo hi, z => lo.binds z || hi.binds z
  | .setCons e r, z => e.binds z || r.binds z
  | .quant _ x dom body, z => x == z || dom.binds z || body.binds z
  | _, _ => false

/-- A name occurs in an index or an argument. -/
def Atom.mentions : Atom → String → Bool
  | .name x, w => x == w
  | .int _, _ => false

/-- A name occurs in the index of one step of a path. -/
def segMentions : Seg → String → Bool
  | ⟨_, none⟩, _ => false
  | ⟨_, some a⟩, w => a.mentions w

/-- A name occurs in an index of a path. -/
def pathMentions : Path → String → Bool
  | [], _ => false
  | seg :: rest, w => segMentions seg w || pathMentions rest w

/-- A name occurs in the arguments of a call. -/
def atomsMention : List Atom → String → Bool
  | [], _ => false
  | a :: rest, w => a.mentions w || atomsMention rest w

/-- A name occurs in the term where the scope is read: a bare name with no prime, an index,
an argument, or a binder. A primed name, the name of a call and the operand of `enabled`
read the declaration: they are no occurrence. -/
def Term.mentions : Term → String → Bool
  | .ref path x primed, w => pathMentions path w || (path.isEmpty && !primed && x == w)
  | .call path _ args, w => pathMentions path w || atomsMention args w
  | .enabled path _ args, w => pathMentions path w || atomsMention args w
  | .un _ a, w => a.mentions w
  | .bin _ a b, w => a.mentions w || b.mentions w
  | .ite c a b, w => c.mentions w || a.mentions w || b.mentions w
  | .letE x v b, w => x == w || v.mentions w || b.mentions w
  | .range lo hi, w => lo.mentions w || hi.mentions w
  | .setCons e r, w => e.mentions w || r.mentions w
  | .quant _ x dom body, w => x == w || dom.mentions w || body.mentions w
  | _, _ => false

/-! ## B: resolution with and without the scope -/

/-- ASSUMPTION no name of the scope is a declaration. -/
def Clean (D : Decls) (sc : Scope) : Prop := ∀ x, D.declared x = true → sc.lookup x = none

/-- The first entry of a scope. -/
theorem lookup_cons_self (sc : Scope) (z : String) (v : Val) :
    ((z, v) :: sc).lookup z = some v := by
  simp

/-- Another name passes the first entry of a scope. -/
theorem lookup_cons_of_ne (sc : Scope) {z w : String} (v : Val) (h : w ≠ z) :
    ((z, v) :: sc).lookup w = sc.lookup w := by
  have e : (w == z) = false := by simpa using h
  simp [List.lookup_cons, e]

/-- A binder that is no declaration keeps the scope clean. -/
theorem clean_cons {D : Decls} {sc : Scope} {x : String} (v : Val) (hc : Clean D sc)
    (hx : D.declared x = false) : Clean D ((x, v) :: sc) := by
  intro y hy
  have hne : y ≠ x := by
    intro h
    rw [h, hx] at hy
    exact Bool.noConfusion hy
  rw [lookup_cons_of_ne sc v hne]
  exact hc y hy

/-- With a clean scope the two lookups agree. -/
theorem bound_clean {D : Decls} {sc : Scope} (h : Clean D sc) (x : String) :
    bound .declFirst D sc x = bound .scopeFirst D sc x := by
  cases hd : D.declared x with
  | false => simp [bound, hd]
  | true => simp [bound, hd, h x hd]

/-- The value of an atom, clean scope. -/
theorem atomInt_clean {D : Decls} {sc : Scope} (h : Clean D sc) (s t : St) (a : Atom) :
    atomInt .declFirst D sc s t a = atomInt .scopeFirst D sc s t a := by
  cases a with
  | int v => rfl
  | name x => simp only [atomInt, bound_clean h x]

/-- The values of the arguments, clean scope. -/
theorem atomsInt_clean {D : Decls} {sc : Scope} (h : Clean D sc) (s t : St) (as : List Atom) :
    atomsInt .declFirst D sc s t as = atomsInt .scopeFirst D sc s t as := by
  induction as with
  | nil => rfl
  | cons a rest ih => simp only [atomsInt, atomInt_clean h s t a, ih]

/-- One step of a path, clean scope. -/
theorem resolveSeg_clean {D : Decls} {sc : Scope} (h : Clean D sc) (s t : St) (seg : Seg) :
    resolveSeg .declFirst D sc s t seg = resolveSeg .scopeFirst D sc s t seg := by
  rcases seg with ⟨nm, _ | a⟩
  · rfl
  · simp only [resolveSeg, atomInt_clean h s t a]

/-- A path, clean scope. -/
theorem resolvePath_clean {D : Decls} {sc : Scope} (h : Clean D sc) (s t : St) (p : Path) :
    resolvePath .declFirst D sc s t p = resolvePath .scopeFirst D sc s t p := by
  induction p with
  | nil => rfl
  | cons seg rest ih => simp only [resolvePath, resolveSeg_clean h s t seg, ih]

/-- B, with the depth bound: with a scope that holds no declared name, and a term that
binds no declared name, the two lookups give one value. -/
theorem eval_clean (D : Decls) (s t : St) : ∀ (n : Nat) (sc : Scope) (tm : Term),
    Clean D sc → (∀ z, tm.binds z = true → D.declared z = false) →
    eval .declFirst D n sc s t tm = eval .scopeFirst D n sc s t tm := by
  intro n
  induction n with
  | zero =>
    intro sc tm _ _
    simp [eval]
  | succ n ih =>
    intro sc tm hc hb
    cases tm with
    | int v => rfl
    | bool b => rfl
    | setNil => rfl
    | refuse r => rfl
    | unreachable r => rfl
    | ref path x primed =>
      simp only [eval, evalRef, bound_clean hc x, resolvePath_clean hc s t path]
    | call path x args =>
      simp only [eval, resolvePath_clean hc s t path, atomsInt_clean hc s t args]
    | enabled path x args =>
      simp only [eval, resolvePath_clean hc s t path, atomsInt_clean hc s t args]
    | un op a =>
      have ha := ih sc a hc (fun z hz => hb z (by simp [Term.binds, hz]))
      simp only [eval, ha]
    | bin op a b =>
      have ha := ih sc a hc (fun z hz => hb z (by simp [Term.binds, hz]))
      have hb' := ih sc b hc (fun z hz => hb z (by simp [Term.binds, hz]))
      cases op <;> simp only [eval, ha, hb']
    | ite c a b =>
      have h0 := ih sc c hc (fun z hz => hb z (by simp [Term.binds, hz]))
      have ha := ih sc a hc (fun z hz => hb z (by simp [Term.binds, hz]))
      have hb' := ih sc b hc (fun z hz => hb z (by simp [Term.binds, hz]))
      simp only [eval, h0, ha, hb']
    | letE x v b =>
      have hv := ih sc v hc (fun z hz => hb z (by simp [Term.binds, hz]))
      have hx : D.declared x = false := hb x (by simp [Term.binds])
      have hbody : ∀ vv : Val, eval .declFirst D n ((x, vv) :: sc) s t b =
          eval .scopeFirst D n ((x, vv) :: sc) s t b :=
        fun vv => ih _ b (clean_cons vv hc hx) (fun z hz => hb z (by simp [Term.binds, hz]))
      simp only [eval, hv, hbody]
    | range lo hi =>
      have ha := ih sc lo hc (fun z hz => hb z (by simp [Term.binds, hz]))
      have hb' := ih sc hi hc (fun z hz => hb z (by simp [Term.binds, hz]))
      simp only [eval, ha, hb']
    | setCons e r =>
      have ha := ih sc e hc (fun z hz => hb z (by simp [Term.binds, hz]))
      have hb' := ih sc r hc (fun z hz => hb z (by simp [Term.binds, hz]))
      simp only [eval, ha, hb']
    | quant all x dom body =>
      have hd := ih sc dom hc (fun z hz => hb z (by simp [Term.binds, hz]))
      have hx : D.declared x = false := hb x (by simp [Term.binds])
      have hbody : ∀ v : Int, eval .declFirst D n ((x, Val.int v) :: sc) s t body =
          eval .scopeFirst D n ((x, Val.int v) :: sc) s t body :=
        fun v => ih _ body (clean_cons (Val.int v) hc hx)
          (fun z hz => hb z (by simp [Term.binds, hz]))
      simp only [eval, hd, hbody]

/-- B. RESOLUTION WITH AND WITHOUT THE SCOPE AGREE for a term with no binder named like a
declaration, read with no bound name around it: the lookup "the declaration first" gives
the value of the language. With a binder named like a declaration they differ
(`tests/generated/reference/a6_boundname`: `any go in 0..0 { go == n }`). -/
theorem resolution_agrees (D : Decls) (n : Nat) (s t : St) (tm : Term)
    (h : ∀ z, tm.binds z = true → D.declared z = false) :
    eval .declFirst D n [] s t tm = eval .scopeFirst D n [] s t tm :=
  eval_clean D s t n [] tm (fun _ _ => rfl) h

/-! ## A: the name of a binder -/

/-- The rename of one name. -/
def ren (x y : String) (w : String) : String := if w = x then y else w

/-- A rename under a binder `z`: `z` is itself there. -/
def fix (ρ : String → String) (z : String) (w : String) : String := if w = z then z else ρ w

/-- The rename in an index or an argument. -/
def Atom.rename (ρ : String → String) : Atom → Atom
  | .int v => .int v
  | .name x => .name (ρ x)

/-- The rename in one step of a path. -/
def Seg.rename (ρ : String → String) : Seg → Seg
  | ⟨nm, none⟩ => ⟨nm, none⟩
  | ⟨nm, some a⟩ => ⟨nm, some (a.rename ρ)⟩

/-- THE RENAME of the free names of a term: each place where the scope is read. A binder
keeps its name, and below it its name is itself. -/
def Term.rename (ρ : String → String) : Term → Term
  | .ref path x primed =>
    .ref (path.map (Seg.rename ρ)) (if path.isEmpty && !primed then ρ x else x) primed
  | .call path x args => .call (path.map (Seg.rename ρ)) x (args.map (Atom.rename ρ))
  | .enabled path x args => .enabled (path.map (Seg.rename ρ)) x (args.map (Atom.rename ρ))
  | .un op a => .un op (a.rename ρ)
  | .bin op a b => .bin op (a.rename ρ) (b.rename ρ)
  | .ite c a b => .ite (c.rename ρ) (a.rename ρ) (b.rename ρ)
  | .letE z v b => .letE z (v.rename ρ) (b.rename (fix ρ z))
  | .range lo hi => .range (lo.rename ρ) (hi.rename ρ)
  | .setCons e r => .setCons (e.rename ρ) (r.rename ρ)
  | .quant all z dom body => .quant all z (dom.rename ρ) (body.rename (fix ρ z))
  | .int v => .int v
  | .bool b => .bool b
  | .setNil => .setNil
  | .refuse r => .refuse r
  | .unreachable r => .unreachable r

/-- An atom after the rename. -/
theorem atomInt_rename (D : Decls) (s t : St) (ρ : String → String) (sc sc' : Scope) (a : Atom)
    (h1 : ∀ w, a.mentions w = true → sc'.lookup (ρ w) = sc.lookup w)
    (h3 : ∀ w, a.mentions w = true → sc.lookup w = none → ρ w = w) :
    atomInt .scopeFirst D sc' s t (a.rename ρ) = atomInt .scopeFirst D sc s t a := by
  cases a with
  | int v => rfl
  | name x =>
    have hm : (Atom.name x).mentions x = true := by simp [Atom.mentions]
    have e1 := h1 x hm
    simp only [Atom.rename, atomInt, bound, e1]
    cases hl : sc.lookup x with
    | some v => rfl
    | none => simp only [h3 x hm hl]

/-- The arguments after the rename. -/
theorem atomsInt_rename (D : Decls) (s t : St) (ρ : String → String) (sc sc' : Scope)
    (as : List Atom)
    (h1 : ∀ w, atomsMention as w = true → sc'.lookup (ρ w) = sc.lookup w)
    (h3 : ∀ w, atomsMention as w = true → sc.lookup w = none → ρ w = w) :
    atomsInt .scopeFirst D sc' s t (as.map (Atom.rename ρ)) = atomsInt .scopeFirst D sc s t as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    have e1 := atomInt_rename D s t ρ sc sc' a
      (fun w hw => h1 w (by simp [atomsMention, hw]))
      (fun w hw => h3 w (by simp [atomsMention, hw]))
    have e2 := ih (fun w hw => h1 w (by simp [atomsMention, hw]))
      (fun w hw => h3 w (by simp [atomsMention, hw]))
    simp only [List.map_cons, atomsInt, e1, e2]

/-- One step of a path after the rename. -/
theorem resolveSeg_rename (D : Decls) (s t : St) (ρ : String → String) (sc sc' : Scope)
    (seg : Seg)
    (h1 : ∀ w, segMentions seg w = true → sc'.lookup (ρ w) = sc.lookup w)
    (h3 : ∀ w, segMentions seg w = true → sc.lookup w = none → ρ w = w) :
    resolveSeg .scopeFirst D sc' s t (seg.rename ρ) = resolveSeg .scopeFirst D sc s t seg := by
  rcases seg with ⟨nm, _ | a⟩
  · rfl
  · have e1 := atomInt_rename D s t ρ sc sc' a (fun w hw => h1 w hw) (fun w hw => h3 w hw)
    simp only [Seg.rename, resolveSeg, e1]

/-- A path after the rename. -/
theorem resolvePath_rename (D : Decls) (s t : St) (ρ : String → String) (sc sc' : Scope)
    (p : Path)
    (h1 : ∀ w, pathMentions p w = true → sc'.lookup (ρ w) = sc.lookup w)
    (h3 : ∀ w, pathMentions p w = true → sc.lookup w = none → ρ w = w) :
    resolvePath .scopeFirst D sc' s t (p.map (Seg.rename ρ)) = resolvePath .scopeFirst D sc s t p := by
  induction p with
  | nil => rfl
  | cons seg rest ih =>
    have e1 := resolveSeg_rename D s t ρ sc sc' seg
      (fun w hw => h1 w (by simp [pathMentions, hw]))
      (fun w hw => h3 w (by simp [pathMentions, hw]))
    have e2 := ih (fun w hw => h1 w (by simp [pathMentions, hw]))
      (fun w hw => h3 w (by simp [pathMentions, hw]))
    simp only [List.map_cons, resolvePath, e1, e2]

/-- A name after the rename. -/
theorem evalRef_rename (D : Decls) (s t : St) (ρ : String → String) (sc sc' : Scope)
    (path : Path) (x : String) (primed : Bool)
    (h1 : ∀ w, (Term.ref path x primed).mentions w = true → sc'.lookup (ρ w) = sc.lookup w)
    (h3 : ∀ w, (Term.ref path x primed).mentions w = true → sc.lookup w = none → ρ w = w) :
    evalRef .scopeFirst D sc' s t (path.map (Seg.rename ρ))
        (if path.isEmpty && !primed then ρ x else x) primed =
      evalRef .scopeFirst D sc s t path x primed := by
  have hp := resolvePath_rename D s t ρ sc sc' path
    (fun w hw => h1 w (by simp [Term.mentions, hw]))
    (fun w hw => h3 w (by simp [Term.mentions, hw]))
  have hmap : (path.map (Seg.rename ρ)).isEmpty = path.isEmpty := by
    cases path <;> rfl
  cases hc : (path.isEmpty && !primed) with
  | false =>
    simp only [evalRef, hmap, hc, hp, Bool.false_eq_true, ↓reduceIte]
  | true =>
    have hm : (Term.ref path x primed).mentions x = true := by simp [Term.mentions, hc]
    have e1 := h1 x hm
    simp only [evalRef, hmap, hc, ↓reduceIte, bound, e1]
    cases hl : sc.lookup x with
    | some v => rfl
    | none => simp only [h3 x hm hl]

/-- The scope under a binder: the conditions of `eval_rename` pass below it. -/
theorem binder_scope (ρ : String → String) (sc sc' : Scope) (z : String) (vv : Val)
    (M : String → Prop)
    (h1 : ∀ w, M w → sc'.lookup (ρ w) = sc.lookup w)
    (h3 : ∀ w, M w → sc.lookup w = none → ρ w = w)
    (h2 : ∀ w, M w → w ≠ z → ρ w ≠ z) :
    (∀ w, M w → ((z, vv) :: sc').lookup (fix ρ z w) = ((z, vv) :: sc).lookup w) ∧
      (∀ w, M w → ((z, vv) :: sc).lookup w = none → fix ρ z w = w) := by
  refine ⟨fun w hw => ?_, fun w hw hl => ?_⟩
  · by_cases hwz : w = z
    · have hf : fix ρ z w = z := by simp [fix, hwz]
      rw [hf, hwz, lookup_cons_self, lookup_cons_self]
    · have hf : fix ρ z w = ρ w := by simp [fix, hwz]
      rw [hf, lookup_cons_of_ne sc' vv (h2 w hw hwz), lookup_cons_of_ne sc vv hwz]
      exact h1 w hw
  · by_cases hwz : w = z
    · simp [fix, hwz]
    · have hf : fix ρ z w = ρ w := by simp [fix, hwz]
      rw [lookup_cons_of_ne sc vv hwz] at hl
      rw [hf]
      exact h3 w hw hl

/-- A, the general form: a rename `ρ` of the names of a term changes no value when the new
scope has under `ρ w` what the old scope has under `w`, a name with no bound value keeps
its name, and no renamed name meets a binder of the term (no capture). -/
theorem eval_rename (D : Decls) (s t : St) :
    ∀ (n : Nat) (ρ : String → String) (sc sc' : Scope) (tm : Term),
    (∀ w, tm.mentions w = true → sc'.lookup (ρ w) = sc.lookup w) →
    (∀ w, tm.mentions w = true → sc.lookup w = none → ρ w = w) →
    (∀ z w, tm.binds z = true → tm.mentions w = true → w ≠ z → ρ w ≠ z) →
    eval .scopeFirst D n sc' s t (tm.rename ρ) = eval .scopeFirst D n sc s t tm := by
  intro n
  induction n with
  | zero =>
    intro ρ sc sc' tm _ _ _
    simp [eval]
  | succ n ih =>
    intro ρ sc sc' tm h1 h3 h2
    cases tm with
    | int v => rfl
    | bool b => rfl
    | setNil => rfl
    | refuse r => rfl
    | unreachable r => rfl
    | ref path x primed =>
      simp only [Term.rename, eval]
      exact evalRef_rename D s t ρ sc sc' path x primed h1 h3
    | call path x args =>
      have hp := resolvePath_rename D s t ρ sc sc' path
        (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
      have ha := atomsInt_rename D s t ρ sc sc' args
        (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
      simp only [Term.rename, eval, hp, ha]
    | enabled path x args =>
      have hp := resolvePath_rename D s t ρ sc sc' path
        (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
      have ha := atomsInt_rename D s t ρ sc sc' args
        (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
      simp only [Term.rename, eval, hp, ha]
    | un op a =>
      have ha := ih ρ sc sc' a (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z w hz hw => h2 z w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      simp only [Term.rename, eval, ha]
    | bin op a b =>
      have ha := ih ρ sc sc' a (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z w hz hw => h2 z w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      have hb := ih ρ sc sc' b (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z w hz hw => h2 z w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      cases op <;> simp only [Term.rename, eval, ha, hb]
    | ite c a b =>
      have h0 := ih ρ sc sc' c (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z w hz hw => h2 z w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      have ha := ih ρ sc sc' a (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z w hz hw => h2 z w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      have hb := ih ρ sc sc' b (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z w hz hw => h2 z w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      simp only [Term.rename, eval, h0, ha, hb]
    | range lo hi =>
      have ha := ih ρ sc sc' lo (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z w hz hw => h2 z w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      have hb := ih ρ sc sc' hi (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z w hz hw => h2 z w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      simp only [Term.rename, eval, ha, hb]
    | setCons e r =>
      have ha := ih ρ sc sc' e (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z w hz hw => h2 z w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      have hb := ih ρ sc sc' r (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z w hz hw => h2 z w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      simp only [Term.rename, eval, ha, hb]
    | letE z v b =>
      have hv := ih ρ sc sc' v (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z' w hz hw => h2 z' w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      have hbody : ∀ vv : Val, eval .scopeFirst D n ((z, vv) :: sc') s t (b.rename (fix ρ z)) =
          eval .scopeFirst D n ((z, vv) :: sc) s t b := by
        intro vv
        have hs := binder_scope ρ sc sc' z vv (fun w => b.mentions w = true)
          (fun w hw => h1 w (by simp [Term.mentions, hw]))
          (fun w hw => h3 w (by simp [Term.mentions, hw]))
          (fun w hw hne => h2 z w (by simp [Term.binds]) (by simp [Term.mentions, hw]) hne)
        refine ih (fix ρ z) _ _ b hs.1 hs.2 (fun z' w hz hw hne => ?_)
        by_cases hwz : w = z
        · have hf : fix ρ z w = w := by simp [fix, hwz]
          rw [hf]
          exact hne
        · have hf : fix ρ z w = ρ w := by simp [fix, hwz]
          rw [hf]
          exact h2 z' w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]) hne
      simp only [Term.rename, eval, hv, hbody]
    | quant all z dom body =>
      have hd := ih ρ sc sc' dom (fun w hw => h1 w (by simp [Term.mentions, hw]))
        (fun w hw => h3 w (by simp [Term.mentions, hw]))
        (fun z' w hz hw => h2 z' w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]))
      have hbody : ∀ v : Int,
          eval .scopeFirst D n ((z, Val.int v) :: sc') s t (body.rename (fix ρ z)) =
            eval .scopeFirst D n ((z, Val.int v) :: sc) s t body := by
        intro v
        have hs := binder_scope ρ sc sc' z (Val.int v) (fun w => body.mentions w = true)
          (fun w hw => h1 w (by simp [Term.mentions, hw]))
          (fun w hw => h3 w (by simp [Term.mentions, hw]))
          (fun w hw hne => h2 z w (by simp [Term.binds]) (by simp [Term.mentions, hw]) hne)
        refine ih (fix ρ z) _ _ body hs.1 hs.2 (fun z' w hz hw hne => ?_)
        by_cases hwz : w = z
        · have hf : fix ρ z w = w := by simp [fix, hwz]
          rw [hf]
          exact hne
        · have hf : fix ρ z w = ρ w := by simp [fix, hwz]
          rw [hf]
          exact h2 z' w (by simp [Term.binds, hz]) (by simp [Term.mentions, hw]) hne
      simp only [Term.rename, eval, hd, hbody]

/-- The conditions of `eval_rename` for the rename of one binder `x` to a name `y` that
does not occur in the scope and is no binder there. -/
theorem ren_conditions (sc : Scope) (x y : String) (vv : Val) (b : Term)
    (hy : b.mentions y = false) (hy' : b.binds y = false) :
    (∀ w, b.mentions w = true → ((y, vv) :: sc).lookup (ren x y w) = ((x, vv) :: sc).lookup w) ∧
      (∀ w, b.mentions w = true → ((x, vv) :: sc).lookup w = none → ren x y w = w) ∧
      (∀ z w, b.binds z = true → b.mentions w = true → w ≠ z → ren x y w ≠ z) := by
  have hwy : ∀ w, b.mentions w = true → w ≠ y := by
    intro w hw h
    rw [h, hy] at hw
    exact Bool.noConfusion hw
  refine ⟨fun w hw => ?_, fun w hw hl => ?_, fun z w hz hw hne => ?_⟩
  · by_cases hwx : w = x
    · have hf : ren x y w = y := by simp [ren, hwx]
      rw [hf, hwx, lookup_cons_self, lookup_cons_self]
    · have hf : ren x y w = w := by simp [ren, hwx]
      rw [hf, lookup_cons_of_ne sc vv (hwy w hw), lookup_cons_of_ne sc vv hwx]
  · by_cases hwx : w = x
    · rw [hwx, lookup_cons_self] at hl
      exact Option.noConfusion hl
    · simp [ren, hwx]
  · by_cases hwx : w = x
    · have hf : ren x y w = y := by simp [ren, hwx]
      rw [hf]
      intro h
      rw [← h, hy'] at hz
      exact Bool.noConfusion hz
    · have hf : ren x y w = w := by simp [ren, hwx]
      rw [hf]
      exact hne

/-- A. ALPHA for `let`: the binder `x` of a `let` may have another name `y` that does not
occur in the scope of the `let` and is no binder there; the value is the same, for each
declaration set, also when `x` or `y` is the name of a state, an action or a property. -/
theorem alpha_let (D : Decls) (n : Nat) (sc : Scope) (s t : St) (x y : String) (v b : Term)
    (hy : b.mentions y = false) (hy' : b.binds y = false) :
    eval .scopeFirst D n sc s t (.letE y v (b.rename (ren x y))) =
      eval .scopeFirst D n sc s t (.letE x v b) := by
  cases n with
  | zero => simp [eval]
  | succ n =>
    have hbody : ∀ vv : Val, eval .scopeFirst D n ((y, vv) :: sc) s t (b.rename (ren x y)) =
        eval .scopeFirst D n ((x, vv) :: sc) s t b := by
      intro vv
      have hc := ren_conditions sc x y vv b hy hy'
      exact eval_rename D s t n (ren x y) _ _ b hc.1 hc.2.1 hc.2.2
    simp only [eval, hbody]

/-- A. ALPHA for `all` and `any`: the same for the binder of a quantifier. -/
theorem alpha_quant (D : Decls) (n : Nat) (sc : Scope) (s t : St) (all : Bool) (x y : String)
    (dom b : Term) (hy : b.mentions y = false) (hy' : b.binds y = false) :
    eval .scopeFirst D n sc s t (.quant all y dom (b.rename (ren x y))) =
      eval .scopeFirst D n sc s t (.quant all x dom b) := by
  cases n with
  | zero => simp [eval]
  | succ n =>
    have hbody : ∀ v : Int,
        eval .scopeFirst D n ((y, Val.int v) :: sc) s t (b.rename (ren x y)) =
          eval .scopeFirst D n ((x, Val.int v) :: sc) s t b := by
      intro v
      have hc := ren_conditions sc x y (Val.int v) b hy hy'
      exact eval_rename D s t n (ren x y) _ _ b hc.1 hc.2.1 hc.2.2
    simp only [eval, hbody]

/-! ## C: the bridge to `TemporalRead.lean` and `WriterFrame.lean` -/

/-- C1. ONE STEP FORMULA of the reference is `readAt` of `WriterFrame.lean`: with the frame
`fr`, framed is "`fr` unchanged, or `F`" and angle is "`fr` changed, and `F`". -/
theorem atom_is_readAt (fr : St → Frame) (F : St → St → Bool) (m : Mode) (s t : St) :
    ∃ b, (RF.atom (fun s => pure (fr s)) (fun s t => pure (F s t))).rd m s t = pure b ∧
      (b = true ↔ readAt m fr (fun a b => F a b = true) s t) := by
  cases m with
  | framed =>
    by_cases h : fr t = fr s
    · exact ⟨true, by simp [RF.rd, readStep, Mode.rd, h], by simp [readAt, h]⟩
    · exact ⟨F s t, by simp [RF.rd, readStep, Mode.rd, h], by simp [readAt, h]⟩
  | angle =>
    by_cases h : fr t = fr s
    · exact ⟨false, by simp [RF.rd, readStep, Mode.rd, h], by simp [readAt, h]⟩
    · exact ⟨F s t, by simp [RF.rd, readStep, Mode.rd, h], by simp [readAt, h]⟩

/-- C2. A NEGATION TAKES THE OTHER READING, and that is the reading of the negated step
formula itself (`neg_read` of `TemporalRead.lean`): `!F` under `eventually` is "changed,
and not F"; under `always` it is "unchanged, or not F". -/
theorem not_atom_is_neg (fr : St → Frame) (F : St → St → Bool) (m : Mode) (s t : St) :
    (RF.not (RF.atom (fun s => pure (fr s)) (fun s t => pure (F s t)))).rd m s t =
      (RF.atom (fun s => pure (fr s)) (fun s t => pure (!F s t))).rd m s t := by
  cases m <;> by_cases h : fr t = fr s <;> simp [RF.rd, readStep, swapMode, Mode.rd, h]

/-- A formula with one frame, with no negation: a state predicate, a step formula, `&&`,
`||`. -/
inductive PF where
  | st (q : St → Bool)
  | act (F : St → St → Bool)
  | and (a b : PF)
  | or (a b : PF)

/-- The formula as the reference reads it, each step formula with the frame `fr`. -/
def PF.rf (fr : St → Frame) : PF → RF
  | .st q => .st (fun s => pure (q s))
  | .act F => .atom (fun s => pure (fr s)) (fun s t => pure (F s t))
  | .and a b => .and (a.rf fr) (b.rf fr)
  | .or a b => .or (a.rf fr) (b.rf fr)

/-- The formula as `TemporalRead.lean` has it. -/
def PF.tf : PF → TF St
  | .st q => .st (fun s => q s = true)
  | .act F => .act (fun s t => F s t = true)
  | .and a b => .and a.tf b.tf
  | .or a b => .or a.tf b.tf

/-- C3. THE READING OF THE REFERENCE IS `TF.polAt`: on each step of a behaviour, a formula
with one frame has under `RF.rd` the truth that the polarity rule with that frame gives
it. -/
theorem rd_is_polAt (fr : St → Frame) (φ : PF) (m : Mode) (τ : Nat → St) (i : Nat) :
    ∃ b, (φ.rf fr).rd m (τ i) (τ (i + 1)) = pure b ∧ (b = true ↔ φ.tf.polAt fr m τ i) := by
  induction φ with
  | st q => exact ⟨q (τ i), rfl, Iff.rfl⟩
  | act F => exact atom_is_readAt fr F m (τ i) (τ (i + 1))
  | and a b iha ihb =>
    obtain ⟨x, hx, hx'⟩ := iha
    obtain ⟨y, hy, hy'⟩ := ihb
    refine ⟨x && y, ?_, ?_⟩
    · cases x <;> simp [PF.rf, RF.rd, hx, hy]
    · simp [PF.tf, TF.polAt, ← hx', ← hy']
  | or a b iha ihb =>
    obtain ⟨x, hx, hx'⟩ := iha
    obtain ⟨y, hy, hy'⟩ := ihb
    refine ⟨x || y, ?_, ?_⟩
    · cases x <;> simp [PF.rf, RF.rd, hx, hy]
    · simp [PF.tf, TF.polAt, ← hx', ← hy']

/-- A result that is `true`. -/
theorem pure_true_of {b : Bool} {r : Res Bool} (h1 : r = pure b) (h2 : r = pure true) :
    b = true := by
  rw [h1] at h2
  exact Except.ok.inj h2

/-- C4. `always { eventually { F } }` of the reference (infinitely many steps where the
angle reading of `F` is true) is `always (eventually F)` of `TF.polAt`. -/
theorem ae_is_polAt (fr : St → Frame) (φ : PF) (m : Mode) (τ : Nat → St) :
    (∀ i, ∃ j, i ≤ j ∧ (φ.rf fr).rd .angle (τ j) (τ (j + 1)) = pure true) ↔
      (TF.always (TF.eventually φ.tf)).polAt fr m τ 0 := by
  constructor
  · intro h j _
    obtain ⟨k, hk, hr⟩ := h j
    obtain ⟨b, hb, hiff⟩ := rd_is_polAt fr φ .angle τ k
    exact ⟨k, hk, hiff.mp (pure_true_of hb hr)⟩
  · intro h i
    obtain ⟨k, hk, hp⟩ := h i (Nat.zero_le i)
    obtain ⟨b, hb, hiff⟩ := rd_is_polAt fr φ .angle τ k
    refine ⟨k, hk, ?_⟩
    rw [hb, hiff.mpr hp]

/-- C4. `eventually { always { F } }` of the reference (from some step on the framed
reading of `F` is true) is `eventually (always F)` of `TF.polAt`. -/
theorem ea_is_polAt (fr : St → Frame) (φ : PF) (m : Mode) (τ : Nat → St) :
    (∃ i, ∀ j, i ≤ j → (φ.rf fr).rd .framed (τ j) (τ (j + 1)) = pure true) ↔
      (TF.eventually (TF.always φ.tf)).polAt fr m τ 0 := by
  constructor
  · intro ⟨i, h⟩
    refine ⟨i, Nat.zero_le i, fun k hk => ?_⟩
    obtain ⟨b, hb, hiff⟩ := rd_is_polAt fr φ .framed τ k
    exact hiff.mp (pure_true_of hb (h k hk))
  · intro ⟨i, _, h⟩
    refine ⟨i, fun k hk => ?_⟩
    obtain ⟨b, hb, hiff⟩ := rd_is_polAt fr φ .framed τ k
    rw [hb, hiff.mpr (h k hk)]

/-- C5. THE WRITER: a step formula `P` that a context writes over its own states (`w` shows
them: the frame of the context) is `writerReading` of `WriterFrame.lean` on the states of
the writer. -/
theorem writer_bridge (w : St → Frame) (P : Frame → Frame → Bool) (m : Mode) (τ : Nat → St)
    (i : Nat) :
    ∃ b, (RF.atom (fun s => pure (w s)) (fun s t => pure (P (w s) (w t)))).rd m (τ i) (τ (i + 1)) =
        pure b ∧
      (b = true ↔
        writerReading (fun x : Frame => x) (TF.act (fun a b => P a b = true)) m
          (fun k => w (τ k)) i) := by
  obtain ⟨b, hb, hiff⟩ := atom_is_readAt w (fun s t => P (w s) (w t)) m (τ i) (τ (i + 1))
  refine ⟨b, hb, hiff.trans ?_⟩
  cases m <;> simp [writerReading, TF.lift, TF.polAt, readAt, liftStep]

/-- C5. THE DECLARER: a step invariant `P` of a copy `c`, read by name, is
`declarerReading` of `WriterFrame.lean`: it has the frame of the copy. -/
theorem declarer_bridge (c : St → Frame) (P : Frame → Frame → Bool) (m : Mode) (τ : Nat → St)
    (i : Nat) :
    ∃ b, (RF.atom (fun s => pure (c s)) (fun s t => pure (P (c s) (c t)))).rd m (τ i) (τ (i + 1)) =
        pure b ∧
      (b = true ↔ declarerReading c (TF.act (fun a b => P a b = true)) m τ i) := by
  obtain ⟨b, hb, hiff⟩ := atom_is_readAt c (fun s t => P (c s) (c t)) m (τ i) (τ (i + 1))
  refine ⟨b, hb, hiff.trans ?_⟩
  cases m <;> simp [declarerReading, TF.lift, TF.polAt, readAt, liftStep]

/-! ## D: a step invariant as its declaration -/

/-- A STEP INVARIANT IS ONE STEP FORMULA with the frame of the context that declares
it, around its whole body, when it is no formula of an owner over reads of its instances
(`formulaT`; the next theorems have that case). -/
theorem declared_step (w : World) (n : Nat) (c : Ctx) (pr : Property)
    (h : isStep w.proj c.files pr.body = true)
    (ho : formulaT w.proj c.files pr.body = false) :
    declared w (n + 1) c pr =
      .atom (frame w n c) (fun s t => (reading w n c [] pr.body).rd .framed s t) := by
  simp only [declared, h, ho, ↓reduceIte, Bool.false_eq_true]

/-- AN INVARIANT OF AN OWNER THAT READS A STEP INVARIANT OF AN INSTANCE is "the owner
is unchanged" or the reading of its body. -/
theorem declared_formula (w : World) (n : Nat) (c : Ctx) (pr : Property)
    (h : isStep w.proj c.files pr.body = true)
    (ho : formulaT w.proj c.files pr.body = true) :
    declared w (n + 1) c pr =
      .or (.atom (frame w n c) (fun _ _ => pure false)) (reading w n c [] pr.body) := by
  simp only [declared, h, ho, ↓reduceIte]

/-- ON A STEP THAT LEAVES THE COPY UNCHANGED A STEP INVARIANT HOLDS, whatever its body
is: the body is not read (`tests/generated/reference/r1_whole_frame`: `n' >= n && n < 5`
with `n = 7` holds for a copy that takes no step). It holds for a formula of an owner too. -/
theorem declared_unchanged (w : World) (n : Nat) (c : Ctx) (pr : Property)
    (h : isStep w.proj c.files pr.body = true) (s t : St) (fr : Frame)
    (hs : frame w n c s = pure fr) (ht : frame w n c t = pure fr) :
    (declared w (n + 1) c pr).rd .framed s t = pure true := by
  cases ho : formulaT w.proj c.files pr.body with
  | false =>
    rw [declared_step w n c pr h ho]
    simp [RF.rd, hs, ht, readStep, Mode.rd]
  | true =>
    rw [declared_formula w n c pr h ho]
    simp [RF.rd, hs, ht, readStep, Mode.rd]

/-- AT AN ANGLE PLACE THE NAME OF A FORMULA OF AN OWNER IS ITS BODY AT THAT PLACE: each
read of the body has the angle reading with the frame of its own instance; the frame of the
owner adds nothing (`tests/generated/reference/r2_owner_formula`: `invariant q { a.up }`
under `always { eventually { q } }` is "`a` changed, and `a.up`"). The old declaration read
"the owner changed, and (`a` is unchanged, or `a.up`)", which each step of another instance
satisfies. -/
theorem declared_formula_angle (w : World) (n : Nat) (c : Ctx) (pr : Property)
    (h : isStep w.proj c.files pr.body = true)
    (ho : formulaT w.proj c.files pr.body = true) (s t : St) (a b : Frame)
    (hs : frame w n c s = pure a) (ht : frame w n c t = pure b) :
    (declared w (n + 1) c pr).rd .angle s t = (reading w n c [] pr.body).rd .angle s t := by
  rw [declared_formula w n c pr h ho]
  simp [RF.rd, hs, ht, readStep, Mode.rd]

/-! ## The static refusal of a read with no sign -/

/-- A property with no static refusal has the verdict of its readings. -/
theorem propVerdict_none (m : Model) (c : Ctx) (pr : Property)
    (h : signRefusal m.w.proj c.files pr = none) : propVerdict m c pr = propVerdictR m c pr := by
  unfold propVerdict
  rw [h]

/-- A property with a static refusal is refused with the reason of the read. -/
theorem propVerdict_some (m : Model) (c : Ctx) (pr : Property) (r : String)
    (h : signRefusal m.w.proj c.files pr = some r) : propVerdict m c pr = .refused r := by
  unfold propVerdict
  rw [h]

/-! ## The reading of both signs under `==`, `!=`, `<=>` -/

/-- THE READING OF `A == B` WITH A SIDE THAT READS AN INVARIANT BY NAME is the reading of both
signs over the readings of the two sides. Before the repair the reference refused the term
("its sign is not known"). -/
theorem reading_eqN (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h2 : namedT w.proj deepFuel c.files (sc.map (·.1)) (.bin .eq a b) = true) :
    reading w (n + 1) c sc (.bin .eq a b) =
      RF.sides false (reading w n c sc a) (reading w n c sc b) := by
  simp only [reading, h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- The reading of `A != B` with a side that reads an invariant by name. -/
theorem reading_neN (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h2 : namedT w.proj deepFuel c.files (sc.map (·.1)) (.bin .ne a b) = true) :
    reading w (n + 1) c sc (.bin .ne a b) =
      RF.sides true (reading w n c sc a) (reading w n c sc b) := by
  simp only [reading, h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- The reading of `A <=> B` with a side that reads an invariant by name. -/
theorem reading_iffN (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h2 : namedT w.proj deepFuel c.files (sc.map (·.1)) (.bin .iff a b) = true) :
    reading w (n + 1) c sc (.bin .iff a b) =
      RF.sides false (reading w n c sc a) (reading w n c sc b) := by
  simp only [reading, h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- WHAT THE READING OF BOTH SIGNS SAYS ON A STEP. With `x`, `y` the values of the two sides
in the mode of the place and `x'`, `y'` their values in the other mode: `==` and `<=>` are
`(x && y) || (!x' && !y')`, and `!=` is `(x && !y') || (!x' && y)`. Each side is read at each
sign. -/
theorem sides_rd (a b : RF) (m : Mode) (s t : St) (x y x' y' : Bool)
    (ha : a.rd m s t = .ok x) (hb : b.rd m s t = .ok y)
    (ha' : a.rd (swapMode m) s t = .ok x') (hb' : b.rd (swapMode m) s t = .ok y') :
    (RF.sides false a b).rd m s t = .ok ((x && y) || (!x' && !y')) ∧
    (RF.sides true a b).rd m s t = .ok ((x && !y') || (!x' && y)) := by
  constructor
  · simp only [RF.sides, Bool.false_eq_true, ↓reduceIte, RF.rd, ha, hb, ha', hb']
    cases x <;> cases y <;> cases x' <;> cases y' <;> rfl
  · simp only [RF.sides, ↓reduceIte, RF.rd, ha, hb, ha', hb']
    cases x <;> cases y <;> cases x' <;> cases y' <;> rfl

/-- THE STATIC TEST UNDER `==`, `!=`, `<=>`: a comparison that reads an invariant by name is
searched side by side; the comparison itself is no read with no sign. -/
theorem signErr_sides (p : Project) (files : List File) (bs : List String) (op : Op2)
    (a b : Term) (hop : op = .eq ∨ op = .ne ∨ op = .iff)
    (h : namedT p deepFuel files bs (.bin op a b) = true) :
    signErr p files bs (.bin op a b) = (signErr p files bs a).or (signErr p files bs b) := by
  rcases hop with h1 | h1 | h1 <;> subst h1 <;> simp only [signErr, h, ↓reduceIte] <;>
    cases signErr p files bs a <;> rfl

end Talia.Ref
