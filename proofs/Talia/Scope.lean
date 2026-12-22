import Talia.Core

/-!
# The names that a file sees: a rule of non-interference

Code: `src/modules/resolution.rs`
(`environment`: the file's own names, then the names of each `use ... *`; a clash of the two
is an error; a name in neither is looked up as a built-in).

A model is a set of files. Each file declares names, loads files with `use g *`, and calls
names without a qualifier. A call of a name resolves to the file's own declaration, to a
declaration of a loaded file, to a built-in, or to an error. The rule is "a file sees its own names
and the names of the files that it loads", as non-interference: the
meaning of a file does not change when a file that it does not load (directly or through
loads) changes.

The options. A `clash` option decides a name that a loaded file and a built-in both have; a `body`
option decides a call of a built-in in the body of a loaded file when another file declares the name:
- clash-A and body-A (today's rule, `resolveA`): own names, then loaded names, then built-ins.
- clash-B (`resolveB5`): own names, then built-ins, then loaded names (`cell.max` stays
  available, qualified).
- body-B as an error at the cell's call (`resolveB6`): a call that would run the built-in is
  an error when any file of the model declares the name.
- body-B as an error at the entry's declaration (`meaningB6entry`): a file is refused when it
  declares a built-in name that a file it loads calls as the built-in.
-/

set_option linter.unusedSectionVars false

namespace Talia

open Classical

/-- What a call of a name without a qualifier runs. -/
inductive Res (F : Type) where
  | own
  | loaded (g : F)
  | builtin
  | error

section Scope

variable {F N : Type}

/-- The files of a model: what each declares, loads with `use g *`, and calls without a
qualifier. -/
structure Files (F N : Type) where
  decl : F → N → Prop
  loads : F → F → Prop
  calls : F → N → Prop

/-- Two models agree on every file that `f` loads, `f` and the files loaded through loads
included: the same declarations, loads and calls. -/
def AgreeOn (p q : Files F N) (f : F) : Prop :=
  ∀ g, Star p.loads f g → p.decl g = q.decl g ∧ p.loads g = q.loads g ∧ p.calls g = q.calls g

/-- The rule of scope as non-interference: the meaning of a file is the same in two
models that agree on the files it loads. -/
def NonInterference {β : Type} (meaning : Files F N → F → β) : Prop :=
  ∀ p q f, AgreeOn p q f → meaning p f = meaning q f

/-- Own name, then a loaded name, then a built-in. -/
noncomputable def pickA (own : Prop) (cand : F → Prop) (bi : Prop) : Res F :=
  if own then .own else if h : ∃ g, cand g then .loaded (Classical.choose h)
  else if bi then .builtin else .error

/-- Own name, then a built-in, then a loaded name. -/
noncomputable def pickB (own : Prop) (cand : F → Prop) (bi : Prop) : Res F :=
  if own then .own else if bi then .builtin
  else if h : ∃ g, cand g then .loaded (Classical.choose h) else .error

/-- clash-A and body-A, today's rule (`resolution.rs`). Two loaded files that declare the name are
an error in the code; here one of them is taken. -/
noncomputable def resolveA (bi : N → Prop) (p : Files F N) (f : F) (n : N) : Res F :=
  pickA (p.decl f n) (fun g => p.loads f g ∧ p.decl g n) (bi n)

/-- clash-B: a built-in wins over a name of a loaded file. -/
noncomputable def resolveB5 (bi : N → Prop) (p : Files F N) (f : F) (n : N) : Res F :=
  pickB (p.decl f n) (fun g => p.loads f g ∧ p.decl g n) (bi n)

/-- body-B with the error at the cell's call: a call that would run the built-in is an error
when any file of the model declares the name. -/
noncomputable def resolveB6 (bi : N → Prop) (p : Files F N) (f : F) (n : N) : Res F :=
  pickA (p.decl f n) (fun g => p.loads f g ∧ p.decl g n) (bi n ∧ ¬ ∃ g, p.decl g n)

/-- body-B with the error at the entry's declaration: file `f` is refused when it declares a
built-in name that a file it loads calls as the built-in. -/
def RefusedB6 (bi : N → Prop) (p : Files F N) (f : F) : Prop :=
  ∃ n g, p.decl f n ∧ bi n ∧ Star p.loads f g ∧ g ≠ f ∧ p.calls g n ∧
    resolveA bi p g n = .builtin

/-- The meaning of a file under the entry-side body-B: whether it is refused, and what each of
its calls runs. -/
noncomputable def meaningB6entry (bi : N → Prop) (p : Files F N) (f : F) :
    Prop × (N → Res F) :=
  (RefusedB6 bi p f, resolveA bi p f)

/-- The files that `f` loads are the same in two models that agree on them. -/
theorem agree_star {p q : Files F N} {f : F} (h : AgreeOn p q f) (g : F) :
    Star p.loads f g ↔ Star q.loads f g := by
  constructor
  · intro hs
    induction hs with
    | refl => exact Star.refl
    | @tail b c hb hbc ih =>
      have e := (h b hb).2.1
      exact Star.tail ih (by rw [← e]; exact hbc)
  · intro hs
    induction hs with
    | refl => exact Star.refl
    | @tail b c hb hbc ih =>
      have e := (h b ih).2.1
      exact Star.tail ih (by rw [e]; exact hbc)

/-- Agreement on `f` gives agreement on each file that `f` loads. -/
theorem agree_down {p q : Files F N} {f g : F} (h : AgreeOn p q f) (hg : Star p.loads f g) :
    AgreeOn p q g :=
  fun k hk => h k (Star.trans hg hk)

/-- The two inputs of a resolution in `f` are the same in two models that agree on `f`. -/
theorem agree_inputs {p q : Files F N} {f : F} (h : AgreeOn p q f) (n : N) :
    p.decl f n = q.decl f n ∧
      (fun g => p.loads f g ∧ p.decl g n) = (fun g => q.loads f g ∧ q.decl g n) := by
  have hf := h f Star.refl
  refine ⟨congrFun hf.1 n, funext fun g => propext ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · have hg := h g (Star.single h1)
    exact ⟨by rw [← hf.2.1]; exact h1, by rw [← hg.1]; exact h2⟩
  · have h1' : p.loads f g := by rw [hf.2.1]; exact h1
    have hg := h g (Star.single h1')
    exact ⟨h1', by rw [hg.1]; exact h2⟩

/-- clash-A and body-A meet the rule. -/
theorem resolveA_ni (bi : N → Prop) : NonInterference (F := F) (fun p f => resolveA bi p f) := by
  intro p q f h
  funext n
  have ⟨h1, h2⟩ := agree_inputs h n
  show pickA _ _ _ = pickA _ _ _
  rw [h1, h2]

/-- clash-B meets the rule. -/
theorem resolveB5_ni (bi : N → Prop) :
    NonInterference (F := F) (fun p f => resolveB5 bi p f) := by
  intro p q f h
  funext n
  have ⟨h1, h2⟩ := agree_inputs h n
  show pickB _ _ _ = pickB _ _ _
  rw [h1, h2]

/-- body-B with the error at the entry's declaration meets the rule: the cell's calls keep the
built-in, and the refusal belongs to the entry, which loads the cell. -/
theorem meaningB6entry_ni (bi : N → Prop) :
    NonInterference (F := F) (fun p f => meaningB6entry bi p f) := by
  intro p q f h
  have hres : resolveA bi p f = resolveA bi q f := resolveA_ni bi p q f h
  have href : RefusedB6 bi p f = RefusedB6 bi q f := by
    apply propext
    constructor
    · intro ⟨n, g, hd, hb, hs, hne, hc, hr⟩
      have hg := h g hs
      have hf := h f Star.refl
      refine ⟨n, g, by rw [← hf.1]; exact hd, hb, (agree_star h g).1 hs, hne,
        by rw [← hg.2.2]; exact hc, ?_⟩
      have e : resolveA bi p g = resolveA bi q g := resolveA_ni bi p q g (agree_down h hs)
      rw [← e]
      exact hr
    · intro ⟨n, g, hd, hb, hs, hne, hc, hr⟩
      have hs' := (agree_star h g).2 hs
      have hg := h g hs'
      have hf := h f Star.refl
      refine ⟨n, g, by rw [hf.1]; exact hd, hb, hs', hne, by rw [hg.2.2]; exact hc, ?_⟩
      have e : resolveA bi p g = resolveA bi q g := resolveA_ni bi p q g (agree_down h hs')
      rw [e]
      exact hr
  show (RefusedB6 bi p f, resolveA bi p f) = (RefusedB6 bi q f, resolveA bi q f)
  rw [href, hres]

/-! ## The models of the clash rule and the body rule

Two files: `true` is the entry `main.tal`, `false` is `cell.tal`. One name, `max`, a
built-in. -/

/-- The entry loads the cell and declares `fn max`; the cell calls `max` and declares
none. -/
def d6Model : Files Bool Unit :=
  ⟨fun f _ => f = true, fun f g => f = true ∧ g = false, fun f _ => f = false⟩

/-- The body rule without the entry's `fn max`. -/
def d6Plain : Files Bool Unit :=
  ⟨fun _ _ => False, fun f g => f = true ∧ g = false, fun f _ => f = false⟩

/-- The two models agree on every file that the cell loads (the cell loads none). -/
theorem d6_agree : AgreeOn d6Model d6Plain false := by
  intro g hg
  have e : g = false := by
    cases hg with
    | refl => rfl
    | tail _ hs => exact hs.2
  subst e
  refine ⟨funext fun _ => propext ⟨fun h => absurd h (by decide : ¬ (false = true)), fun h => h.elim⟩,
    rfl, rfl⟩

/-- body-B with the error at the cell's call breaks the rule: the entry's `fn max`, a file
that the cell does not load, turns the cell's call from the built-in into an error. -/
theorem resolveB6_breaks :
    resolveB6 (fun _ => True) d6Model false () = .error ∧
      resolveB6 (fun _ => True) d6Plain false () = .builtin ∧
      ¬ NonInterference (F := Bool) (fun p f => resolveB6 (fun _ : Unit => True) p f) := by
  have h1 : resolveB6 (fun _ => True) d6Model false () = .error := by
    unfold resolveB6 pickA
    have a : ¬ d6Model.decl false () := fun h => absurd h (by decide : ¬ (false = true))
    have b : ¬ ∃ g, d6Model.loads false g ∧ d6Model.decl g () :=
      fun ⟨_, h, _⟩ => absurd h.1 (by decide : ¬ (false = true))
    have c : ¬ (True ∧ ¬ ∃ g, d6Model.decl g ()) := fun ⟨_, h⟩ => h ⟨true, rfl⟩
    rw [if_neg a, dif_neg b, if_neg c]
  have h2 : resolveB6 (fun _ => True) d6Plain false () = .builtin := by
    unfold resolveB6 pickA
    have a : ¬ d6Plain.decl false () := fun h => h
    have b : ¬ ∃ g, d6Plain.loads false g ∧ d6Plain.decl g () := fun ⟨_, _, h⟩ => h
    have c : True ∧ ¬ ∃ g, d6Plain.decl g () := ⟨trivial, fun ⟨_, h⟩ => h⟩
    rw [if_neg a, dif_neg b, if_pos c]
  refine ⟨h1, h2, fun h => ?_⟩
  have := congrFun (h d6Model d6Plain false d6_agree) ()
  change resolveB6 _ d6Model false () = resolveB6 _ d6Plain false () at this
  rw [h1, h2] at this
  exact Res.noConfusion this

/-- body-A gives the cell's call the built-in, and the entry is not refused under the
entry-side body-B only when it has no `fn max`. -/
theorem d6_options :
    resolveA (fun _ => True) d6Model false () = .builtin ∧
      RefusedB6 (fun _ => True) d6Model true ∧ ¬ RefusedB6 (fun _ => True) d6Plain true := by
  have hA : resolveA (fun _ => True) d6Model false () = .builtin := by
    unfold resolveA pickA
    have a : ¬ d6Model.decl false () := fun h => absurd h (by decide : ¬ (false = true))
    have b : ¬ ∃ g, d6Model.loads false g ∧ d6Model.decl g () :=
      fun ⟨_, h, _⟩ => absurd h.1 (by decide : ¬ (false = true))
    rw [if_neg a, dif_neg b, if_pos trivial]
  refine ⟨hA, ⟨(), false, rfl, trivial, Star.single ⟨rfl, rfl⟩, by decide, rfl, hA⟩, ?_⟩
  intro ⟨_, _, hd, _⟩
  exact hd

/-- The entry loads the cell; the cell declares `fn max`; the entry calls `max`. -/
def d5Model : Files Bool Unit :=
  ⟨fun f _ => f = false, fun f g => f = true ∧ g = false, fun f _ => f = true⟩

/-- Both options meet the rule and they give different meanings to the entry's call: the
cell's `max` under A, the built-in under B. Non-interference cannot choose between them. -/
theorem d5_both_pass :
    NonInterference (F := Bool) (fun p f => resolveA (fun _ : Unit => True) p f) ∧
      NonInterference (F := Bool) (fun p f => resolveB5 (fun _ : Unit => True) p f) ∧
      resolveA (fun _ => True) d5Model true () = .loaded false ∧
      resolveB5 (fun _ => True) d5Model true () = .builtin := by
  refine ⟨resolveA_ni _, resolveB5_ni _, ?_, ?_⟩
  · unfold resolveA pickA
    have a : ¬ d5Model.decl true () := fun h => absurd h (by decide : ¬ (true = false))
    have b : ∃ g, d5Model.loads true g ∧ d5Model.decl g () := ⟨false, ⟨rfl, rfl⟩, rfl⟩
    rw [if_neg a, dif_pos b]
    have hc := Classical.choose_spec b
    have e : Classical.choose b = false := hc.1.2
    rw [e]
  · unfold resolveB5 pickB
    have a : ¬ d5Model.decl true () := fun h => absurd h (by decide : ¬ (true = false))
    rw [if_neg a, if_pos trivial]

end Scope

end Talia
