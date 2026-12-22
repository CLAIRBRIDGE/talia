import Talia.ContextPlaces

namespace Talia

section Core

variable {S : Type}

def InductiveUnder (M : Sys S) (typed P : S → Prop) : Prop :=
  (∀ s, M.init s → P s) ∧ ∀ s t, typed s → P s → M.step s t → P t

theorem inductive_state_job {M : Sys S} {typed P : S → Prop} (types : StateJob M typed)
    (h : InductiveUnder M typed P) : StateJob M P :=
  fun s reach => Sys.Reach.induct (M := M) (motive := fun x => typed x ∧ P x)
    (fun x init => ⟨types x (Sys.Reach.init init), h.1 x init⟩)
    (fun x y rx ih step => ⟨types y (rx.step step), h.2 x y ih.1 ih.2 step⟩) s reach |>.2

theorem not_inductive_of_step {M : Sys S} {typed P : S → Prop} {s t : S} (ht : typed s) (hp : P s)
    (step : M.step s t) (bad : ¬ P t) : ¬ InductiveUnder M typed P :=
  fun h => bad (h.2 s t ht hp step)

theorem joint_inductive_state_job {M : Sys S} {typed P : S → Prop}
    (init : ∀ s, M.init s → typed s ∧ P s)
    (step : ∀ s t, typed s → P s → M.step s t → typed t ∧ P t) : StateJob M P := by
  intro s reach
  have both : typed s ∧ P s := by
    refine Sys.Reach.induct (M := M) (motive := fun x => typed x ∧ P x) init ?_ s reach
    intro x y _ ih st
    exact step x y ih.1 ih.2 st
  exact both.2

end Core

section Frame

variable {P S Aux : Type}

def InductiveFrame (p : Aux → SymbolicProgram P S) (typed : S → Prop)
    (constraints retained : List (SymbolicValuation S Aux → Prop)) (v : SymbolicValuation S Aux) : Prop :=
  typed (v.state 0) ∧ (p v.auxiliary).stepAssertion (v.selector 0) (v.state 0) (v.state 1) ∧
    (∀ c ∈ constraints, c v) ∧ ∀ e ∈ retained, ¬ e v

theorem frame_answer_iff (p : Aux → SymbolicProgram P S) (typed : S → Prop) (aux : Aux)
    (property : S → Prop) :
    (¬ ∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧
      InductiveFrame p typed [fun w => property (w.state 0)] [] v ∧ ¬ property (v.state 1)) ↔
    ∀ s t, typed s → property s → (p aux).system.toSys.step s t → property t := by
  constructor
  · intro none s t ht hp ⟨a, step⟩
    apply Classical.byContradiction
    intro bad
    apply none
    refine ⟨⟨fun i => if i = 0 then s else t, fun _ => a.id, aux⟩, rfl, ⟨show typed s from ht,
      Or.inr ⟨a, rfl, by simpa using step⟩, by simpa using hp, by simp⟩, by simpa using bad⟩
  · rintro all ⟨v, rfl, ⟨ht, step, hc, _⟩, bad⟩
    have hp : property (v.state 0) := hc _ (List.mem_singleton_self _)
    rcases step with ⟨_, same⟩ | ⟨a, _, ha⟩
    · exact bad (same ▸ hp)
    · exact bad (all _ _ ht hp ⟨a, ha⟩)

theorem inductive_holds_sound (p : Aux → SymbolicProgram P S) (typed : S → Prop) (aux : Aux)
    (property : S → Prop) (types : StateJob (p aux).system.toSys typed)
    (base : ∀ s, (p aux).system.init s → property s)
    (frame : ¬ ∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧
      InductiveFrame p typed [fun w => property (w.state 0)] [] v ∧ ¬ property (v.state 1)) :
    StateJob (p aux).system.toSys property :=
  inductive_state_job types ⟨base, (frame_answer_iff p typed aux property).mp frame⟩

theorem not_inductive_sound (p : Aux → SymbolicProgram P S) (typed : S → Prop) (aux : Aux)
    (property : S → Prop)
    (found : ∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧
      InductiveFrame p typed [fun w => property (w.state 0)] [] v ∧ ¬ property (v.state 1)) :
    ¬ InductiveUnder (p aux).system.toSys typed property :=
  fun h => (frame_answer_iff p typed aux property).mpr h.2 found

theorem frame_constraint_iff (p : Aux → SymbolicProgram P S) (typed : S → Prop)
    (before after retained : List (SymbolicValuation S Aux → Prop))
    (around : Prop → SymbolicValuation S Aux → Prop) {old new : SymbolicValuation S Aux → Prop}
    (agree : ∀ v, InductiveFrame p typed (before ++ after) retained v → (old v ↔ new v))
    (v : SymbolicValuation S Aux) :
    InductiveFrame p typed (before ++ ContextPlace.fill around old :: after) retained v ↔
      InductiveFrame p typed (before ++ ContextPlace.fill around new :: after) retained v := by
  have split : ∀ x : SymbolicValuation S Aux → Prop,
      (∀ c ∈ before ++ x :: after, c v) ↔ (x v ∧ ∀ c ∈ before ++ after, c v) := by
    intro x
    simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  have hole : InductiveFrame p typed (before ++ after) retained v →
      (ContextPlace.fill around old v ↔ ContextPlace.fill around new v) :=
    fun others => by simp only [ContextPlace.fill, propext (agree v others)]
  constructor
  · rintro ⟨ht, hs, hc, hr⟩
    obtain ⟨hx, rest⟩ := (split _).mp hc
    exact ⟨ht, hs, (split _).mpr ⟨(hole ⟨ht, hs, rest, hr⟩).mp hx, rest⟩, hr⟩
  · rintro ⟨ht, hs, hc, hr⟩
    obtain ⟨hx, rest⟩ := (split _).mp hc
    exact ⟨ht, hs, (split _).mpr ⟨(hole ⟨ht, hs, rest, hr⟩).mpr hx, rest⟩, hr⟩

theorem frame_retained_iff (p : Aux → SymbolicProgram P S) (typed : S → Prop)
    (constraints before after : List (SymbolicValuation S Aux → Prop))
    (around : Prop → SymbolicValuation S Aux → Prop) {old new : SymbolicValuation S Aux → Prop}
    (agree : ∀ v, InductiveFrame p typed constraints (before ++ after) v → (old v ↔ new v))
    (v : SymbolicValuation S Aux) :
    InductiveFrame p typed constraints (before ++ ContextPlace.fill around old :: after) v ↔
      InductiveFrame p typed constraints (before ++ ContextPlace.fill around new :: after) v := by
  have split : ∀ x : SymbolicValuation S Aux → Prop,
      (∀ e ∈ before ++ x :: after, ¬ e v) ↔ (¬ x v ∧ ∀ e ∈ before ++ after, ¬ e v) := by
    intro x
    simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  have hole : InductiveFrame p typed constraints (before ++ after) v →
      (ContextPlace.fill around old v ↔ ContextPlace.fill around new v) :=
    fun others => by simp only [ContextPlace.fill, propext (agree v others)]
  constructor
  · rintro ⟨ht, hs, hc, hr⟩
    obtain ⟨hx, rest⟩ := (split _).mp hr
    exact ⟨ht, hs, hc, (split _).mpr ⟨fun bad => hx ((hole ⟨ht, hs, hc, rest⟩).mpr bad), rest⟩⟩
  · rintro ⟨ht, hs, hc, hr⟩
    obtain ⟨hx, rest⟩ := (split _).mp hr
    exact ⟨ht, hs, hc, (split _).mpr ⟨fun bad => hx ((hole ⟨ht, hs, hc, rest⟩).mp bad), rest⟩⟩

theorem frame_question_iff (p : Aux → SymbolicProgram P S) (typed : S → Prop)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    (around : Prop → SymbolicValuation S Aux → Prop) {old new : SymbolicValuation S Aux → Prop}
    (agree : ∀ v, InductiveFrame p typed constraints retained v → (old v ↔ new v)) :
    (∃ v, InductiveFrame p typed constraints retained v ∧ around (old v) v) ↔
      (∃ v, InductiveFrame p typed constraints retained v ∧ around (new v) v) :=
  ⟨fun ⟨v, h, q⟩ => ⟨v, h, by rwa [← propext (agree v h)]⟩,
    fun ⟨v, h, q⟩ => ⟨v, h, by rwa [propext (agree v h)]⟩⟩

theorem frame_guard_iff (p : Aux → SymbolicProgram P S) (id : Nat) (around : Prop → S → Prop)
    {old new : Aux → S → Prop} (typed : S → Prop) (constraints retained : List (SymbolicValuation S Aux → Prop))
    (agree : ∀ v : SymbolicValuation S Aux, typed (v.state 0) → (∀ c ∈ constraints, c v) →
      (∀ e ∈ retained, ¬ e v) → (old v.auxiliary (v.state 0) ↔ new v.auxiliary (v.state 0)))
    (v : SymbolicValuation S Aux) :
    InductiveFrame (fun aux => (p aux).plugStep id around (old aux)) typed constraints retained v ↔
      InductiveFrame (fun aux => (p aux).plugStep id around (new aux)) typed constraints retained v := by
  constructor
  · rintro ⟨ht, hs, hc, hr⟩
    exact ⟨ht, ((p v.auxiliary).plugStep_assertion_iff id around (agree v ht hc hr) _).mp hs, hc, hr⟩
  · rintro ⟨ht, hs, hc, hr⟩
    exact ⟨ht, ((p v.auxiliary).plugStep_assertion_iff id around (agree v ht hc hr) _).mpr hs, hc, hr⟩

theorem frame_write_iff {B V : Type} (p : Aux → SymbolicProgram P S) (id : Nat) {around : (B → V) → S → S}
    {scope : S → B → Prop} (reads : ReadsOn around scope) {old new : Aux → S → B → V} (typed : S → Prop)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    (agree : ∀ v : SymbolicValuation S Aux, typed (v.state 0) → (∀ c ∈ constraints, c v) →
      (∀ e ∈ retained, ¬ e v) → ∀ b, scope (v.state 0) b →
        old v.auxiliary (v.state 0) b = new v.auxiliary (v.state 0) b)
    (v : SymbolicValuation S Aux) :
    InductiveFrame (fun aux => (p aux).plugWrite id around (old aux)) typed constraints retained v ↔
      InductiveFrame (fun aux => (p aux).plugWrite id around (new aux)) typed constraints retained v := by
  constructor
  · rintro ⟨ht, hs, hc, hr⟩
    exact ⟨ht, ((p v.auxiliary).plugWrite_assertion_iff reads (agree v ht hc hr) _).mp hs, hc, hr⟩
  · rintro ⟨ht, hs, hc, hr⟩
    exact ⟨ht, ((p v.auxiliary).plugWrite_assertion_iff reads (agree v ht hc hr) _).mpr hs, hc, hr⟩

def WritesTyped (p : SymbolicProgram P S) (typed : S → Prop) (stepError : SymbolicAction S → S → Prop) :
    Prop :=
  ∀ a ∈ p.actions, a.id ≠ 0 → ∀ s, typed s → a.guard s → ¬ stepError a s → typed (a.next s)

def InitTyped (p : SymbolicProgram P S) (typed : S → Prop) (initError : P → Prop) : Prop :=
  ∀ b ∈ p.paths, p.guard b → ¬ initError b → typed (p.written b)

def stepErrorAt (p : Aux → SymbolicProgram P S) (stepError : Aux → SymbolicAction S → S → Prop)
    (v : SymbolicValuation S Aux) : Prop :=
  ∃ a ∈ (p v.auxiliary).actions, a.id ≠ 0 ∧ v.selector 0 = a.id ∧ a.guard (v.state 0) ∧
    stepError v.auxiliary a (v.state 0)

theorem frame_state_one_typed (p : Aux → SymbolicProgram P S) (typed : S → Prop)
    (stepError : Aux → SymbolicAction S → S → Prop)
    (contract : ∀ aux, WritesTyped (p aux) typed (stepError aux))
    {constraints : List (SymbolicValuation S Aux → Prop)} {v : SymbolicValuation S Aux}
    (h : InductiveFrame p typed constraints [stepErrorAt p stepError] v) : typed (v.state 1) := by
  obtain ⟨ht, step, _, hr⟩ := h
  rcases step with ⟨_, same⟩ | ⟨a, hid, ha, nz, guard, next⟩
  · exact same ▸ ht
  · rw [next]
    exact contract v.auxiliary a ha nz _ ht guard fun bad =>
      hr _ (List.mem_singleton_self _) ⟨a, ha, nz, hid, guard, bad⟩

theorem base_from_checks (p : SymbolicProgram P S) (typed property : S → Prop) (initError : P → Prop)
    (contract : InitTyped p typed initError)
    (noInitError : ¬ ∃ b ∈ p.paths, p.guard b ∧ initError b)
    (initialProperty : ¬ ∃ s, p.system.init s ∧ ¬ property s) :
    ∀ s, p.system.init s → typed s ∧ property s := by
  rintro s ⟨b, hb, guard, rfl⟩
  refine ⟨contract b hb guard fun bad => noInitError ⟨b, hb, guard, bad⟩, ?_⟩
  exact Classical.byContradiction fun bad => initialProperty ⟨_, ⟨b, hb, guard, rfl⟩, bad⟩

theorem inductive_holds_from_checks (p : Aux → SymbolicProgram P S) (typed property : S → Prop)
    (aux : Aux) (initError : P → Prop) (stepError : Aux → SymbolicAction S → S → Prop)
    (initContract : InitTyped (p aux) typed initError)
    (stepContract : ∀ aux, WritesTyped (p aux) typed (stepError aux))
    (noInitError : ¬ ∃ b ∈ (p aux).paths, (p aux).guard b ∧ initError b)
    (initialProperty : ¬ ∃ s, (p aux).system.init s ∧ ¬ property s)
    (noStepError : ¬ ∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧
      InductiveFrame p typed [fun w => property (w.state 0)] [] v ∧ stepErrorAt p stepError v)
    (frame : ¬ ∃ v : SymbolicValuation S Aux, v.auxiliary = aux ∧
      InductiveFrame p typed [fun w => property (w.state 0)] [stepErrorAt p stepError] v ∧
        ¬ property (v.state 1)) :
    StateJob (p aux).system.toSys property := by
  refine joint_inductive_state_job (typed := typed) (base_from_checks (p aux) typed property initError
    initContract noInitError initialProperty) ?_
  rintro s t ht hp ⟨a, ha, nz, guard, rfl⟩
  let v : SymbolicValuation S Aux := ⟨fun i => if i = 0 then s else a.next s, fun _ => a.id, aux⟩
  have stepped : (p aux).stepAssertion (v.selector 0) (v.state 0) (v.state 1) :=
    Or.inr ⟨a, rfl, ha, nz, guard, rfl⟩
  have base : InductiveFrame p typed [fun w => property (w.state 0)] [] v :=
    ⟨show typed s from ht, stepped, by simpa [v] using hp, by simp⟩
  have clean : ¬ stepErrorAt p stepError v := fun bad => noStepError ⟨v, rfl, base, bad⟩
  have full : InductiveFrame p typed [fun w => property (w.state 0)] [stepErrorAt p stepError] v :=
    ⟨base.1, base.2.1, base.2.2.1, by simpa using clean⟩
  refine ⟨show typed (v.state 1) from frame_state_one_typed p typed stepError stepContract full, ?_⟩
  exact Classical.byContradiction fun bad => frame ⟨v, rfl, full, bad⟩

private def growProgram : Unit → SymbolicProgram Unit (Bool → Bool) :=
  fun _ => ⟨[()], fun _ => True, fun _ => fun _ => false, [⟨1, fun _ => True, fun s => s⟩]⟩

theorem reachable_fact_unsound_in_frame :
    let property : (Bool → Bool) → Prop := fun s => s true = false
    StateJob (growProgram ()).system.toSys (fun s => property s ↔ True) ∧
    (¬ ∃ v : SymbolicValuation (Bool → Bool) Unit, InductiveFrame growProgram (fun _ => True)
        [fun w => property (w.state 0)] [] v ∧ ¬ property (v.state 1)) ∧
    (∃ v : SymbolicValuation (Bool → Bool) Unit, InductiveFrame growProgram (fun _ => True)
        [fun _ => True] [] v ∧ ¬ property (v.state 1)) := by
  intro property
  refine ⟨?_, ?_, ?_⟩
  · intro s reach
    have zero : s true = false := by
      refine Sys.Reach.induct (M := (growProgram ()).system.toSys) (motive := fun x => x true = false)
        ?_ ?_ s reach
      · rintro x ⟨_, _, _, rfl⟩
        rfl
      · rintro x y _ ih ⟨a, ha, _, _, rfl⟩
        simp only [growProgram, List.mem_singleton] at ha
        subst ha
        exact ih
    exact ⟨fun _ => trivial, fun _ => zero⟩
  · rintro ⟨v, ⟨_, step, hc, _⟩, bad⟩
    have hp : property (v.state 0) := hc _ (List.mem_singleton_self _)
    rcases step with ⟨_, same⟩ | ⟨a, _, ha, _, _, next⟩
    · exact bad (same ▸ hp)
    · simp only [growProgram, List.mem_singleton] at ha
      subst ha
      exact bad (next ▸ hp)
  · refine ⟨⟨fun _ => fun _ => true, fun _ => 0, ()⟩, ⟨trivial, Or.inl ⟨rfl, rfl⟩, by simp, by simp⟩, ?_⟩
    simp [property]

end Frame

end Talia
