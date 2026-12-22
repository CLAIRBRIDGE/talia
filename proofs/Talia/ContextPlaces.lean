import Talia.FiniteKeys

namespace Talia

def ClosedOn {X V : Type} (scope : X → Prop) (term : X → V) (value : V) : Prop :=
  ∀ x, scope x → term x = value

def SymbolicValuation.OnPath {P S Aux : Type} (p : Aux → SymbolicProgram P S) (depth : Nat)
    (v : SymbolicValuation S Aux) : Prop :=
  (p v.auxiliary).pathAssertions depth v.state v.selector

theorem SymbolicValuation.onPath_of_context {P S Aux : Type} {p : Aux → SymbolicProgram P S}
    {depth : Nat} {constraints retained : List (SymbolicValuation S Aux → Prop)}
    {v : SymbolicValuation S Aux} (h : SymbolicContext p depth constraints retained v) :
    v.OnPath p depth :=
  h.1

inductive ContextPlace (S Aux : Type) where
  | constraint (before after retained : List (SymbolicValuation S Aux → Prop))
  | retained (constraints before after : List (SymbolicValuation S Aux → Prop))

namespace ContextPlace

variable {P S Aux : Type}

def fill (around : Prop → SymbolicValuation S Aux → Prop) (q : SymbolicValuation S Aux → Prop) :
    SymbolicValuation S Aux → Prop :=
  fun v => around (q v) v

def context (place : ContextPlace S Aux) (p : Aux → SymbolicProgram P S) (depth : Nat)
    (around : Prop → SymbolicValuation S Aux → Prop) (q : SymbolicValuation S Aux → Prop)
    (v : SymbolicValuation S Aux) : Prop :=
  match place with
  | .constraint before after kept =>
    SymbolicContext p depth (before ++ fill around q :: after) kept v
  | .retained constraints before after =>
    SymbolicContext p depth constraints (before ++ fill around q :: after) v

private theorem all_hole_iff {α : Type} {before after : List (α → Prop)} {x y : α → Prop} {v : α}
    (h : x v ↔ y v) :
    (∀ c ∈ before ++ x :: after, c v) ↔ (∀ c ∈ before ++ y :: after, c v) := by
  simp only [List.forall_mem_append, List.forall_mem_cons, h]

private theorem none_hole_iff {α : Type} {before after : List (α → Prop)} {x y : α → Prop} {v : α}
    (h : x v ↔ y v) :
    (∀ c ∈ before ++ x :: after, ¬ c v) ↔ (∀ c ∈ before ++ y :: after, ¬ c v) := by
  simp only [List.forall_mem_append, List.forall_mem_cons, h]

theorem context_iff (place : ContextPlace S Aux) (p : Aux → SymbolicProgram P S) (depth : Nat)
    (around : Prop → SymbolicValuation S Aux → Prop) {old new : SymbolicValuation S Aux → Prop}
    (agree : ∀ v, v.OnPath p depth → (old v ↔ new v)) (v : SymbolicValuation S Aux) :
    place.context p depth around old v ↔ place.context p depth around new v := by
  have hole : v.OnPath p depth → (fill around old v ↔ fill around new v) := by
    intro path
    simp only [fill, propext (agree v path)]
  cases place with
  | constraint before after kept =>
    constructor
    · rintro ⟨path, hc, hr⟩
      exact ⟨path, (all_hole_iff (hole path)).mp hc, hr⟩
    · rintro ⟨path, hc, hr⟩
      exact ⟨path, (all_hole_iff (hole path)).mpr hc, hr⟩
  | retained constraints before after =>
    constructor
    · rintro ⟨path, hc, hr⟩
      exact ⟨path, hc, (none_hole_iff (hole path)).mp hr⟩
    · rintro ⟨path, hc, hr⟩
      exact ⟨path, hc, (none_hole_iff (hole path)).mpr hr⟩

def others (place : ContextPlace S Aux) (v : SymbolicValuation S Aux) : Prop :=
  match place with
  | .constraint before after kept => (∀ c ∈ before ++ after, c v) ∧ ∀ e ∈ kept, ¬ e v
  | .retained constraints before after => (∀ c ∈ constraints, c v) ∧ ∀ e ∈ before ++ after, ¬ e v

theorem context_iff_in_context (place : ContextPlace S Aux) (p : Aux → SymbolicProgram P S)
    (depth : Nat) (around : Prop → SymbolicValuation S Aux → Prop)
    {old new : SymbolicValuation S Aux → Prop}
    (agree : ∀ v, v.OnPath p depth → place.others v → (old v ↔ new v)) (v : SymbolicValuation S Aux) :
    place.context p depth around old v ↔ place.context p depth around new v := by
  have hole : v.OnPath p depth → place.others v → (fill around old v ↔ fill around new v) := by
    intro path rest
    simp only [fill, propext (agree v path rest)]
  cases place with
  | constraint before after kept =>
    have split : ∀ x : SymbolicValuation S Aux → Prop,
        (∀ c ∈ before ++ x :: after, c v) ↔ (x v ∧ ∀ c ∈ before ++ after, c v) := by
      intro x
      simp only [List.forall_mem_append, List.forall_mem_cons]
      exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
    constructor
    · rintro ⟨path, hc, hr⟩
      obtain ⟨hx, rest⟩ := (split _).mp hc
      exact ⟨path, (split _).mpr ⟨(hole path ⟨rest, hr⟩).mp hx, rest⟩, hr⟩
    · rintro ⟨path, hc, hr⟩
      obtain ⟨hx, rest⟩ := (split _).mp hc
      exact ⟨path, (split _).mpr ⟨(hole path ⟨rest, hr⟩).mpr hx, rest⟩, hr⟩
  | retained constraints before after =>
    have split : ∀ x : SymbolicValuation S Aux → Prop,
        (∀ e ∈ before ++ x :: after, ¬ e v) ↔ (¬ x v ∧ ∀ e ∈ before ++ after, ¬ e v) := by
      intro x
      simp only [List.forall_mem_append, List.forall_mem_cons]
      exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
    constructor
    · rintro ⟨path, hc, hr⟩
      obtain ⟨hx, rest⟩ := (split _).mp hr
      exact ⟨path, hc, (split _).mpr ⟨fun bad => hx ((hole path ⟨hc, rest⟩).mpr bad), rest⟩⟩
    · rintro ⟨path, hc, hr⟩
      obtain ⟨hx, rest⟩ := (split _).mp hr
      exact ⟨path, hc, (split _).mpr ⟨fun bad => hx ((hole path ⟨hc, rest⟩).mp bad), rest⟩⟩

theorem query_iff (place : ContextPlace S Aux) (p : Aux → SymbolicProgram P S) (depth : Nat)
    (around : Prop → SymbolicValuation S Aux → Prop) {old new : SymbolicValuation S Aux → Prop}
    (agree : ∀ v, v.OnPath p depth → (old v ↔ new v)) (question : SymbolicValuation S Aux → Prop) :
    (∃ v, place.context p depth around old v ∧ question v) ↔
      (∃ v, place.context p depth around new v ∧ question v) :=
  ⟨fun ⟨v, h, q⟩ => ⟨v, (place.context_iff p depth around agree v).mp h, q⟩,
    fun ⟨v, h, q⟩ => ⟨v, (place.context_iff p depth around agree v).mpr h, q⟩⟩

theorem self_scoped_rewrite_unsound :
    ∃ (p : Bool → SymbolicProgram Unit Unit) (old new : SymbolicValuation Unit Bool → Prop),
      (∀ v, v.OnPath p 0 → old v → (old v ↔ new v)) ∧
      ¬ ∀ v, (ContextPlace.constraint [] [] []).context p 0 (fun q _ => q) old v ↔
        (ContextPlace.constraint [] [] []).context p 0 (fun q _ => q) new v := by
  refine ⟨fun _ => ⟨[()], fun _ => True, fun _ => (), []⟩, fun v => v.auxiliary = true, fun _ => True,
    fun _ _ h => ⟨fun _ => trivial, fun _ => h⟩, fun h => ?_⟩
  let v : SymbolicValuation Unit Bool := ⟨fun _ => (), fun _ => 0, false⟩
  have path : v.OnPath (fun _ => ⟨[()], fun _ => True, fun _ => (), []⟩) 0 :=
    ⟨⟨(), List.mem_singleton_self _, trivial, rfl⟩, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  have yes : (ContextPlace.constraint [] [] []).context (fun _ => ⟨[()], fun _ => True, fun _ => (), []⟩) 0
      (fun q _ => q) (fun _ => True) v :=
    ⟨path, by simp [ContextPlace.fill], by simp⟩
  have no := ((h v).mpr yes).2.1
  simp [ContextPlace.fill, v] at no

end ContextPlace

theorem question_iff {P S Aux : Type} (p : Aux → SymbolicProgram P S) (depth : Nat)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    (around : Prop → SymbolicValuation S Aux → Prop) {old new : SymbolicValuation S Aux → Prop}
    (agree : ∀ v, SymbolicContext p depth constraints retained v → (old v ↔ new v)) :
    (∃ v, SymbolicContext p depth constraints retained v ∧ around (old v) v) ↔
      (∃ v, SymbolicContext p depth constraints retained v ∧ around (new v) v) :=
  ⟨fun ⟨v, h, q⟩ => ⟨v, h, by rwa [← propext (agree v h)]⟩,
    fun ⟨v, h, q⟩ => ⟨v, h, by rwa [propext (agree v h)]⟩⟩

def BoundedRewrite {P S Aux : Type} (p : Aux → SymbolicProgram P S) (depth : Nat)
    (old new : SymbolicValuation S Aux → Prop) : Prop :=
  (∀ (place : ContextPlace S Aux) (around : Prop → SymbolicValuation S Aux → Prop) v,
    place.context p depth around old v ↔ place.context p depth around new v) ∧
  ∀ (constraints retained : List (SymbolicValuation S Aux → Prop))
    (around : Prop → SymbolicValuation S Aux → Prop),
    (∃ v, SymbolicContext p depth constraints retained v ∧ around (old v) v) ↔
      (∃ v, SymbolicContext p depth constraints retained v ∧ around (new v) v)

theorem bounded_rewrite {P S Aux : Type} {p : Aux → SymbolicProgram P S} {depth : Nat}
    {old new : SymbolicValuation S Aux → Prop}
    (agree : ∀ v, v.OnPath p depth → (old v ↔ new v)) : BoundedRewrite p depth old new :=
  ⟨fun place around v => place.context_iff p depth around agree v,
    fun constraints retained around => question_iff p depth constraints retained around
      (fun v h => agree v h.1)⟩

section Jobs

variable {S : Type}

def JobRewrite (M : Sys S) (old new : S → Prop) : Prop :=
  (∀ around : Prop → S → Prop,
    StateJob M (fun s => around (old s) s) ↔ StateJob M (fun s => around (new s) s)) ∧
  (∀ around : Prop → S → Prop,
    ReachJob M (fun s => around (old s) s) ↔ ReachJob M (fun s => around (new s) s)) ∧
  (∀ around : Prop → Prop → S → S → Prop,
    StepJob M (fun s t => around (old s) (old t) s t) ↔
      StepJob M (fun s t => around (new s) (new t) s t)) ∧
  (∀ fair goal : (Nat → Prop) → (Nat → S) → Prop,
    TemporalJob M (fun σ => fair (fun i => old (σ i)) σ) (fun σ => goal (fun i => old (σ i)) σ) ↔
      TemporalJob M (fun σ => fair (fun i => new (σ i)) σ) (fun σ => goal (fun i => new (σ i)) σ))

theorem step_job_on {M : Sys S} {full finite : S → S → Prop}
    (same : ∀ s t, M.Reach s → M.step s t → (full s t ↔ finite s t)) :
    StepJob M full ↔ StepJob M finite :=
  ⟨fun h s t hs ht hd => (same s t hs ht).mp (h s t hs ht hd),
    fun h s t hs ht hd => (same s t hs ht).mpr (h s t hs ht hd)⟩

theorem job_rewrite {M : Sys S} {old new : S → Prop} (agree : ∀ s, M.Reach s → (old s ↔ new s)) :
    JobRewrite M old new := by
  have local_ (around : Prop → S → Prop) : ∀ s, M.Reach s → (around (old s) s ↔ around (new s) s) :=
    fun s hs => by rw [propext (agree s hs)]
  refine ⟨fun around => FiniteKeys.state_job_on (local_ around),
    fun around => FiniteKeys.reach_job_on (local_ around), fun around => step_job_on ?_, ?_⟩
  · intro s t hs ht
    rw [propext (agree s hs), propext (agree t (hs.step ht))]
  · intro fair goal
    have onRun : ∀ σ, M.Run σ → (fun i => old (σ i)) = (fun i => new (σ i)) :=
      fun σ run => funext fun i => propext (agree (σ i) (run.reach i))
    constructor <;> intro h σ run hf
    · rw [← onRun σ run] at hf ⊢
      exact h σ run hf
    · rw [onRun σ run] at hf ⊢
      exact h σ run hf

theorem JobRewrite.fairness {M : Sys S} {old new : S → Prop} (h : JobRewrite M old new)
    (enabled : Prop → S → Prop) (taken : Prop → Prop → S → S → Prop)
    (goal : (Nat → Prop) → (Nat → S) → Prop) :
    (TemporalJob M (WF (fun s => enabled (old s) s) (fun s t => taken (old s) (old t) s t))
        (fun σ => goal (fun i => old (σ i)) σ) ↔
      TemporalJob M (WF (fun s => enabled (new s) s) (fun s t => taken (new s) (new t) s t))
        (fun σ => goal (fun i => new (σ i)) σ)) ∧
    (TemporalJob M (SF (fun s => enabled (old s) s) (fun s t => taken (old s) (old t) s t))
        (fun σ => goal (fun i => old (σ i)) σ) ↔
      TemporalJob M (SF (fun s => enabled (new s) s) (fun s t => taken (new s) (new t) s t))
        (fun σ => goal (fun i => new (σ i)) σ)) :=
  ⟨h.2.2.2 (fun tr σ => Ev (fun i => enabled (tr i) (σ i)) →
      Inf (fun i => taken (tr i) (tr (i + 1)) (σ i) (σ (i + 1)))) goal,
    h.2.2.2 (fun tr σ => Inf (fun i => enabled (tr i) (σ i)) →
      Inf (fun i => taken (tr i) (tr (i + 1)) (σ i) (σ (i + 1)))) goal⟩

end Jobs

section Guards

variable {P S : Type}

def SymbolicAction.plug (id : Nat) (around : Prop → S → Prop) (q : S → Prop)
    (a : SymbolicAction S) : SymbolicAction S :=
  if a.id = id then ⟨a.id, fun s => around (q s) s, a.next⟩ else a

def SymbolicProgram.plugStep (p : SymbolicProgram P S) (id : Nat) (around : Prop → S → Prop)
    (q : S → Prop) : SymbolicProgram P S :=
  ⟨p.paths, p.guard, p.written, p.actions.map (SymbolicAction.plug id around q)⟩

def SymbolicProgram.plugInit (p : SymbolicProgram P S) (around : Prop → P → Prop) (q : P → Prop) :
    SymbolicProgram P S :=
  ⟨p.paths, fun b => around (q b) b, p.written, p.actions⟩

private theorem plug_id (id : Nat) (around : Prop → S → Prop) (q : S → Prop) (a : SymbolicAction S) :
    (SymbolicAction.plug id around q a).id = a.id := by
  unfold SymbolicAction.plug; split <;> rfl

private theorem plug_next (id : Nat) (around : Prop → S → Prop) (q : S → Prop) (a : SymbolicAction S) :
    (SymbolicAction.plug id around q a).next = a.next := by
  unfold SymbolicAction.plug; split <;> rfl

private theorem plug_guard (id : Nat) (around : Prop → S → Prop) {old new : S → Prop} {s : S}
    (h : old s ↔ new s) (a : SymbolicAction S) :
    (SymbolicAction.plug id around old a).guard s ↔ (SymbolicAction.plug id around new a).guard s := by
  unfold SymbolicAction.plug
  split
  · exact by simp only [propext h]
  · exact Iff.rfl

private theorem plug_labelled (p : SymbolicProgram P S) (id : Nat) (around : Prop → S → Prop)
    {old new : S → Prop} {s t : S} (h : old s ↔ new s) (a : SymbolicAction S) :
    (p.plugStep id around old).system.step s (SymbolicAction.plug id around old a) t →
      a ∈ p.actions → (p.plugStep id around new).system.step s (SymbolicAction.plug id around new a) t := by
  rintro ⟨_, nz, g, rfl⟩ ha
  refine ⟨List.mem_map_of_mem ha, ?_, (plug_guard id around h a).mp g, ?_⟩
  · rw [plug_id]; rw [plug_id] at nz; exact nz
  · rw [plug_next, plug_next]

theorem SymbolicProgram.plugStep_assertion_iff (p : SymbolicProgram P S) (id : Nat)
    (around : Prop → S → Prop) {old new : S → Prop} {s t : S} (h : old s ↔ new s) (selector : Nat) :
    (p.plugStep id around old).stepAssertion selector s t ↔
      (p.plugStep id around new).stepAssertion selector s t := by
  have dir : ∀ {x y : S → Prop}, (x s ↔ y s) →
      (p.plugStep id around x).stepAssertion selector s t →
        (p.plugStep id around y).stepAssertion selector s t := by
    intro x y hxy hst
    rcases hst with stutter | ⟨a, hid, step⟩
    · exact Or.inl stutter
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp step.1
      refine Or.inr ⟨SymbolicAction.plug id around y b, ?_, plug_labelled p id around hxy b step hb⟩
      rw [plug_id]; rw [plug_id] at hid; exact hid
  exact ⟨dir h, dir h.symm⟩

theorem SymbolicProgram.plugStep_step_iff (p : SymbolicProgram P S) (id : Nat)
    (around : Prop → S → Prop) {old new : S → Prop} {s t : S} (h : old s ↔ new s) :
    (p.plugStep id around old).system.toSys.step s t ↔
      (p.plugStep id around new).system.toSys.step s t := by
  have dir : ∀ {x y : S → Prop}, (x s ↔ y s) →
      (p.plugStep id around x).system.toSys.step s t →
        (p.plugStep id around y).system.toSys.step s t := by
    rintro x y hxy ⟨a, step⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp step.1
    exact ⟨_, plug_labelled p id around hxy b step hb⟩
  exact ⟨dir h, dir h.symm⟩

theorem SymbolicProgram.plugStep_reach_iff (p : SymbolicProgram P S) (id : Nat)
    (around : Prop → S → Prop) {old new : S → Prop}
    (agree : ∀ s, (p.plugStep id around old).system.toSys.Reach s → (old s ↔ new s)) (s : S) :
    (p.plugStep id around old).system.toSys.Reach s ↔ (p.plugStep id around new).system.toSys.Reach s := by
  constructor
  · intro hs
    refine Sys.Reach.induct (M := (p.plugStep id around old).system.toSys)
      (motive := (p.plugStep id around new).system.toSys.Reach) (fun x hx => Sys.Reach.init hx) ?_ s hs
    intro x y rx ih step
    exact ih.step ((p.plugStep_step_iff id around (agree x rx)).mp step)
  · intro hs
    refine Sys.Reach.induct (M := (p.plugStep id around new).system.toSys)
      (motive := (p.plugStep id around old).system.toSys.Reach) (fun x hx => Sys.Reach.init hx) ?_ s hs
    intro x y _ ih step
    exact ih.step ((p.plugStep_step_iff id around (agree x ih)).mpr step)

theorem SymbolicProgram.prefix_reach {p : SymbolicProgram P S} {depth : Nat} {state : Nat → S}
    {selector : Nat → Nat} (h : p.pathAssertions depth state selector) :
    ∀ i ≤ depth, p.system.toSys.Reach (state i) := by
  intro i
  induction i with
  | zero => intro _; exact Sys.Reach.init h.1
  | succ i ih =>
    intro hi
    have step := h.2 i (by omega)
    rcases step with ⟨_, same⟩ | ⟨a, _, step⟩
    · exact same ▸ ih (by omega)
    · exact (ih (by omega)).step ⟨a, step⟩

theorem SymbolicProgram.plugStep_paths_iff (p : SymbolicProgram P S) (id : Nat)
    (around : Prop → S → Prop) {old new : S → Prop}
    (agree : ∀ s, (p.plugStep id around old).system.toSys.Reach s → (old s ↔ new s))
    (depth : Nat) (state : Nat → S) (selector : Nat → Nat) :
    (p.plugStep id around old).pathAssertions depth state selector ↔
      (p.plugStep id around new).pathAssertions depth state selector := by
  constructor
  · intro h
    refine ⟨h.1, fun i hi => ?_⟩
    have r := SymbolicProgram.prefix_reach h i (by omega)
    exact (p.plugStep_assertion_iff id around (agree _ r) _).mp (h.2 i hi)
  · intro h
    refine ⟨h.1, fun i hi => ?_⟩
    have r := (p.plugStep_reach_iff id around agree _).mpr (SymbolicProgram.prefix_reach h i (by omega))
    exact (p.plugStep_assertion_iff id around (agree _ r) _).mpr (h.2 i hi)

theorem SymbolicProgram.plugStep_context_iff {Aux : Type} (p : Aux → SymbolicProgram P S) (id : Nat)
    (around : Prop → S → Prop) {old new : Aux → S → Prop}
    (agree : ∀ aux s, ((p aux).plugStep id around (old aux)).system.toSys.Reach s →
      (old aux s ↔ new aux s))
    (depth : Nat) (constraints retained : List (SymbolicValuation S Aux → Prop))
    (v : SymbolicValuation S Aux) :
    SymbolicContext (fun aux => (p aux).plugStep id around (old aux)) depth constraints retained v ↔
      SymbolicContext (fun aux => (p aux).plugStep id around (new aux)) depth constraints retained v := by
  have paths := (p v.auxiliary).plugStep_paths_iff id around (agree v.auxiliary) depth v.state v.selector
  exact ⟨fun h => ⟨paths.mp h.1, h.2⟩, fun h => ⟨paths.mpr h.1, h.2⟩⟩

theorem SymbolicProgram.plugStep_jobs (p : SymbolicProgram P S) (id : Nat) (around : Prop → S → Prop)
    {old new : S → Prop}
    (agree : ∀ s, (p.plugStep id around old).system.toSys.Reach s → (old s ↔ new s)) :
    let a := (p.plugStep id around old).system.toSys
    let b := (p.plugStep id around new).system.toSys
    (∀ goal : S → Prop, StateJob a goal ↔ StateJob b goal) ∧
    (∀ goal : S → Prop, ReachJob a goal ↔ ReachJob b goal) ∧
    (∀ goal : S → S → Prop, StepJob a goal ↔ StepJob b goal) ∧
    (∀ fair goal : (Nat → S) → Prop, TemporalJob a fair goal ↔ TemporalJob b fair goal) := by
  intro a b
  have reach := p.plugStep_reach_iff id around agree
  have step : ∀ s t, a.Reach s → (a.step s t ↔ b.step s t) :=
    fun s t hs => p.plugStep_step_iff id around (agree s hs)
  have run : ∀ σ, a.Run σ ↔ b.Run σ := by
    intro σ
    constructor
    · intro h
      refine ⟨h.1, fun i => ?_⟩
      rcases h.2 i with same | st
      · exact Or.inl same
      · exact Or.inr ((step _ _ (h.reach i)).mp st)
    · intro h
      have ra : ∀ i, a.Reach (σ i) := fun i => (reach _).mpr (h.reach i)
      refine ⟨h.1, fun i => ?_⟩
      rcases h.2 i with same | st
      · exact Or.inl same
      · exact Or.inr ((step _ _ (ra i)).mpr st)
  refine ⟨fun goal => ?_, fun goal => ?_, fun goal => ?_, fun fair goal => ?_⟩
  · exact ⟨fun h s hs => h s ((reach s).mpr hs), fun h s hs => h s ((reach s).mp hs)⟩
  · exact ⟨fun ⟨s, hs, g⟩ => ⟨s, (reach s).mp hs, g⟩, fun ⟨s, hs, g⟩ => ⟨s, (reach s).mpr hs, g⟩⟩
  · constructor
    · intro h s t hs st d
      have ra := (reach s).mpr hs
      exact h s t ra ((step s t ra).mpr st) d
    · intro h s t hs st d
      exact h s t ((reach s).mp hs) ((step s t hs).mp st) d
  · exact ⟨fun h σ r f => h σ ((run σ).mpr r) f, fun h σ r f => h σ ((run σ).mp r) f⟩

theorem SymbolicProgram.plugStep_context_iff_in_context {Aux : Type} (p : Aux → SymbolicProgram P S)
    (id : Nat) (around : Prop → S → Prop) {old new : Aux → S → Prop} (depth : Nat)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    (agree : ∀ v : SymbolicValuation S Aux, (∀ c ∈ constraints, c v) → (∀ e ∈ retained, ¬ e v) →
      ∀ i < depth, (old v.auxiliary (v.state i) ↔ new v.auxiliary (v.state i)))
    (v : SymbolicValuation S Aux) :
    SymbolicContext (fun aux => (p aux).plugStep id around (old aux)) depth constraints retained v ↔
      SymbolicContext (fun aux => (p aux).plugStep id around (new aux)) depth constraints retained v := by
  constructor
  · rintro ⟨⟨init, steps⟩, hc, hr⟩
    exact ⟨⟨init, fun i hi => ((p v.auxiliary).plugStep_assertion_iff id around
      (agree v hc hr i hi) _).mp (steps i hi)⟩, hc, hr⟩
  · rintro ⟨⟨init, steps⟩, hc, hr⟩
    exact ⟨⟨init, fun i hi => ((p v.auxiliary).plugStep_assertion_iff id around
      (agree v hc hr i hi) _).mpr (steps i hi)⟩, hc, hr⟩

theorem SymbolicProgram.plugStep_jobs_of_invariant (p : SymbolicProgram P S) (id : Nat)
    (around : Prop → S → Prop) {old new : S → Prop} {typed : S → Prop}
    (invariant : StateJob (p.plugStep id around old).system.toSys typed)
    (agree : ∀ s, typed s → (old s ↔ new s)) :
    let a := (p.plugStep id around old).system.toSys
    let b := (p.plugStep id around new).system.toSys
    (∀ goal : S → Prop, StateJob a goal ↔ StateJob b goal) ∧
    (∀ goal : S → Prop, ReachJob a goal ↔ ReachJob b goal) ∧
    (∀ goal : S → S → Prop, StepJob a goal ↔ StepJob b goal) ∧
    (∀ fair goal : (Nat → S) → Prop, TemporalJob a fair goal ↔ TemporalJob b fair goal) :=
  p.plugStep_jobs id around fun s hs => agree s (invariant s hs)

theorem SymbolicProgram.plugInit_system_eq (p : SymbolicProgram P S) (around : Prop → P → Prop)
    {old new : P → Prop} (agree : ∀ b ∈ p.paths, old b ↔ new b) :
    (p.plugInit around old).system = (p.plugInit around new).system := by
  have init : (p.plugInit around old).system.init = (p.plugInit around new).system.init := by
    funext s
    apply propext
    constructor
    · rintro ⟨b, hb, g, w⟩
      exact ⟨b, hb, by simpa only [SymbolicProgram.plugInit, propext (agree b hb)] using g, w⟩
    · rintro ⟨b, hb, g, w⟩
      exact ⟨b, hb, by simpa only [SymbolicProgram.plugInit, propext (agree b hb)] using g, w⟩
  simp only [SymbolicProgram.system] at init ⊢
  rw [init]
  rfl

theorem SymbolicProgram.plugInit_context_iff {Aux : Type} (p : Aux → SymbolicProgram P S)
    (around : Prop → P → Prop) {old new : Aux → P → Prop}
    (agree : ∀ aux, ∀ b ∈ (p aux).paths, old aux b ↔ new aux b)
    (depth : Nat) (constraints retained : List (SymbolicValuation S Aux → Prop))
    (v : SymbolicValuation S Aux) :
    SymbolicContext (fun aux => (p aux).plugInit around (old aux)) depth constraints retained v ↔
      SymbolicContext (fun aux => (p aux).plugInit around (new aux)) depth constraints retained v := by
  have same := (p v.auxiliary).plugInit_system_eq around (agree v.auxiliary)
  unfold SymbolicContext SymbolicProgram.pathAssertions SymbolicProgram.stepAssertion
  simp only [same]

end Guards

section Values

def ReadsOn {S B V T : Type} (around : (B → V) → S → T) (scope : S → B → Prop) : Prop :=
  ∀ s f g, (∀ b, scope s b → f b = g b) → around f s = around g s

theorem reads_on_guarded {S B V T : Type} (inner : (B → V) → S → T) (member : S → B → Bool)
    (fallback : B → V) :
    ReadsOn (fun f s => inner (fun b => if member s b then f b else fallback b) s)
      (fun s b => member s b = true) := by
  intro s f g same
  have h : (fun b => if member s b then f b else fallback b) =
      (fun b => if member s b then g b else fallback b) := by
    funext b
    cases hb : member s b
    · rfl
    · simp [same b hb]
  simp only [h]

theorem reads_on_all {S B V T : Type} (around : (B → V) → S → T) :
    ReadsOn around (fun _ _ => True) :=
  fun s f g same => by rw [show f = g from funext fun b => same b trivial]

theorem reads_on_mono {S B V T : Type} {around : (B → V) → S → T} {small large : S → B → Prop}
    (h : ReadsOn around small) (sub : ∀ s b, small s b → large s b) : ReadsOn around large :=
  fun s f g same => h s f g fun b hb => same b (sub s b hb)

theorem reads_on_compose {S B V T U : Type} {around : (B → V) → S → T} {scope : S → B → Prop}
    (h : ReadsOn around scope) (outer : T → S → U) :
    ReadsOn (fun f s => outer (around f s) s) scope :=
  fun s f g same => by simp only [h s f g same]

variable {P S : Type}

def SymbolicAction.plugNext {B V : Type} (id : Nat) (around : (B → V) → S → S) (q : S → B → V)
    (a : SymbolicAction S) : SymbolicAction S :=
  if a.id = id then ⟨a.id, a.guard, fun s => around (q s) s⟩ else a

def SymbolicProgram.plugWrite {B V : Type} (p : SymbolicProgram P S) (id : Nat)
    (around : (B → V) → S → S) (q : S → B → V) : SymbolicProgram P S :=
  ⟨p.paths, p.guard, p.written, p.actions.map (SymbolicAction.plugNext id around q)⟩

def SymbolicProgram.plugWritten {B V : Type} (p : SymbolicProgram P S) (around : (B → V) → P → S)
    (q : P → B → V) : SymbolicProgram P S :=
  ⟨p.paths, p.guard, fun b => around (q b) b, p.actions⟩

variable {B V : Type} {id : Nat} {around : (B → V) → S → S} {scope : S → B → Prop}

private theorem plugNext_id (q : S → B → V) (a : SymbolicAction S) :
    (SymbolicAction.plugNext id around q a).id = a.id := by
  unfold SymbolicAction.plugNext; split <;> rfl

private theorem plugNext_guard (q : S → B → V) (a : SymbolicAction S) :
    (SymbolicAction.plugNext id around q a).guard = a.guard := by
  unfold SymbolicAction.plugNext; split <;> rfl

private theorem plugNext_next (reads : ReadsOn around scope) {old new : S → B → V} {s : S}
    (h : ∀ b, scope s b → old s b = new s b) (a : SymbolicAction S) :
    (SymbolicAction.plugNext id around old a).next s = (SymbolicAction.plugNext id around new a).next s := by
  unfold SymbolicAction.plugNext
  split
  · exact reads s (old s) (new s) h
  · rfl

private theorem plugWrite_labelled (p : SymbolicProgram P S) (reads : ReadsOn around scope)
    {old new : S → B → V} {s t : S} (h : ∀ b, scope s b → old s b = new s b) (a : SymbolicAction S) :
    (p.plugWrite id around old).system.step s (SymbolicAction.plugNext id around old a) t →
      a ∈ p.actions → (p.plugWrite id around new).system.step s (SymbolicAction.plugNext id around new a) t := by
  rintro ⟨_, nz, g, rfl⟩ ha
  refine ⟨List.mem_map_of_mem ha, ?_, ?_, plugNext_next reads h a⟩
  · rw [plugNext_id]; rw [plugNext_id] at nz; exact nz
  · rw [plugNext_guard]; rw [plugNext_guard] at g; exact g

theorem SymbolicProgram.plugWrite_assertion_iff (p : SymbolicProgram P S) (reads : ReadsOn around scope)
    {old new : S → B → V} {s t : S} (h : ∀ b, scope s b → old s b = new s b) (selector : Nat) :
    (p.plugWrite id around old).stepAssertion selector s t ↔
      (p.plugWrite id around new).stepAssertion selector s t := by
  have dir : ∀ {x y : S → B → V}, (∀ b, scope s b → x s b = y s b) →
      (p.plugWrite id around x).stepAssertion selector s t →
        (p.plugWrite id around y).stepAssertion selector s t := by
    intro x y hxy hst
    rcases hst with stutter | ⟨a, hid, step⟩
    · exact Or.inl stutter
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp step.1
      refine Or.inr ⟨SymbolicAction.plugNext id around y c, ?_, plugWrite_labelled p reads hxy c step hc⟩
      rw [plugNext_id]; rw [plugNext_id] at hid; exact hid
  exact ⟨dir h, dir fun b hb => (h b hb).symm⟩

theorem SymbolicProgram.plugWrite_step_iff (p : SymbolicProgram P S) (reads : ReadsOn around scope)
    {old new : S → B → V} {s t : S} (h : ∀ b, scope s b → old s b = new s b) :
    (p.plugWrite id around old).system.toSys.step s t ↔ (p.plugWrite id around new).system.toSys.step s t := by
  have dir : ∀ {x y : S → B → V}, (∀ b, scope s b → x s b = y s b) →
      (p.plugWrite id around x).system.toSys.step s t →
        (p.plugWrite id around y).system.toSys.step s t := by
    rintro x y hxy ⟨a, step⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp step.1
    exact ⟨_, plugWrite_labelled p reads hxy c step hc⟩
  exact ⟨dir h, dir fun b hb => (h b hb).symm⟩

theorem SymbolicProgram.plugWrite_reach_iff (p : SymbolicProgram P S) (reads : ReadsOn around scope)
    {old new : S → B → V}
    (agree : ∀ s, (p.plugWrite id around old).system.toSys.Reach s → ∀ b, scope s b → old s b = new s b)
    (s : S) :
    (p.plugWrite id around old).system.toSys.Reach s ↔ (p.plugWrite id around new).system.toSys.Reach s := by
  constructor
  · intro hs
    refine Sys.Reach.induct (M := (p.plugWrite id around old).system.toSys)
      (motive := (p.plugWrite id around new).system.toSys.Reach) (fun x hx => Sys.Reach.init hx) ?_ s hs
    intro x y rx ih step
    exact ih.step ((p.plugWrite_step_iff reads (agree x rx)).mp step)
  · intro hs
    refine Sys.Reach.induct (M := (p.plugWrite id around new).system.toSys)
      (motive := (p.plugWrite id around old).system.toSys.Reach) (fun x hx => Sys.Reach.init hx) ?_ s hs
    intro x y _ ih step
    exact ih.step ((p.plugWrite_step_iff reads (agree x ih)).mpr step)

theorem SymbolicProgram.plugWrite_context_iff {Aux : Type} (p : Aux → SymbolicProgram P S)
    (reads : ReadsOn around scope) {old new : Aux → S → B → V}
    (agree : ∀ aux s, ((p aux).plugWrite id around (old aux)).system.toSys.Reach s →
      ∀ b, scope s b → old aux s b = new aux s b)
    (depth : Nat) (constraints retained : List (SymbolicValuation S Aux → Prop))
    (v : SymbolicValuation S Aux) :
    SymbolicContext (fun aux => (p aux).plugWrite id around (old aux)) depth constraints retained v ↔
      SymbolicContext (fun aux => (p aux).plugWrite id around (new aux)) depth constraints retained v := by
  constructor
  · rintro ⟨⟨init, steps⟩, hc, hr⟩
    refine ⟨⟨init, fun i hi => ?_⟩, hc, hr⟩
    have r := SymbolicProgram.prefix_reach ⟨init, steps⟩ i (by omega)
    exact ((p v.auxiliary).plugWrite_assertion_iff reads (agree _ _ r) _).mp (steps i hi)
  · rintro ⟨⟨init, steps⟩, hc, hr⟩
    refine ⟨⟨init, fun i hi => ?_⟩, hc, hr⟩
    have r := ((p v.auxiliary).plugWrite_reach_iff reads (agree v.auxiliary) _).mpr
      (SymbolicProgram.prefix_reach ⟨init, steps⟩ i (by omega))
    exact ((p v.auxiliary).plugWrite_assertion_iff reads (agree _ _ r) _).mpr (steps i hi)

theorem SymbolicProgram.plugWrite_context_iff_in_context {Aux : Type} (p : Aux → SymbolicProgram P S)
    (reads : ReadsOn around scope) {old new : Aux → S → B → V} (depth : Nat)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    (agree : ∀ v : SymbolicValuation S Aux, (∀ c ∈ constraints, c v) → (∀ e ∈ retained, ¬ e v) →
      ∀ i < depth, ∀ b, scope (v.state i) b → old v.auxiliary (v.state i) b = new v.auxiliary (v.state i) b)
    (v : SymbolicValuation S Aux) :
    SymbolicContext (fun aux => (p aux).plugWrite id around (old aux)) depth constraints retained v ↔
      SymbolicContext (fun aux => (p aux).plugWrite id around (new aux)) depth constraints retained v := by
  constructor
  · rintro ⟨⟨init, steps⟩, hc, hr⟩
    exact ⟨⟨init, fun i hi => ((p v.auxiliary).plugWrite_assertion_iff reads
      (agree v hc hr i hi) _).mp (steps i hi)⟩, hc, hr⟩
  · rintro ⟨⟨init, steps⟩, hc, hr⟩
    exact ⟨⟨init, fun i hi => ((p v.auxiliary).plugWrite_assertion_iff reads
      (agree v hc hr i hi) _).mpr (steps i hi)⟩, hc, hr⟩

theorem SymbolicProgram.plugWrite_jobs (p : SymbolicProgram P S) (reads : ReadsOn around scope)
    {old new : S → B → V}
    (agree : ∀ s, (p.plugWrite id around old).system.toSys.Reach s → ∀ b, scope s b → old s b = new s b) :
    let a := (p.plugWrite id around old).system.toSys
    let b := (p.plugWrite id around new).system.toSys
    (∀ goal : S → Prop, StateJob a goal ↔ StateJob b goal) ∧
    (∀ goal : S → Prop, ReachJob a goal ↔ ReachJob b goal) ∧
    (∀ goal : S → S → Prop, StepJob a goal ↔ StepJob b goal) ∧
    (∀ fair goal : (Nat → S) → Prop, TemporalJob a fair goal ↔ TemporalJob b fair goal) := by
  intro a b
  have reach := p.plugWrite_reach_iff reads agree
  have step : ∀ s t, a.Reach s → (a.step s t ↔ b.step s t) :=
    fun s t hs => p.plugWrite_step_iff reads (agree s hs)
  have run : ∀ σ, a.Run σ ↔ b.Run σ := by
    intro σ
    constructor
    · intro h
      refine ⟨h.1, fun i => ?_⟩
      rcases h.2 i with same | st
      · exact Or.inl same
      · exact Or.inr ((step _ _ (h.reach i)).mp st)
    · intro h
      have ra : ∀ i, a.Reach (σ i) := fun i => (reach _).mpr (h.reach i)
      refine ⟨h.1, fun i => ?_⟩
      rcases h.2 i with same | st
      · exact Or.inl same
      · exact Or.inr ((step _ _ (ra i)).mpr st)
  refine ⟨fun goal => ?_, fun goal => ?_, fun goal => ?_, fun fair goal => ?_⟩
  · exact ⟨fun h s hs => h s ((reach s).mpr hs), fun h s hs => h s ((reach s).mp hs)⟩
  · exact ⟨fun ⟨s, hs, g⟩ => ⟨s, (reach s).mp hs, g⟩, fun ⟨s, hs, g⟩ => ⟨s, (reach s).mpr hs, g⟩⟩
  · constructor
    · intro h s t hs st d
      have ra := (reach s).mpr hs
      exact h s t ra ((step s t ra).mpr st) d
    · intro h s t hs st d
      exact h s t ((reach s).mp hs) ((step s t hs).mp st) d
  · exact ⟨fun h σ r f => h σ ((run σ).mpr r) f, fun h σ r f => h σ ((run σ).mp r) f⟩

theorem SymbolicProgram.plugWritten_system_eq (p : SymbolicProgram P S) {aroundInit : (B → V) → P → S}
    {scopeInit : P → B → Prop} (reads : ReadsOn aroundInit scopeInit) {old new : P → B → V}
    (agree : ∀ b ∈ p.paths, ∀ x, scopeInit b x → old b x = new b x) :
    (p.plugWritten aroundInit old).system = (p.plugWritten aroundInit new).system := by
  have init : (p.plugWritten aroundInit old).system.init = (p.plugWritten aroundInit new).system.init := by
    funext s
    apply propext
    constructor
    · rintro ⟨b, hb, g, w⟩
      exact ⟨b, hb, g, w.trans (reads b (old b) (new b) (agree b hb))⟩
    · rintro ⟨b, hb, g, w⟩
      exact ⟨b, hb, g, w.trans (reads b (new b) (old b) fun x hx => (agree b hb x hx).symm)⟩
  simp only [SymbolicProgram.system] at init ⊢
  rw [init]
  rfl

theorem SymbolicProgram.plugWritten_context_iff {Aux : Type} (p : Aux → SymbolicProgram P S)
    {aroundInit : (B → V) → P → S} {scopeInit : P → B → Prop} (reads : ReadsOn aroundInit scopeInit)
    {old new : Aux → P → B → V}
    (agree : ∀ aux, ∀ b ∈ (p aux).paths, ∀ x, scopeInit b x → old aux b x = new aux b x)
    (depth : Nat) (constraints retained : List (SymbolicValuation S Aux → Prop))
    (v : SymbolicValuation S Aux) :
    SymbolicContext (fun aux => (p aux).plugWritten aroundInit (old aux)) depth constraints retained v ↔
      SymbolicContext (fun aux => (p aux).plugWritten aroundInit (new aux)) depth constraints retained v := by
  have same := (p v.auxiliary).plugWritten_system_eq reads (agree v.auxiliary)
  unfold SymbolicContext SymbolicProgram.pathAssertions SymbolicProgram.stepAssertion
  simp only [same]

theorem ContextPlace.value_iff {Aux : Type} (place : ContextPlace S Aux) (p : Aux → SymbolicProgram P S)
    (depth : Nat) {aroundValue : (B → V) → SymbolicValuation S Aux → Prop}
    {scopeValue : SymbolicValuation S Aux → B → Prop} (reads : ReadsOn aroundValue scopeValue)
    {old new : SymbolicValuation S Aux → B → V}
    (agree : ∀ v, v.OnPath p depth → ∀ b, scopeValue v b → old v b = new v b) (v : SymbolicValuation S Aux) :
    place.context p depth (fun q _ => q) (fun w => aroundValue (old w) w) v ↔
      place.context p depth (fun q _ => q) (fun w => aroundValue (new w) w) v :=
  place.context_iff p depth (fun q _ => q)
    (fun w path => by rw [reads w (old w) (new w) (agree w path)]) v

end Values

section Agree

variable {S : Type}

theorem Sys.reach_of_reachAt {M : Sys S} : ∀ {n : Nat} {s : S}, M.ReachAt n s → M.Reach s
  | 0, _, h => Sys.Reach.init h
  | _ + 1, _, ⟨_, hx, st⟩ => (Sys.reach_of_reachAt hx).step st

theorem Sys.reach_iff_of_agree {M N : Sys S} (init : ∀ s, M.init s ↔ N.init s)
    (step : ∀ s t, M.Reach s → (M.step s t ↔ N.step s t)) (s : S) : M.Reach s ↔ N.Reach s := by
  constructor
  · intro hs
    refine Sys.Reach.induct (M := M) (motive := N.Reach)
      (fun x hx => Sys.Reach.init ((init x).mp hx)) ?_ s hs
    intro x y rx ih st
    exact ih.step ((step x y rx).mp st)
  · intro hs
    refine Sys.Reach.induct (M := N) (motive := M.Reach)
      (fun x hx => Sys.Reach.init ((init x).mpr hx)) ?_ s hs
    intro x y _ ih st
    exact ih.step ((step x y ih).mpr st)

theorem Sys.reachAt_iff_of_agree {M N : Sys S} (init : ∀ s, M.init s ↔ N.init s)
    (step : ∀ s t, M.Reach s → (M.step s t ↔ N.step s t)) :
    ∀ (n : Nat) (s : S), M.ReachAt n s ↔ N.ReachAt n s
  | 0, s => init s
  | n + 1, s => by
    constructor
    · rintro ⟨x, hx, st⟩
      exact ⟨x, (Sys.reachAt_iff_of_agree init step n x).mp hx,
        (step x s (Sys.reach_of_reachAt hx)).mp st⟩
    · rintro ⟨x, hx, st⟩
      have hm := (Sys.reachAt_iff_of_agree init step n x).mpr hx
      exact ⟨x, hm, (step x s (Sys.reach_of_reachAt hm)).mpr st⟩

theorem Sys.jobs_of_agree {M N : Sys S} (init : ∀ s, M.init s ↔ N.init s)
    (step : ∀ s t, M.Reach s → (M.step s t ↔ N.step s t)) :
    (∀ q, StateJob M q ↔ StateJob N q) ∧ (∀ q, ReachJob M q ↔ ReachJob N q) ∧
    (∀ q, StepJob M q ↔ StepJob N q) ∧
    (∀ fair goal, TemporalJob M fair goal ↔ TemporalJob N fair goal) := by
  have reach := Sys.reach_iff_of_agree init step
  have run : ∀ σ, M.Run σ ↔ N.Run σ := by
    intro σ
    constructor
    · intro h
      refine ⟨(init _).mp h.1, fun i => ?_⟩
      rcases h.2 i with same | st
      · exact Or.inl same
      · exact Or.inr ((step _ _ (h.reach i)).mp st)
    · intro h
      have ra : ∀ i, M.Reach (σ i) := fun i => (reach _).mpr (h.reach i)
      refine ⟨(init _).mpr h.1, fun i => ?_⟩
      rcases h.2 i with same | st
      · exact Or.inl same
      · exact Or.inr ((step _ _ (ra i)).mpr st)
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun fair goal => ?_⟩
  · exact ⟨fun h s hs => h s ((reach s).mpr hs), fun h s hs => h s ((reach s).mp hs)⟩
  · exact ⟨fun ⟨s, hs, g⟩ => ⟨s, (reach s).mp hs, g⟩, fun ⟨s, hs, g⟩ => ⟨s, (reach s).mpr hs, g⟩⟩
  · constructor
    · intro h s t hs st d
      have ra := (reach s).mpr hs
      exact h s t ra ((step s t ra).mpr st) d
    · intro h s t hs st d
      exact h s t ((reach s).mp hs) ((step s t hs).mp st) d
  · exact ⟨fun h σ r f => h σ ((run σ).mpr r) f, fun h σ r f => h σ ((run σ).mp r) f⟩

end Agree

section Rewrite

variable {P S : Type}

def SymbolicProgram.rewriteActions (p : SymbolicProgram P S)
    (f : SymbolicAction S → SymbolicAction S) : SymbolicProgram P S :=
  ⟨p.paths, p.guard, p.written, p.actions.map f⟩

def SymbolicProgram.RewriteOnReach (p : SymbolicProgram P S)
    (f : SymbolicAction S → SymbolicAction S) : Prop :=
  ∀ a ∈ p.actions, (f a).id = a.id ∧
    ∀ s, p.system.toSys.Reach s → ((f a).guard s ↔ a.guard s) ∧ (f a).next s = a.next s

theorem SymbolicProgram.rewriteActions_step_iff (p : SymbolicProgram P S)
    {f : SymbolicAction S → SymbolicAction S} (same : p.RewriteOnReach f) {s t : S}
    (hs : p.system.toSys.Reach s) :
    p.system.toSys.step s t ↔ (p.rewriteActions f).system.toSys.step s t := by
  constructor
  · rintro ⟨a, ha, nz, g, rfl⟩
    obtain ⟨hid, agree⟩ := same a ha
    refine ⟨f a, List.mem_map_of_mem ha, ?_, (agree s hs).1.mpr g, (agree s hs).2.symm⟩
    rw [hid]; exact nz
  · rintro ⟨b, hb, nz, g, rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hid, agree⟩ := same a ha
    refine ⟨a, ha, ?_, (agree s hs).1.mp g, (agree s hs).2⟩
    rw [← hid]; exact nz

theorem SymbolicProgram.rewriteActions_reach_iff (p : SymbolicProgram P S)
    {f : SymbolicAction S → SymbolicAction S} (same : p.RewriteOnReach f) (s : S) :
    p.system.toSys.Reach s ↔ (p.rewriteActions f).system.toSys.Reach s :=
  Sys.reach_iff_of_agree (M := p.system.toSys) (N := (p.rewriteActions f).system.toSys)
    (fun _ => Iff.rfl) (fun _ _ hs => p.rewriteActions_step_iff same hs) s

theorem SymbolicProgram.rewriteActions_jobs (p : SymbolicProgram P S)
    {f : SymbolicAction S → SymbolicAction S} (same : p.RewriteOnReach f) :
    let a := p.system.toSys
    let b := (p.rewriteActions f).system.toSys
    (∀ q, StateJob a q ↔ StateJob b q) ∧ (∀ q, ReachJob a q ↔ ReachJob b q) ∧
    (∀ q, StepJob a q ↔ StepJob b q) ∧
    (∀ fair goal, TemporalJob a fair goal ↔ TemporalJob b fair goal) ∧
    (∀ n s, a.ReachAt n s ↔ b.ReachAt n s) := by
  intro a b
  have init : ∀ s, a.init s ↔ b.init s := fun _ => Iff.rfl
  have step : ∀ s t, a.Reach s → (a.step s t ↔ b.step s t) :=
    fun _ _ hs => p.rewriteActions_step_iff same hs
  have jobs := Sys.jobs_of_agree init step
  exact ⟨jobs.1, jobs.2.1, jobs.2.2.1, jobs.2.2.2, Sys.reachAt_iff_of_agree init step⟩

theorem SymbolicProgram.rewriteOnReach_comp (today : SymbolicProgram P S)
    {f g : SymbolicAction S → SymbolicAction S} (first : today.RewriteOnReach f)
    (second : (today.rewriteActions f).RewriteOnReach g) :
    today.RewriteOnReach (g ∘ f) ∧
      (today.rewriteActions f).rewriteActions g = today.rewriteActions (g ∘ f) := by
  refine ⟨fun a ha => ?_, by simp [SymbolicProgram.rewriteActions, List.map_map]⟩
  obtain ⟨id1, agree1⟩ := first a ha
  obtain ⟨id2, agree2⟩ := second (f a) (List.mem_map_of_mem ha)
  refine ⟨id2.trans id1, fun s hs => ?_⟩
  have hs' := (today.rewriteActions_reach_iff first s).mp hs
  exact ⟨(agree2 s hs').1.trans (agree1 s hs).1, (agree2 s hs').2.trans (agree1 s hs).2⟩

theorem SymbolicProgram.plugWrite_eq_rewriteActions {B V : Type} (p : SymbolicProgram P S) (id : Nat)
    (around : (B → V) → S → S) (q : S → B → V) :
    p.plugWrite id around q = p.rewriteActions (SymbolicAction.plugNext id around q) := rfl

theorem SymbolicProgram.plugStep_eq_rewriteActions (p : SymbolicProgram P S) (id : Nat)
    (around : Prop → S → Prop) (q : S → Prop) :
    p.plugStep id around q = p.rewriteActions (SymbolicAction.plug id around q) := rfl

end Rewrite

end Talia
