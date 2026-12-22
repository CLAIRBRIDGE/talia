import Talia.Ref.Jobs
import Talia.Ref.Review
import Talia.Ref.Act

/-!
# No failure for depth, one side

The reference bounds each recursion by a depth (`termFuel`, `deepFuel`). This file proves,
for ONE context of ONE project, that a recursion with a depth above a measure of its input
does not end at the depth bound (`NoDeep`): the evaluator (`eval_nd`, the measure is
`Term.depth`), the read of a state (`reads_own`), the frame (`frame_nd`), the reading of a
formula (`reading_nd`), an invariant as its declaration (`declared_nd`), the verdict from the
readings (`verdictOf_nd`), the search (`explore_nd`). `Ref/DepthS1.lean` uses these lemmas two
times: for the contexts of the project, and for the one context of the flat project.

A context is safe (`SafeCtx`) for the names `ok` when each read of such a name is no failure
for depth. A term of the stage (`Term.s1 ok`) reads only such names and bound names.
-/

namespace Talia.Ref

/-! ## Results that are no failures for depth -/

/-- A value is no failure for depth. -/
theorem NoDeep.ok {α : Type} (a : α) : NoDeep (Except.ok a : Res α) := by
  intro e h
  cases h

/-- A failure with a text that is no depth text is no failure for depth. -/
theorem NoDeep.err {α : Type} {e : String} (h : e ∉ deepMsgs) :
    NoDeep (Except.error e : Res α) := by
  intro e' h'
  cases h'
  exact h

/-- `NoDeep` passes through a bind. -/
theorem NoDeep.bind {α β : Type} {x : Res α} {f : α → Res β} (hx : NoDeep x)
    (hf : ∀ a, x = .ok a → NoDeep (f a)) : NoDeep (x >>= f) := by
  cases x with
  | error e =>
    show NoDeep (Except.error e : Res β)
    exact NoDeep.err (hx e rfl)
  | ok a =>
    show NoDeep (f a)
    exact hf a rfl

/-- `NoDeep` passes through the map of a result. -/
theorem NoDeep.map {α β : Type} (f : α → β) {x : Res α} (hx : NoDeep x) : NoDeep (f <$> x) := by
  cases x with
  | error e =>
    show NoDeep (Except.error e : Res β)
    exact NoDeep.err (hx e rfl)
  | ok a =>
    show NoDeep (Except.ok (f a) : Res β)
    exact NoDeep.ok _

/-- `NoDeep` passes through `mapM`. -/
theorem mapM_nd {α β : Type} (f : α → Res β) : ∀ l : List α,
    (∀ a, a ∈ l → NoDeep (f a)) → NoDeep (l.mapM f)
  | [], _ => by
    simp only [List.mapM_nil]
    exact NoDeep.ok _
  | a :: l, h => by
    simp only [List.mapM_cons]
    exact NoDeep.bind (h a (by simp)) (fun _ _ =>
      NoDeep.bind (mapM_nd f l (fun x hx => h x (by simp [hx]))) (fun _ _ => NoDeep.ok _))

/-- `NoDeep` passes through `anyM`. -/
theorem anyM_nd {α : Type} (f : α → Res Bool) : ∀ l : List α,
    (∀ a, NoDeep (f a)) → NoDeep (l.anyM f)
  | [], _ => by
    simp only [List.anyM]
    exact NoDeep.ok _
  | a :: l, h => by
    simp only [List.anyM]
    refine NoDeep.bind (h a) (fun b _ => ?_)
    cases b
    · exact anyM_nd f l h
    · exact NoDeep.ok _

/-- `NoDeep` passes through `allM`. -/
theorem allM_nd {α : Type} (f : α → Res Bool) : ∀ l : List α,
    (∀ a, a ∈ l → NoDeep (f a)) → NoDeep (l.allM f)
  | [], _ => by
    simp only [List.allM]
    exact NoDeep.ok _
  | a :: l, h => by
    simp only [List.allM]
    refine NoDeep.bind (h a (by simp)) (fun b _ => ?_)
    cases b
    · exact NoDeep.ok _
    · exact allM_nd f l (fun x hx => h x (by simp [hx]))

/-! ## The texts of the other failures -/

/-- The first letter of a text is the first letter of its front part. -/
theorem head_append (a b : String) (c : Char) (h : a.data.head? = some c) :
    (a ++ b).data.head? = some c := by
  rw [String.data_append]
  cases ha : a.data with
  | nil =>
    rw [ha] at h
    cases h
  | cons x xs =>
    rw [ha] at h
    simpa using h

/-- A text whose first letter is not `d` is no failure for depth (`deep_front`). -/
theorem front_nd (e : String) (c : Char) (h : e.data.head? = some c) (hc : c ≠ 'd') :
    e ∉ deepMsgs := by
  intro hm
  have h1 := deep_front e hm
  rw [h] at h1
  exact hc (Option.some.inj h1)

/-- The end of a branch: a value, or a failure whose text starts with `refused` or `fault`. -/
macro "nd_leaf" : tactic => `(tactic| first
  | exact NoDeep.ok _
  | exact NoDeep.err (front_nd _ 'r' (by (repeat (apply head_append)); rfl) (by decide))
  | exact NoDeep.err (front_nd _ 'f' (by (repeat (apply head_append)); rfl) (by decide)))

/-! ## The evaluator -/

theorem asBool_nd (v : Val) : NoDeep (asBool v) := by
  cases v <;> nd_leaf

theorem asInt_nd (v : Val) : NoDeep (asInt v) := by
  cases v <;> nd_leaf

theorem asSet_nd (v : Val) : NoDeep (asSet v) := by
  cases v <;> nd_leaf

/-- A write of a value to a state of a kind is no failure for depth (the tutorial bar). -/
theorem encodeVal_nd (k : SKind) (v : Val) : NoDeep (encodeVal k v) := by
  cases k <;> cases v <;> first | exact asInt_nd _ | nd_leaf

/-- A read of a slot by its kind is no failure for depth (the tutorial bar). -/
theorem decodeVal_nd (k : SKind) (i : Int) : NoDeep (decodeVal k i) := by
  cases k with
  | int => exact NoDeep.ok _
  | bool =>
    simp only [decodeVal]
    split
    · exact NoDeep.ok _
    · split
      · exact NoDeep.ok _
      · nd_leaf
  | enum _ => exact NoDeep.ok _

theorem op1_nd (op : Op1) (v : Val) : NoDeep (op1 op v) := by
  cases op <;> cases v <;> nd_leaf

theorem op2_nd (op : Op2) (x y : Val) : NoDeep (op2 op x y) := by
  cases op <;> cases x <;> cases y <;>
    first
      | nd_leaf
      | (simp only [op2]
         split
         · nd_leaf
         · split <;> nd_leaf)

theorem forallInts_nd {f : Int → Res Bool} (h : ∀ v, NoDeep (f v)) :
    ∀ vs : List Int, NoDeep (forallInts f vs)
  | [] => NoDeep.ok _
  | v :: vs => by
    simp only [forallInts]
    refine NoDeep.bind (h v) (fun b _ => ?_)
    by_cases hb : b = true
    · rw [if_pos hb]
      exact forallInts_nd h vs
    · rw [if_neg hb]
      exact NoDeep.ok _

theorem existsInts_nd {f : Int → Res Bool} (h : ∀ v, NoDeep (f v)) :
    ∀ vs : List Int, NoDeep (existsInts f vs)
  | [] => NoDeep.ok _
  | v :: vs => by
    simp only [existsInts]
    refine NoDeep.bind (h v) (fun b _ => ?_)
    by_cases hb : b = true
    · rw [if_pos hb]
      exact NoDeep.ok _
    · rw [if_neg hb]
      exact existsInts_nd h vs

/-- THE READS OF A CONTEXT ARE NO FAILURES FOR DEPTH: a name that `ok` accepts has a path with
no index, and its read is no failure for depth. -/
def ReadsND (D : Decls) (ok : Path → String → Bool) : Prop :=
  ∀ path x, ok path x = true → (∀ seg, seg ∈ path → seg.index = none) ∧
    ∀ primed s t, NoDeep (D.read (plainPath path) x primed s t)

/-- A name of a term of the stage is read with no failure for depth. -/
theorem evalRef_nd {D : Decls} {ok : Path → String → Bool} (hD : ReadsND D ok) (sc : Scope)
    (s t : St) (path : Path) (x : String) (primed : Bool)
    (hs : ((path.isEmpty && !primed && (keys sc).contains x) || ok path x) = true) :
    NoDeep (evalRef .scopeFirst D sc s t path x primed) := by
  unfold evalRef
  split
  · rename_i hc
    split
    · exact NoDeep.ok _
    · rename_i hl
      have hl' : sc.lookup x = none := hl
      have hok : ok path x = true := by
        rcases (Bool.or_eq_true _ _).mp hs with h | h
        · exfalso
          simp only [Bool.and_eq_true] at h
          have hm : x ∈ keys sc := by simpa using h.2
          obtain ⟨v, hv⟩ := lookup_of_mem sc x hm
          rw [hv] at hl'
          cases hl'
        · exact h
      have hp : path = [] := by
        simp only [Bool.and_eq_true] at hc
        exact List.isEmpty_iff.mp hc.1
      subst hp
      exact (hD [] x hok).2 false s t
  · rename_i hc
    have hok : ok path x = true := by
      rcases (Bool.or_eq_true _ _).mp hs with h | h
      · exact absurd ((Bool.and_eq_true _ _).mp h).1 hc
      · exact h
    obtain ⟨hpl, hr⟩ := hD path x hok
    rw [resolvePath_plain _ _ _ _ _ _ hpl]
    exact hr primed s t

/-- The left part of a maximum below a bound. -/
theorem max_lt_l {a b n : Nat} (h : max a b + 1 < n + 1) : a < n := by
  have := Nat.le_max_left a b
  omega

/-- The right part of a maximum below a bound. -/
theorem max_lt_r {a b n : Nat} (h : max a b + 1 < n + 1) : b < n := by
  have := Nat.le_max_right a b
  omega

/-- One step of a proof that a result is no failure for depth. -/
macro "nd_step" : tactic => `(tactic| first
  | exact NoDeep.ok _
  | assumption
  | exact asBool_nd _
  | exact asInt_nd _
  | exact asSet_nd _
  | exact op1_nd _ _
  | exact op2_nd _ _ _
  | refine NoDeep.bind ?_ (fun _ _ => ?_)
  | split)

/-- THE EVALUATOR DOES NOT END AT THE DEPTH BOUND: a term of the stage whose depth
(`Term.depth`) is below the depth of the evaluator, in a context whose reads are no failures
for depth, has a value or a failure that is no failure for depth. -/
theorem eval_nd {D : Decls} {ok : Path → String → Bool} (hD : ReadsND D ok) (s t : St) :
    ∀ (tm : Term) (n : Nat) (sc : Scope), tm.depth < n → tm.s1 ok (keys sc) = true →
      NoDeep (eval .scopeFirst D n sc s t tm) := by
  intro tm
  induction tm with
  | int v =>
    intro n sc hn _
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [eval]
    exact NoDeep.ok _
  | bool b =>
    intro n sc hn _
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [eval]
    exact NoDeep.ok _
  | setNil =>
    intro n sc hn _
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [eval]
    exact NoDeep.ok _
  | refuse r => intro n sc _ hs; simp [Term.s1] at hs
  | unreachable r => intro n sc _ hs; simp [Term.s1] at hs
  | call path x args => intro n sc _ hs; simp [Term.s1] at hs
  | enabled path x args => intro n sc _ hs; simp [Term.s1] at hs
  | ref path x primed =>
    intro n sc hn hs
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Term.s1] at hs
    simp only [eval]
    exact evalRef_nd hD sc s t path x primed hs
  | un op a iha =>
    intro n sc hn hs
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Term.s1] at hs
    simp only [Term.depth] at hn
    simp only [eval]
    exact NoDeep.bind (iha n sc (by omega) hs) (fun v _ => op1_nd op v)
  | bin op a b iha ihb =>
    intro n sc hn hs
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.depth] at hn
    have ha := iha n sc (max_lt_l hn) hs.1
    have hb := ihb n sc (max_lt_r hn) hs.2
    cases op <;> simp only [eval] <;> repeat' nd_step
  | ite cnd a b ihc iha ihb =>
    intro n sc hn hs
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.depth] at hn
    have hc := ihc n sc (max_lt_l hn) hs.1.1
    have ha := iha n sc (max_lt_l (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_max_right _ _)) hn))
      hs.1.2
    have hb := ihb n sc (max_lt_r (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_max_right _ _)) hn))
      hs.2
    simp only [eval]
    repeat' nd_step
  | letE x v b ihv ihb =>
    intro n sc hn hs
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.depth] at hn
    simp only [eval]
    exact NoDeep.bind (ihv n sc (max_lt_l hn) hs.1)
      (fun vv _ => ihb n ((x, vv) :: sc) (max_lt_r hn) hs.2)
  | range lo hi ihl ihh =>
    intro n sc hn hs
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.depth] at hn
    have hl := ihl n sc (max_lt_l hn) hs.1
    have hh := ihh n sc (max_lt_r hn) hs.2
    simp only [eval]
    repeat' nd_step
  | setCons e r ihe ihr =>
    intro n sc hn hs
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.depth] at hn
    have he := ihe n sc (max_lt_l hn) hs.1
    have hr := ihr n sc (max_lt_r hn) hs.2
    simp only [eval]
    repeat' nd_step
  | quant all x dom body ihd ihb =>
    intro n sc hn hs
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.depth] at hn
    have hd := ihd n sc (max_lt_l hn) hs.1
    have hf : ∀ v : Int, NoDeep
        (eval .scopeFirst D n ((x, Val.int v) :: sc) s t body >>= asBool) :=
      fun v => NoDeep.bind (ihb n ((x, Val.int v) :: sc) (max_lt_r hn) hs.2)
        (fun u _ => asBool_nd u)
    simp only [eval]
    refine NoDeep.bind (NoDeep.bind hd (fun v _ => asSet_nd v)) (fun vs _ => ?_)
    split
    · exact NoDeep.bind (forallInts_nd hf vs) (fun _ _ => NoDeep.ok _)
    · exact NoDeep.bind (existsInts_nd hf vs) (fun _ _ => NoDeep.ok _)

/-! ## The read of a state, and the frame -/

/-- The read of a place of the state is no failure for depth. -/
theorem slotRead_nd (o : Option Nat) (u : St) (nm : String) : NoDeep (slotRead o u nm) := by
  unfold slotRead
  split
  · split <;> nd_leaf
  · nd_leaf

/-- A STATE of a plain copy is read with no failure for depth, from the depth 2 on. -/
theorem readName_own_nd (w : World) (c : Ctx) (hm : c.maps = none) (n : Nat) (x : String)
    (hx : okS c [] x = true) (primed : Bool) (s t : St) :
    NoDeep (readName w (n + 2) c [] x primed s t) := by
  obtain ⟨d, hd⟩ := okS_state hx
  simp only [readName, hd]
  rw [curState_plain w n c x _ hm]
  exact NoDeep.bind (slotRead_nd _ _ _) (fun _ _ => decodeVal_nd _ _)

/-- The reads of the own states of a plain copy are no failures for depth, from the depth 3
on. -/
theorem reads_own (w : World) (c : Ctx) (hm : c.maps = none) (n : Nat) (hn : 3 ≤ n) :
    ReadsND (decls w n c) (okS c) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  intro path x hok
  have hp := okS_nil hok
  subst hp
  refine ⟨fun seg hseg => by simp at hseg, fun primed s t => ?_⟩
  simp only [decls]
  exact readName_own_nd w c hm k x hok primed s t

/-- THE FRAME of the entry, or of a plain copy with no instance inside, is read with no
failure for depth, from the depth 2 on. -/
theorem frame_nd (w : World) (c : Ctx) (hm : c.maps = none) (hi : c.path = [] ∨ c.insts = [])
    (n : Nat) (hn : 2 ≤ n) (s : St) : NoDeep (frame w n c s) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [frame]
  split
  · exact NoDeep.ok _
  · rename_i hp
    have hins : c.insts = [] := by
      rcases hi with h | h
      · rw [h] at hp
        simp at hp
      · exact h
    rw [hins]
    refine NoDeep.bind (mapM_nd _ _ (fun d _ => ?_)) (fun own _ => ?_)
    · rw [curState_plain w k c d.name s hm]
      exact slotRead_nd _ _ _
    · simp only [List.mapM_nil, pure_bind]
      exact NoDeep.ok _

/-! ## The readings -/

/-- EACH PART OF A READING IS NO FAILURE FOR DEPTH: each state part, each frame, each step
formula, each domain and each bound value. -/
def RF.nd : RF → Prop
  | .st q => ∀ s, NoDeep (q s)
  | .atom fr F => (∀ s, NoDeep (fr s)) ∧ ∀ s t, NoDeep (F s t)
  | .not a => a.nd
  | .and a b => a.nd ∧ b.nd
  | .or a b => a.nd ∧ b.nd
  | .all dom body => (∀ s, NoDeep (dom s)) ∧ ∀ v, (body v).nd
  | .any dom body => (∀ s, NoDeep (dom s)) ∧ ∀ v, (body v).nd
  | .bind v body => (∀ s, NoDeep (v s)) ∧ ∀ x, (body x).nd
  | .refuse _ => True

/-- A reading whose parts are no failures for depth is read, in each mode and on each step,
with no failure for depth. -/
theorem RF.rd_nd : ∀ (rf : RF), rf.nd → ∀ (m : Mode) (s t : St), NoDeep (rf.rd m s t)
  | .st q, h, _, s, _ => by
    simp only [RF.nd] at h
    simp only [RF.rd]
    exact h s
  | .atom fr F, h, m, s, t => by
    simp only [RF.nd] at h
    simp only [RF.rd]
    refine NoDeep.bind (h.1 s) (fun a _ => NoDeep.bind (h.1 t) (fun b _ => ?_))
    unfold readStep
    split
    · exact NoDeep.ok _
    · exact NoDeep.bind (h.2 s t) (fun _ _ => NoDeep.ok _)
  | .not a, h, m, s, t => by
    simp only [RF.nd] at h
    simp only [RF.rd]
    exact NoDeep.bind (RF.rd_nd a h _ s t) (fun _ _ => NoDeep.ok _)
  | .and a b, h, m, s, t => by
    simp only [RF.nd] at h
    simp only [RF.rd]
    refine NoDeep.bind (RF.rd_nd a h.1 m s t) (fun v _ => ?_)
    by_cases hv : v = true
    · rw [if_pos hv]
      exact RF.rd_nd b h.2 m s t
    · rw [if_neg hv]
      exact NoDeep.ok _
  | .or a b, h, m, s, t => by
    simp only [RF.nd] at h
    simp only [RF.rd]
    refine NoDeep.bind (RF.rd_nd a h.1 m s t) (fun v _ => ?_)
    by_cases hv : v = true
    · rw [if_pos hv]
      exact NoDeep.ok _
    · rw [if_neg hv]
      exact RF.rd_nd b h.2 m s t
  | .all dom body, h, m, s, t => by
    simp only [RF.nd] at h
    simp only [RF.rd]
    exact NoDeep.bind (h.1 s)
      (fun vs _ => forallInts_nd (fun v => RF.rd_nd (body v) (h.2 v) m s t) vs)
  | .any dom body, h, m, s, t => by
    simp only [RF.nd] at h
    simp only [RF.rd]
    exact NoDeep.bind (h.1 s)
      (fun vs _ => existsInts_nd (fun v => RF.rd_nd (body v) (h.2 v) m s t) vs)
  | .bind v body, h, m, s, t => by
    simp only [RF.nd] at h
    simp only [RF.rd]
    exact NoDeep.bind (h.1 s) (fun x _ => RF.rd_nd (body x) (h.2 x) m s t)
  | .refuse r, _, _, _, _ => by
    simp only [RF.rd]
    nd_leaf

/-- A SAFE CONTEXT for the names `ok`: a plain copy (no `maps`), the entry or a copy with no
instance inside; each name that `ok` accepts is a state by the templates alone; and each read
of such a name is no failure for depth, from the depth 4 on. -/
structure SafeCtx (w : World) (c : Ctx) (ok : Path → String → Bool) : Prop where
  nomaps : c.maps = none
  noinst : c.path = [] ∨ c.insts = []
  static : StaticOk w.proj c.files ok
  reads : ∀ n, 4 ≤ n → ReadsND (decls w n c) ok

/-- A plain copy is a safe context for its own states. -/
theorem safe_own (w : World) (c : Ctx) (hm : c.maps = none) (hi : c.path = [] ∨ c.insts = []) :
    SafeCtx w c (okS c) :=
  { nomaps := hm, noinst := hi, static := static_own w.proj c
    reads := fun n hn => reads_own w c hm n (by omega) }

/-- A SAFE CONTEXT WITH A BOUND `N` ON ITS READS, for the names `ok`: as `SafeCtx`, with two
changes. A name that `ok` accepts is a state or an action by the templates alone (a test of
an action by name is a read); and each read is no failure for depth from the depth `N` on
(a test of an action needs the cost of the action). -/
structure SafeN (w : World) (c : Ctx) (ok : Path → String → Bool) (N : Nat) : Prop where
  nomaps : c.maps = none
  noinst : c.path = [] ∨ c.insts = []
  static : StaticOk2 w.proj c.files ok
  reads : ∀ n, N ≤ n → ReadsND (decls w n c) ok
  four : 4 ≤ N

/-- A safe context is a safe context with the bound 4. -/
theorem SafeCtx.toN {w : World} {c : Ctx} {ok : Path → String → Bool} (h : SafeCtx w c ok) :
    SafeN w c ok 4 :=
  { nomaps := h.nomaps, noinst := h.noinst, static := static2_of h.static, reads := h.reads
    four := Nat.le_refl 4 }

/-- THE READING OF A FORMULA DOES NOT END AT THE DEPTH BOUND: for a term of the stage in a
safe context with the bound `N` on its reads, with the depth of `reading` above the depth of
the term plus `N` and the depth of the term below `termFuel`, each part of the reading is no
failure for depth. -/
theorem reading_ndN {w : World} {c : Ctx} {ok : Path → String → Bool} {N : Nat}
    (h : SafeN w c ok N) :
    ∀ (n : Nat) (tm : Term) (sc : Scope), tm.depth + N ≤ n → tm.depth < termFuel →
      tm.s1 ok (keys sc) = true → (reading w (n + 1) c sc tm).nd := by
  have h4 := h.four
  intro n
  induction n with
  | zero =>
    intro tm sc hn _ _
    omega
  | succ n ih =>
    intro tm sc hn hd hs
    have h2 := namedT_g2 w.proj c.files ok h.static deepFuel tm (keys sc) hs
    have hD := h.reads (n + 1) (by omega)
    have hev : ∀ s t, NoDeep
        (eval .scopeFirst (decls w (n + 1) c) termFuel sc s t tm >>= asBool) :=
      fun s t => NoDeep.bind (eval_nd hD s t tm termFuel sc hd hs) (fun v _ => asBool_nd v)
    have hfr : ∀ s, NoDeep (frame w (n + 1) c s) :=
      fun s => frame_nd w c h.nomaps h.noinst (n + 1) (by omega) s
    have hwhole : (RF.atom (frame w (n + 1) c)
        (fun s t => eval .scopeFirst (decls w (n + 1) c) termFuel sc s t tm >>= asBool)).nd := by
      simp only [RF.nd]
      exact ⟨hfr, hev⟩
    cases h1 : primT w.proj c.files (keys sc) tm with
    | false =>
      rw [reading_st w (n + 1) c sc tm h1 h2]
      simp only [RF.nd]
      exact fun s => hev s s
    | true =>
      have hok := atomOk_g2 w.proj c.files ok h.static tm (keys sc) hs
      cases tm with
      | int v => simp [primT] at h1
      | bool b => simp [primT] at h1
      | setNil => simp [primT] at h1
      | refuse r' => simp [Term.s1] at hs
      | unreachable r' => simp [Term.s1] at hs
      | call path x args => simp [Term.s1] at hs
      | enabled path x args => simp [Term.s1] at hs
      | ref path x primed =>
        rw [reading_ref w (n + 1) c sc _ _ _ h1 h2]
        exact hwhole
      | un op a =>
        simp only [Term.s1] at hs
        simp only [Term.depth] at hn hd
        cases op with
        | not =>
          simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, RF.nd]
          exact ih a sc (by omega) (by omega) hs
        | neg =>
          rw [reading_atomic w (n + 1) c sc _ h1 h2 rfl]
          exact hwhole
      | bin op a b =>
        simp only [Term.s1, Bool.and_eq_true] at hs
        simp only [Term.depth] at hn hd
        have hla := Nat.le_max_left a.depth b.depth
        have hlb := Nat.le_max_right a.depth b.depth
        cases op
        case and =>
          simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, RF.nd]
          exact ⟨ih a sc (by omega) (by omega) hs.1, ih b sc (by omega) (by omega) hs.2⟩
        case or =>
          simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, RF.nd]
          exact ⟨ih a sc (by omega) (by omega) hs.1, ih b sc (by omega) (by omega) hs.2⟩
        case imp =>
          simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, RF.nd]
          exact ⟨ih a sc (by omega) (by omega) hs.1, ih b sc (by omega) (by omega) hs.2⟩
        all_goals
          rw [reading_atomic w (n + 1) c sc _ h1 h2 rfl]
          exact hwhole
      | range lo hi =>
        rw [reading_atomic w (n + 1) c sc _ h1 h2 rfl]
        exact hwhole
      | setCons e r' =>
        rw [reading_atomic w (n + 1) c sc _ h1 h2 rfl]
        exact hwhole
      | ite cnd a b =>
        simp only [Term.s1, Bool.and_eq_true] at hs
        simp only [Term.depth] at hn hd
        have hl1 := Nat.le_max_left cnd.depth (max a.depth b.depth)
        have hl2 := Nat.le_max_right cnd.depth (max a.depth b.depth)
        have hla := Nat.le_max_left a.depth b.depth
        have hlb := Nat.le_max_right a.depth b.depth
        have hc2 := namedT_g2 w.proj c.files ok h.static deepFuel cnd (keys sc) hs.1.1
        cases hc1 : primT w.proj c.files (keys sc) cnd with
        | true =>
          simp only [reading, h1, h2, hc1, hok, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          exact hwhole
        | false =>
          simp only [reading, h1, h2, hc1, hc2, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, RF.nd]
          refine ⟨fun s => eval_nd hD s s cnd termFuel sc (by omega) hs.1.1, fun v => ?_⟩
          cases v with
          | bool bv =>
            cases bv
            · exact ih b sc (by omega) (by omega) hs.2
            · exact ih a sc (by omega) (by omega) hs.1.2
          | int _ => exact trivial
          | set _ => exact trivial
      | letE x v b =>
        simp only [Term.s1, Bool.and_eq_true] at hs
        simp only [Term.depth] at hn hd
        have hla := Nat.le_max_left v.depth b.depth
        have hlb := Nat.le_max_right v.depth b.depth
        have hc2 := namedT_g2 w.proj c.files ok h.static deepFuel v (keys sc) hs.1
        cases hc1 : primT w.proj c.files (keys sc) v with
        | true =>
          simp only [reading, h1, h2, hc1, hok, Bool.true_or, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          exact hwhole
        | false =>
          cases hls : letStep w.proj c.files (x :: keys sc) b with
          | true =>
            simp only [reading, h1, h2, hc1, hls, hok, Bool.false_or, Bool.not_true,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact hwhole
          | false =>
            simp only [reading, h1, h2, hc1, hls, hc2, Bool.false_or, Bool.not_true,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.nd]
            exact ⟨fun s => eval_nd hD s s v termFuel sc (by omega) hs.1,
              fun val => ih b ((x, val) :: sc) (by omega) (by omega) hs.2⟩
      | quant all x dom body =>
        simp only [Term.s1, Bool.and_eq_true] at hs
        simp only [Term.depth] at hn hd
        have hla := Nat.le_max_left dom.depth body.depth
        have hlb := Nat.le_max_right dom.depth body.depth
        have hc2 := namedT_g2 w.proj c.files ok h.static deepFuel dom (keys sc) hs.1
        have hdom : ∀ s, NoDeep
            (eval .scopeFirst (decls w (n + 1) c) termFuel sc s s dom >>= asSet) :=
          fun s => NoDeep.bind (eval_nd hD s s dom termFuel sc (by omega) hs.1)
            (fun v _ => asSet_nd v)
        have hbody : ∀ val : Int, (reading w (n + 1) c ((x, Val.int val) :: sc) body).nd :=
          fun val => ih body ((x, Val.int val) :: sc) (by omega) (by omega) hs.2
        cases hc1 : primT w.proj c.files (keys sc) dom with
        | true =>
          simp only [reading, h1, h2, hc1, hok, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          exact hwhole
        | false =>
          cases all
          · simp only [reading, h1, h2, hc1, hc2, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, RF.nd]
            exact ⟨hdom, hbody⟩
          · simp only [reading, h1, h2, hc1, hc2, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, RF.nd]
            exact ⟨hdom, hbody⟩

/-- THE READING OF A FORMULA DOES NOT END AT THE DEPTH BOUND, in a safe context (the bound 4
on the reads): `reading_ndN` for the names of stage S1. -/
theorem reading_nd {w : World} {c : Ctx} {ok : Path → String → Bool} (h : SafeCtx w c ok) :
    ∀ (n : Nat) (tm : Term) (sc : Scope), tm.depth + 4 ≤ n → tm.depth < termFuel →
      tm.s1 ok (keys sc) = true → (reading w (n + 1) c sc tm).nd :=
  reading_ndN h.toN

/-- AN INVARIANT AS ITS DECLARATION DOES NOT END AT THE DEPTH BOUND, in each of its three
forms (a state invariant, a step invariant with the frame around the body, a formula of an
owner). -/
theorem declared_ndN {w : World} {c : Ctx} {ok : Path → String → Bool} {N : Nat}
    (h : SafeN w c ok N) (pr : Property) (n : Nat) (hn : pr.body.depth + N + 1 ≤ n)
    (hd : pr.body.depth < termFuel) (hs : pr.body.s1 ok [] = true) :
    (declared w (n + 1) c pr).nd := by
  have h4 := h.four
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hr := reading_ndN h k pr.body [] (by omega) hd hs
  have hfr : ∀ s, NoDeep (frame w (k + 1) c s) :=
    fun s => frame_nd w c h.nomaps h.noinst (k + 1) (by omega) s
  simp only [declared]
  split
  · split
    · simp only [RF.nd]
      exact ⟨⟨hfr, fun _ _ => NoDeep.ok _⟩, hr⟩
    · simp only [RF.nd]
      exact ⟨hfr, fun s t => RF.rd_nd _ hr .framed s t⟩
  · exact hr

/-- AN INVARIANT AS ITS DECLARATION DOES NOT END AT THE DEPTH BOUND, in a safe context (the
bound 4 on the reads). -/
theorem declared_nd {w : World} {c : Ctx} {ok : Path → String → Bool} (h : SafeCtx w c ok)
    (pr : Property) (n : Nat) (hn : pr.body.depth + 5 ≤ n) (hd : pr.body.depth < termFuel)
    (hs : pr.body.s1 ok [] = true) : (declared w (n + 1) c pr).nd :=
  declared_ndN h.toN pr n (by omega) hd hs

/-! ## The verdict -/

/-- A result that is no failure for depth and no verdict `depth`. -/
def VGood (x : Res Verdict) : Prop := (∀ v, x = .ok v → v.isDepth = false) ∧ NoDeep x

theorem VGood.ok {v : Verdict} (h : v.isDepth = false) : VGood (pure v) :=
  ⟨fun v' hv => (by cases hv; exact h), NoDeep.ok _⟩

theorem VGood.bind {α : Type} {x : Res α} {f : α → Res Verdict} (hx : NoDeep x)
    (hf : ∀ a, VGood (f a)) : VGood (x >>= f) := by
  cases x with
  | error e =>
    show VGood (Except.error e : Res Verdict)
    exact ⟨fun v hv => (by cases hv), NoDeep.err (hx e rfl)⟩
  | ok a =>
    show VGood (f a)
    exact hf a

theorem VGood.cond (c : Bool) {a b : Res Verdict} (ha : VGood a) (hb : VGood b) :
    VGood (if c then a else b) := by
  cases c
  · simpa using hb
  · simpa using ha

/-- The verdict of a result that is no failure for depth and no verdict `depth` is no verdict
`depth`. -/
theorem verdict_fin {x : Res Verdict} (h : VGood x) :
    (match (generalizing := false) x with | .ok v => v | .error e => refusal e).isDepth =
      false := by
  cases x with
  | ok v => exact h.1 v rfl
  | error e =>
    have hn : e ∉ deepMsgs := h.2 e rfl
    show (refusal e).isDepth = false
    unfold refusal
    split
    · rename_i hc
      exact absurd (by simpa using hc) hn
    · rfl

/-- A verdict chosen by a test is no verdict `depth` when neither choice is. -/
theorem ite_depth (c : Bool) (a b : Verdict) (ha : a.isDepth = false) (hb : b.isDepth = false) :
    (if c then a else b).isDepth = false := by
  cases c
  · simpa using hb
  · simpa using ha

/-- The end of a branch of `verdictOf_nd`. -/
macro "vd_leaf" : tactic => `(tactic| first
  | rfl
  | exact ite_depth _ _ _ rfl rfl
  | exact ite_depth _ _ _ rfl (ite_depth _ _ _ rfl rfl)
  | exact ite_depth _ _ _ (ite_depth _ _ _ rfl rfl) rfl)

/-- THE VERDICT OF A PROPERTY IS NOT THE VERDICT `depth` when each part of its two readings is
no failure for depth: for each kind, each shape and each model. -/
theorem verdictOf_nd (m : Model) (kind : PropKind) (step goalStep : Bool) (rf rfGoal : RF)
    (h : rf.nd) (hg : rfGoal.nd) :
    (verdictOf m kind step goalStep rf rfGoal).isDepth = false := by
  have hst : ∀ r : RF, r.nd → NoDeep (stateTable m r) := by
    intro r hr
    unfold stateTable
    rw [Array.mapM_eq_mapM_toList]
    exact NoDeep.map _ (mapM_nd _ _ (fun s _ => RF.rd_nd r hr .framed s s))
  have het : ∀ (r : RF) (mode : Mode), r.nd → NoDeep (edgeTable m r mode) := by
    intro r mode hr
    unfold edgeTable
    dsimp only
    exact mapM_nd _ _ (fun pr _ => NoDeep.bind (RF.rd_nd r hr mode _ _) (fun _ _ => NoDeep.ok _))
  unfold verdictOf
  refine verdict_fin ?_
  cases kind with
  | refused r => exact VGood.ok rfl
  | invariant =>
    dsimp only
    refine VGood.cond step ?_ ?_
    · refine VGood.bind (anyM_nd _ _ (fun e => ?_)) (fun bad => VGood.ok (by vd_leaf))
      split
      · exact NoDeep.ok _
      · exact NoDeep.bind (RF.rd_nd rf h _ _ _) (fun _ _ => NoDeep.ok _)
    · exact VGood.bind (hst rf h) (fun tb => VGood.ok (by vd_leaf))
  | reach =>
    dsimp only
    exact VGood.cond step (VGood.ok rfl)
      (VGood.bind (hst rf h) (fun tb => VGood.ok (by vd_leaf)))
  | temporal shape =>
    cases shape with
    | alwaysEventually =>
      dsimp only
      refine VGood.cond _ (VGood.ok rfl) ?_
      exact VGood.bind (het rf .angle h) (fun tb => VGood.ok (by vd_leaf))
    | eventuallyAlways =>
      dsimp only
      refine VGood.cond _ (VGood.ok rfl) ?_
      exact VGood.bind (het rf .framed h) (fun tb => VGood.ok (by vd_leaf))
    | always =>
      dsimp only
      refine VGood.cond _ (VGood.ok rfl) ?_
      exact VGood.cond step (VGood.ok rfl)
        (VGood.bind (hst rf h) (fun tb => VGood.ok (by vd_leaf)))
    | eventually =>
      dsimp only
      refine VGood.cond _ (VGood.ok rfl) ?_
      exact VGood.cond step (VGood.ok rfl)
        (VGood.bind (hst rf h) (fun tb => VGood.ok (by vd_leaf)))
    | leadsTo =>
      dsimp only
      refine VGood.cond _ (VGood.ok rfl) ?_
      refine VGood.cond _ (VGood.ok rfl) ?_
      exact VGood.bind (hst rf h) (fun ta =>
        VGood.bind (hst rfGoal hg) (fun tb => VGood.ok (by vd_leaf)))

/-! ## The search -/

/-- The loop of the search is no failure for depth when no step function is. -/
theorem exploreLoop_nd (succ : St → Res Succ) (hs : ∀ s, NoDeep (succ s)) :
    ∀ (fuel : Nat) (x : Search), NoDeep (exploreLoop succ fuel x)
  | 0, _ => NoDeep.ok _
  | fuel + 1, x => by
    simp only [exploreLoop]
    split
    · split
      · exact exploreLoop_nd succ hs fuel _
      · exact NoDeep.bind (hs _) (fun _ _ => exploreLoop_nd succ hs fuel _)
    · exact NoDeep.ok _

/-- THE SEARCH is no failure for depth when the steps from each state are none: the refusal
for the budget is no failure for depth. -/
theorem explore_nd (budget : Nat) (inits : List St) (succ : St → Res Succ)
    (hs : ∀ s, NoDeep (succ s)) : NoDeep (explore budget inits succ) := by
  unfold explore
  dsimp only
  refine NoDeep.bind (exploreLoop_nd succ hs _ _) (fun x _ => ?_)
  split
  · nd_leaf
  · exact NoDeep.ok _

end Talia.Ref
