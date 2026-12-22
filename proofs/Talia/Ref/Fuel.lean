import Talia.Ref.Theorems

/-!
# Fuel refinement

Increasing fuel preserves values and model errors. `reading` can put a failure of
`descend` or `resolvePath` in `RF.refuse`, which prefixes its text with `refused: `.
Those wrapped depth failures must remain fuel failures in this proof relation.
The evaluator and its error reporting are unchanged.
-/

namespace Talia.Ref

/-- `reading` wraps a depth failure from an instance descent in a refusal. -/
theorem reading_ref_depth_wrapped (w : World) (c : Ctx) (x : String) (pr : Property)
    (hp : lookupStatic w.proj c.files [] x = .prop pr)
    (hn : namedT w.proj deepFuel c.files [] (.ref [] x false) = true)
    (s t : St) (mode : Mode) :
    (reading w 1 c [] (.ref [] x false)).rd mode s t =
      .error "refused: depth: the instances are too deep" := by
  simp [reading, primT, hp, hn, resolvePath, descend, pure, Except.pure, RF.rd]
  rfl

/-- The same named step formula can complete when the descent has enough fuel. -/
theorem reading_ref_fuel_three (w : World) (c : Ctx) (x : String) (pr : Property)
    (hp : lookupStatic w.proj c.files [] x = .prop pr)
    (hn : namedT w.proj deepFuel c.files [] (.ref [] x false) = true)
    (hs : isStep w.proj c.files pr.body = true)
    (hf : formulaT w.proj c.files pr.body = false)
    (hc : c.path = []) (s : St) :
    (reading w 3 c [] (.ref [] x false)).rd .framed s s = .ok true := by
  simp [reading, primT, hp, hn, resolvePath, descend, pure, Except.pure, bind, Except.bind, declared, hs, hf,
    RF.rd, frame, hc, readStep, Mode.rd]

inductive FuelError : String → Prop where
  | depth {e : String} : e ∈ deepMsgs → FuelError e
  | refused {e : String} : FuelError e → FuelError s!"refused: {e}"

/-- A genuine model fault cannot be mistaken for a depth failure or its wrapper. -/
theorem FuelError.front {e : String} (h : FuelError e) :
    e.data.head? = some 'd' ∨ e.data.head? = some 'r' := by
  cases h with
  | depth hd =>
    simp only [deepMsgs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl
  | refused _ =>
    exact Or.inr (by change ("refused: " ++ _).data.head? = _; simp [String.data_append])

theorem fault_not_fuel (msg : String) : ¬ FuelError s!"fault: {msg}" := by
  intro h
  have hf := FuelError.front h
  change ("fault: " ++ msg).data.head? = _ ∨ ("fault: " ++ msg).data.head? = _ at hf
  simp [String.data_append] at hf

/-- The right run preserves every completed result of the left run. -/
def FuelRefines {α : Type} (a b : Res α) : Prop :=
  match a with
  | .ok v => b = .ok v
  | .error e => ¬ FuelError e → b = .error e

theorem FuelRefines.refl {α : Type} (a : Res α) : FuelRefines a a := by
  cases a <;> simp [FuelRefines]

theorem FuelRefines.depth {α : Type} {e : String} (h : FuelError e) (b : Res α) :
    FuelRefines (.error e) b := by
  intro hn
  exact False.elim (hn h)

theorem FuelRefines.trans {α : Type} {a b c : Res α}
    (hab : FuelRefines a b) (hbc : FuelRefines b c) : FuelRefines a c := by
  cases a with
  | ok v =>
    change b = .ok v at hab
    rw [hab] at hbc
    exact hbc
  | error e =>
    intro he
    have hb := hab he
    rw [hb] at hbc
    exact hbc he

theorem FuelRefines.bind {α β : Type} {a b : Res α} {f g : α → Res β}
    (hab : FuelRefines a b) (hfg : ∀ v, FuelRefines (f v) (g v)) :
    FuelRefines (a >>= f) (b >>= g) := by
  cases a with
  | ok v =>
    change b = .ok v at hab
    rw [hab]
    exact hfg v
  | error e =>
    intro he
    have hb := hab he
    rw [hb]
    rfl

theorem FuelRefines.mapM {α β : Type} {f g : α → Res β}
    (h : ∀ a, FuelRefines (f a) (g a)) :
    ∀ xs : List α, FuelRefines (xs.mapM f) (xs.mapM g)
  | [] => FuelRefines.refl _
  | a :: xs => by
    simp only [List.mapM_cons]
    exact FuelRefines.bind (h a) (fun _ =>
      FuelRefines.bind (FuelRefines.mapM h xs) (fun _ => FuelRefines.refl _))

theorem FuelRefines.forallInts {f g : Int → Res Bool}
    (h : ∀ v, FuelRefines (f v) (g v)) :
    ∀ vs, FuelRefines (forallInts f vs) (forallInts g vs)
  | [] => FuelRefines.refl _
  | v :: vs => by
    change FuelRefines (do if ← f v then Talia.Ref.forallInts f vs else pure false)
      (do if ← g v then Talia.Ref.forallInts g vs else pure false)
    apply FuelRefines.bind (h v)
    intro b
    cases b
    · exact FuelRefines.refl _
    · exact FuelRefines.forallInts h vs

theorem FuelRefines.existsInts {f g : Int → Res Bool}
    (h : ∀ v, FuelRefines (f v) (g v)) :
    ∀ vs, FuelRefines (existsInts f vs) (existsInts g vs)
  | [] => FuelRefines.refl _
  | v :: vs => by
    change FuelRefines (do if ← f v then pure true else Talia.Ref.existsInts f vs)
      (do if ← g v then pure true else Talia.Ref.existsInts g vs)
    apply FuelRefines.bind (h v)
    intro b
    cases b
    · exact FuelRefines.existsInts h vs
    · exact FuelRefines.refl _

theorem FuelRefines.anyM {α : Type} {f g : α → Res Bool}
    (h : ∀ v, FuelRefines (f v) (g v)) :
    ∀ vs : List α, FuelRefines (vs.anyM f) (vs.anyM g)
  | [] => FuelRefines.refl _
  | v :: vs => by
    simp only [List.anyM]
    apply FuelRefines.bind (h v)
    intro b
    cases b
    · exact FuelRefines.anyM h vs
    · exact FuelRefines.refl _

theorem FuelRefines.allM {α : Type} {f g : α → Res Bool}
    (h : ∀ v, FuelRefines (f v) (g v)) :
    ∀ vs : List α, FuelRefines (vs.allM f) (vs.allM g)
  | [] => FuelRefines.refl _
  | v :: vs => by
    simp only [List.allM]
    apply FuelRefines.bind (h v)
    intro b
    cases b
    · exact FuelRefines.refl _
    · exact FuelRefines.allM h vs

/-- A depth failure remains a fuel failure when `reading` wraps it in a refusal. -/
theorem FuelRefines.refusedBind {α β : Type} {a b : Res α} {f g : α → Res β}
    (hab : FuelRefines a b) (hfg : ∀ v, FuelRefines (f v) (g v)) :
    FuelRefines
      (match a with | .ok v => f v | .error e => .error s!"refused: {e}")
      (match b with | .ok v => g v | .error e => .error s!"refused: {e}") := by
  cases a with
  | ok v =>
    change b = .ok v at hab
    subst b
    exact hfg v
  | error e =>
    intro he
    have hb := hab (fun hd => he (FuelError.refused hd))
    cases b with
    | ok v => cases hb
    | error e' =>
      cases hb
      rfl

/-- Scope-first lookup never observes the zero-fuel `declared` field. -/
structure Decls.FuelRefines (D E : Decls) : Prop where
  read : ∀ p x primed s t, Talia.Ref.FuelRefines (D.read p x primed s t) (E.read p x primed s t)
  test : ∀ p x args s t, Talia.Ref.FuelRefines (D.test p x args s t) (E.test p x args s t)
  enabled : ∀ p x args s, Talia.Ref.FuelRefines (D.enabled p x args s) (E.enabled p x args s)

theorem atomInt_fuel {D E : Decls} (h : D.FuelRefines E) (sc : Scope) (s t : St) (a : Atom) :
    FuelRefines (atomInt .scopeFirst D sc s t a) (atomInt .scopeFirst E sc s t a) := by
  cases a with
  | int v => exact FuelRefines.refl _
  | name x =>
    simp only [atomInt, bound]
    cases sc.lookup x with
    | some v => exact FuelRefines.refl _
    | none => exact FuelRefines.bind (h.read _ _ _ _ _) (fun _ => FuelRefines.refl _)

theorem atomsInt_fuel {D E : Decls} (h : D.FuelRefines E) (sc : Scope) (s t : St) :
    ∀ args, FuelRefines (atomsInt .scopeFirst D sc s t args) (atomsInt .scopeFirst E sc s t args)
  | [] => FuelRefines.refl _
  | a :: args => by
    simp only [atomsInt]
    exact FuelRefines.bind (atomInt_fuel h sc s t a) (fun _ =>
      FuelRefines.bind (atomsInt_fuel h sc s t args) (fun _ => FuelRefines.refl _))

theorem resolvePath_fuel {D E : Decls} (h : D.FuelRefines E) (sc : Scope) (s t : St) :
    ∀ path, FuelRefines (resolvePath .scopeFirst D sc s t path) (resolvePath .scopeFirst E sc s t path)
  | [] => FuelRefines.refl _
  | seg :: rest => by
    simp only [resolvePath]
    have hs : FuelRefines (resolveSeg .scopeFirst D sc s t seg)
        (resolveSeg .scopeFirst E sc s t seg) := by
      unfold resolveSeg
      cases seg.index with
      | none => exact FuelRefines.refl _
      | some a => exact FuelRefines.bind (atomInt_fuel h sc s t a) (fun _ => FuelRefines.refl _)
    exact FuelRefines.bind hs (fun _ =>
      FuelRefines.bind (resolvePath_fuel h sc s t rest) (fun _ => FuelRefines.refl _))

theorem evalRef_fuel {D E : Decls} (h : D.FuelRefines E) (sc : Scope) (s t : St)
    (path : Path) (x : String) (primed : Bool) :
    FuelRefines (evalRef .scopeFirst D sc s t path x primed)
      (evalRef .scopeFirst E sc s t path x primed) := by
  simp only [evalRef, bound]
  split
  · cases sc.lookup x with
    | none => exact h.read _ _ _ _ _
    | some v => exact FuelRefines.refl _
  · exact FuelRefines.bind (resolvePath_fuel h sc s t path) (fun _ => h.read _ _ _ _ _)

theorem eval_fuel {D E : Decls} (h : D.FuelRefines E) :
    ∀ (n m : Nat), n ≤ m → ∀ (sc : Scope) (s t : St) (tm : Term),
      FuelRefines (eval .scopeFirst D n sc s t tm) (eval .scopeFirst E m sc s t tm) := by
  intro n
  induction n with
  | zero =>
    intro m _ sc s t tm
    exact FuelRefines.depth (FuelError.depth (by simp [deepMsgs])) _
  | succ n ih =>
    intro m hnm sc s t tm
    cases m with
    | zero => omega
    | succ m =>
      have hnm' : n ≤ m := by omega
      have sub := ih m hnm'
      cases tm with
      | int v => exact FuelRefines.refl _
      | bool b => exact FuelRefines.refl _
      | setNil => exact FuelRefines.refl _
      | refuse r => exact FuelRefines.refl _
      | unreachable r => exact FuelRefines.refl _
      | ref path x primed => exact evalRef_fuel h sc s t path x primed
      | call path x args =>
        simp only [eval]
        exact FuelRefines.bind (resolvePath_fuel h sc s t path) (fun _ =>
          FuelRefines.bind (atomsInt_fuel h sc s t args) (fun _ => h.test _ _ _ _ _))
      | enabled path x args =>
        simp only [eval]
        exact FuelRefines.bind (resolvePath_fuel h sc s t path) (fun _ =>
          FuelRefines.bind (atomsInt_fuel h sc s t args) (fun _ => h.enabled _ _ _ _))
      | un op a =>
        simp only [eval]
        exact FuelRefines.bind (sub sc s t a) (fun _ => FuelRefines.refl _)
      | bin op a b =>
        cases op <;> simp only [eval]
        all_goals
          repeat first
            | exact FuelRefines.refl _
            | exact sub _ _ _ _
            | apply FuelRefines.bind
            | intro v
            | split
      | ite c a b =>
        simp only [eval]
        apply FuelRefines.bind
          (FuelRefines.bind (sub sc s t c) (fun _ => FuelRefines.refl _))
        intro v
        cases v
        · exact sub sc s t b
        · exact sub sc s t a
      | letE x v b =>
        simp only [eval]
        exact FuelRefines.bind (sub sc s t v) (fun val => sub ((x, val) :: sc) s t b)
      | range lo hi =>
        simp only [eval]
        exact FuelRefines.bind
          (FuelRefines.bind (sub sc s t lo) (fun _ => FuelRefines.refl _)) (fun _ =>
          FuelRefines.bind
            (FuelRefines.bind (sub sc s t hi) (fun _ => FuelRefines.refl _)) (fun _ =>
            FuelRefines.refl _))
      | setCons e r =>
        simp only [eval]
        exact FuelRefines.bind
          (FuelRefines.bind (sub sc s t e) (fun _ => FuelRefines.refl _)) (fun _ =>
          FuelRefines.bind
            (FuelRefines.bind (sub sc s t r) (fun _ => FuelRefines.refl _)) (fun _ =>
            FuelRefines.refl _))
      | quant all x dom body =>
        simp only [eval]
        apply FuelRefines.bind
          (FuelRefines.bind (sub sc s t dom) (fun _ => FuelRefines.refl _))
        intro vs
        have hb : ∀ v, FuelRefines
              (eval .scopeFirst D n ((x, .int v) :: sc) s t body >>= asBool)
              (eval .scopeFirst E m ((x, .int v) :: sc) s t body >>= asBool) :=
            fun v => FuelRefines.bind (sub ((x, .int v) :: sc) s t body)
              (fun _ => FuelRefines.refl _)
        cases all
        · exact FuelRefines.bind (FuelRefines.existsInts hb vs) (fun _ => FuelRefines.refl _)
        · exact FuelRefines.bind (FuelRefines.forallInts hb vs) (fun _ => FuelRefines.refl _)

/-- Formula refinement observes both polarity modes on every pair of states. -/
def RF.FuelRefines (a b : RF) : Prop :=
  ∀ mode s t, Talia.Ref.FuelRefines (a.rd mode s t) (b.rd mode s t)

theorem RF.FuelRefines.refl (a : RF) : a.FuelRefines a :=
  fun _ _ _ => Talia.Ref.FuelRefines.refl _

theorem RF.FuelRefines.st {f g : St → Res Bool}
    (h : ∀ s, Talia.Ref.FuelRefines (f s) (g s)) :
    (RF.st f).FuelRefines (.st g) := fun _ s _ => h s

theorem RF.FuelRefines.atom {f g : St → Res Frame} {F G : St → St → Res Bool}
    (hfr : ∀ s, Talia.Ref.FuelRefines (f s) (g s))
    (hF : ∀ s t, Talia.Ref.FuelRefines (F s t) (G s t)) :
    (RF.atom f F).FuelRefines (.atom g G) := by
  intro mode s t
  simp only [RF.rd]
  apply Talia.Ref.FuelRefines.bind (hfr s)
  intro a
  apply Talia.Ref.FuelRefines.bind (hfr t)
  intro b
  unfold readStep
  split
  · exact Talia.Ref.FuelRefines.refl _
  · exact Talia.Ref.FuelRefines.bind (hF s t) (fun _ => Talia.Ref.FuelRefines.refl _)

theorem RF.FuelRefines.not {a b : RF} (h : a.FuelRefines b) :
    a.not.FuelRefines b.not := by
  intro mode s t
  exact Talia.Ref.FuelRefines.bind (h (swapMode mode) s t)
    (fun _ => Talia.Ref.FuelRefines.refl _)

theorem RF.FuelRefines.and {a b c d : RF} (h : a.FuelRefines b) (k : c.FuelRefines d) :
    (a.and c).FuelRefines (b.and d) := by
  intro mode s t
  apply Talia.Ref.FuelRefines.bind (h mode s t)
  intro v
  cases v
  · exact Talia.Ref.FuelRefines.refl _
  · exact k mode s t

theorem RF.FuelRefines.or {a b c d : RF} (h : a.FuelRefines b) (k : c.FuelRefines d) :
    (a.or c).FuelRefines (b.or d) := by
  intro mode s t
  apply Talia.Ref.FuelRefines.bind (h mode s t)
  intro v
  cases v
  · exact k mode s t
  · exact Talia.Ref.FuelRefines.refl _

theorem RF.FuelRefines.sides {a b c d : RF} (h : a.FuelRefines b) (k : c.FuelRefines d)
    (different : Bool) : (RF.sides different a c).FuelRefines (RF.sides different b d) := by
  cases different
  · exact (h.and k).or (h.not.and k.not)
  · exact (h.and k.not).or (h.not.and k)

theorem RF.FuelRefines.bind {f g : St → Res Val} {a b : Val → RF}
    (h : ∀ s, Talia.Ref.FuelRefines (f s) (g s)) (k : ∀ v, (a v).FuelRefines (b v)) :
    (RF.bind f a).FuelRefines (.bind g b) :=
  fun mode s t => Talia.Ref.FuelRefines.bind (h s) (fun v => k v mode s t)

theorem RF.FuelRefines.all {f g : St → Res (List Int)} {a b : Int → RF}
    (h : ∀ s, Talia.Ref.FuelRefines (f s) (g s)) (k : ∀ v, (a v).FuelRefines (b v)) :
    (RF.all f a).FuelRefines (.all g b) :=
  fun mode s t => Talia.Ref.FuelRefines.bind (h s) (fun vs =>
    Talia.Ref.FuelRefines.forallInts (fun v => k v mode s t) vs)

theorem RF.FuelRefines.any {f g : St → Res (List Int)} {a b : Int → RF}
    (h : ∀ s, Talia.Ref.FuelRefines (f s) (g s)) (k : ∀ v, (a v).FuelRefines (b v)) :
    (RF.any f a).FuelRefines (.any g b) :=
  fun mode s t => Talia.Ref.FuelRefines.bind (h s) (fun vs =>
    Talia.Ref.FuelRefines.existsInts (fun v => k v mode s t) vs)

theorem RF.rd_result {α : Type} (r : Res α) (f : α → RF) (mode : Mode) (s t : St) :
    (match r with | .ok a => f a | .error e => RF.refuse e).rd mode s t =
      (match r with | .ok a => (f a).rd mode s t | .error e => .error s!"refused: {e}") := by
  cases r <;> rfl

theorem RF.FuelRefines.result {α : Type} {r r' : Res α} {f g : α → RF}
    (h : Talia.Ref.FuelRefines r r') (k : ∀ a, (f a).FuelRefines (g a)) :
    (match r with | .ok a => f a | .error e => RF.refuse e).FuelRefines
      (match r' with | .ok a => g a | .error e => RF.refuse e) := by
  classical
  intro mode s t
  cases r with
  | ok a =>
    change r' = .ok a at h
    subst r'
    exact k a mode s t
  | error e =>
    cases r' with
    | ok a =>
      by_cases he : FuelError e
      · exact Talia.Ref.FuelRefines.depth (FuelError.refused he) _
      · have hh := h he
        cases hh
    | error e' =>
      by_cases he : FuelError e
      · exact Talia.Ref.FuelRefines.depth (FuelError.refused he) _
      · have hh := h he
        cases hh
        exact Talia.Ref.FuelRefines.refl _

end Talia.Ref
