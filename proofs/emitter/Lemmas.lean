import Semantics

/-!
# General lemmas on `eval`

- `eval_agree`: `eval` reads only the free names of an expression.
- `eval_subst`: a lazy name is its expression put in its place, when no binder captures a name
  of that expression. This is the meaning of `LET` and of an operator argument in TLC.
-/

set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace Emitter

/-- The names that `e` reads and does not bind. -/
def Expr.fv : Expr → List String
  | .lit _ => []
  | .var x => [x]
  | .prime _ => []
  | .after e => e.fv
  | .not e => e.fv
  | .and a b | .or a b | .implies a b => a.fv ++ b.fv
  | .ite c a b => c.fv ++ a.fv ++ b.fv
  | .case g v r => g.fv ++ v.fv ++ r.fv
  | .other v => v.fv
  | .caseEnd => []
  | .assert c _ => c.fv
  | .eq a b | .ne a b | .lt a b | .le a b | .gt a b | .ge a b => a.fv ++ b.fv
  | .add a b | .sub a b | .div a b => a.fv ++ b.fv
  | .mem a b | .notMem a b | .subseteq a b => a.fv ++ b.fv
  | .setNil => []
  | .setCons a b => a.fv ++ b.fv
  | .interval a b | .cup a b | .diff a b => a.fv ++ b.fv
  | .powerset a => a.fv
  | .intSet | .strSet | .boolSet | .recSetNil => []
  | .recSetCons _ s r => s.fv ++ r.fv
  | .fnSet a b => a.fv ++ b.fv
  | .filter x s p | .all x s p | .ex x s p | .fnCons x s p => s.fv ++ p.fv.filter (· != x)
  | .recNil | .tupNil => []
  | .recCons _ a b | .tupCons a b => a.fv ++ b.fv
  | .apply a b => a.fv ++ b.fv
  | .field r _ => r.fv
  | .domain f => f.fv
  | .except f k v => f.fv ++ k.fv ++ v.fv
  | .single a b | .override a b => a.fv ++ b.fv
  | .len s => s.fv
  | .subseq s m n => s.fv ++ m.fv ++ n.fv
  | .letIn x e b => e.fv ++ b.fv.filter (· != x)
  | .call _ a => a.fv
  | .call2 _ a b => a.fv ++ b.fv

/-- Each name that a binder or a `LET` in `e` binds. -/
def Expr.binders : Expr → List String
  | .lit _ | .var _ | .prime _ | .caseEnd | .setNil | .intSet | .strSet | .boolSet
  | .recSetNil | .recNil | .tupNil => []
  | .after e | .not e | .other e | .assert e _ | .powerset e | .field e _ | .domain e
  | .len e | .call _ e => e.binders
  | .and a b | .or a b | .implies a b | .eq a b | .ne a b | .lt a b | .le a b | .gt a b
  | .ge a b | .add a b | .sub a b | .div a b | .mem a b | .notMem a b | .subseteq a b
  | .setCons a b | .interval a b | .cup a b | .diff a b | .recSetCons _ a b | .fnSet a b
  | .recCons _ a b | .tupCons a b | .apply a b | .single a b | .override a b
  | .call2 _ a b => a.binders ++ b.binders
  | .ite a b c | .case a b c | .except a b c | .subseq a b c =>
      a.binders ++ b.binders ++ c.binders
  | .filter x s p | .all x s p | .ex x s p | .fnCons x s p | .letIn x s p =>
      x :: s.binders ++ p.binders

/-- `e` with `a` in place of each free `x`. -/
def substE (x : String) (a : Expr) : Expr → Expr
  | .lit v => .lit v
  | .var y => if y = x then a else .var y
  | .prime y => .prime y
  | .after e => .after (substE x a e)
  | .not e => .not (substE x a e)
  | .and b c => .and (substE x a b) (substE x a c)
  | .or b c => .or (substE x a b) (substE x a c)
  | .implies b c => .implies (substE x a b) (substE x a c)
  | .ite c b d => .ite (substE x a c) (substE x a b) (substE x a d)
  | .case g v r => .case (substE x a g) (substE x a v) (substE x a r)
  | .other v => .other (substE x a v)
  | .caseEnd => .caseEnd
  | .assert c m => .assert (substE x a c) m
  | .eq b c => .eq (substE x a b) (substE x a c)
  | .ne b c => .ne (substE x a b) (substE x a c)
  | .lt b c => .lt (substE x a b) (substE x a c)
  | .le b c => .le (substE x a b) (substE x a c)
  | .gt b c => .gt (substE x a b) (substE x a c)
  | .ge b c => .ge (substE x a b) (substE x a c)
  | .add b c => .add (substE x a b) (substE x a c)
  | .sub b c => .sub (substE x a b) (substE x a c)
  | .div b c => .div (substE x a b) (substE x a c)
  | .mem b c => .mem (substE x a b) (substE x a c)
  | .notMem b c => .notMem (substE x a b) (substE x a c)
  | .subseteq b c => .subseteq (substE x a b) (substE x a c)
  | .setNil => .setNil
  | .setCons b c => .setCons (substE x a b) (substE x a c)
  | .interval b c => .interval (substE x a b) (substE x a c)
  | .cup b c => .cup (substE x a b) (substE x a c)
  | .diff b c => .diff (substE x a b) (substE x a c)
  | .powerset b => .powerset (substE x a b)
  | .intSet => .intSet
  | .strSet => .strSet
  | .boolSet => .boolSet
  | .recSetNil => .recSetNil
  | .recSetCons f s r => .recSetCons f (substE x a s) (substE x a r)
  | .fnSet b c => .fnSet (substE x a b) (substE x a c)
  | .filter y s p => .filter y (substE x a s) (if y = x then p else substE x a p)
  | .all y s p => .all y (substE x a s) (if y = x then p else substE x a p)
  | .ex y s p => .ex y (substE x a s) (if y = x then p else substE x a p)
  | .fnCons y s p => .fnCons y (substE x a s) (if y = x then p else substE x a p)
  | .recNil => .recNil
  | .recCons f b c => .recCons f (substE x a b) (substE x a c)
  | .tupNil => .tupNil
  | .tupCons b c => .tupCons (substE x a b) (substE x a c)
  | .apply b c => .apply (substE x a b) (substE x a c)
  | .field r f => .field (substE x a r) f
  | .domain f => .domain (substE x a f)
  | .except f k v => .except (substE x a f) (substE x a k) (substE x a v)
  | .single b c => .single (substE x a b) (substE x a c)
  | .override b c => .override (substE x a b) (substE x a c)
  | .len s => .len (substE x a s)
  | .subseq s m n => .subseq (substE x a s) (substE x a m) (substE x a n)
  | .letIn y e b => .letIn y (substE x a e) (if y = x then b else substE x a b)
  | .call f b => .call f (substE x a b)
  | .call2 f b c => .call2 f (substE x a b) (substE x a c)

/-- A name: a local, else a global. -/
def lookupB (l g : List (String × Binding)) (z : String) : Option Binding :=
  match find? z l with
  | some b => some b
  | none => find? z g

theorem lookupVar_scope (env : Env) (l₁ g₁ l₂ g₂ : List (String × Binding)) (z : String)
    (h : lookupB l₁ g₁ z = lookupB l₂ g₂ z) :
    lookupVar { env with locals := l₁, globals := g₁ } z =
      lookupVar { env with locals := l₂, globals := g₂ } z := by
  unfold lookupVar
  unfold lookupB at h
  simp only
  cases h1 : find? z l₁ <;> cases h2 : find? z l₂ <;> simp only [h1, h2] at h ⊢ <;>
    first | (rw [h]) | (rw [← h]) | (cases h; rfl)

/-- The lazy value of `a` in `env`: what `LET` and an operator argument bind. -/
def thunk (env : Env) (a : Expr) : Binding := .lazy fun c k => eval (env.at c k) a

set_option hygiene false in
macro "sub_fv" : term => `(fun z hz => h z (by simp [Expr.fv, hz]))

theorem find_cons_ne {α : Type} (x z : String) (b : α) (l : List (String × α)) (hz : z ≠ x) :
    find? z ((x, b) :: l) = find? z l := by
  simp [find?, hz]

theorem lookupB_push_same (x : String) (b : Binding) (l g : List (String × Binding)) :
    lookupB ((x, b) :: l) g x = some b := by
  simp [lookupB, find?]

theorem lookupB_push_ne (x z : String) (b : Binding) (l g : List (String × Binding))
    (hz : z ≠ x) : lookupB ((x, b) :: l) g z = lookupB l g z := by
  simp [lookupB, find?, hz]

/-- The names of `p` other than `x`, for a body under a binder `x`. -/
theorem push_agree (x : String) (b₁ b₂ : Binding) (hb : b₁ = b₂) (p : List String)
    (l₁ g₁ l₂ g₂ : List (String × Binding))
    (h : ∀ z ∈ p.filter (· != x), lookupB l₁ g₁ z = lookupB l₂ g₂ z) :
    ∀ z ∈ p, lookupB ((x, b₁) :: l₁) g₁ z = lookupB ((x, b₂) :: l₂) g₂ z := by
  intro z hz
  by_cases hzx : z = x
  · subst hzx; rw [lookupB_push_same, lookupB_push_same, hb]
  · rw [lookupB_push_ne _ _ _ _ _ hzx, lookupB_push_ne _ _ _ _ _ hzx]
    exact h z (by simp [hz, hzx])

/-- `eval` reads only the free names of `e`. -/
theorem eval_agree (e : Expr) : ∀ (env : Env) (l₁ g₁ l₂ g₂ : List (String × Binding)),
    (∀ z ∈ e.fv, lookupB l₁ g₁ z = lookupB l₂ g₂ z) →
    eval { env with locals := l₁, globals := g₁ } e =
      eval { env with locals := l₂, globals := g₂ } e := by
  induction e with
  | lit v => intros; rfl
  | var x =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    exact lookupVar_scope env l₁ g₁ l₂ g₂ x (h x (by simp [Expr.fv]))
  | prime x => intros; rfl
  | after e ih =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    cases hn : env.ctx.nxt with
    | none => rfl
    | some s => exact ih { env with ctx := ⟨s, none⟩ } l₁ g₁ l₂ g₂ sub_fv
  | not e ih =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [ih env l₁ g₁ l₂ g₂ sub_fv]
  | and a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | or a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | implies a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | ite c a b ihc iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    rw [ihc env l₁ g₁ l₂ g₂ sub_fv, iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | case g v r ihg ihv ihr =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    rw [ihg env l₁ g₁ l₂ g₂ sub_fv, ihv env l₁ g₁ l₂ g₂ sub_fv, ihr env l₁ g₁ l₂ g₂ sub_fv]
  | other v ih =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; exact ih env l₁ g₁ l₂ g₂ sub_fv
  | caseEnd => intros; rfl
  | assert c m ih =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [ih env l₁ g₁ l₂ g₂ sub_fv]
  | eq a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | ne a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | lt a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | le a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | gt a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | ge a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | add a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | sub a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | div a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | mem a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | notMem a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | subseteq a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | setNil => intros; rfl
  | setCons a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | interval a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | cup a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | diff a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | powerset a ih =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [ih env l₁ g₁ l₂ g₂ sub_fv]
  | intSet => intros; rfl
  | strSet => intros; rfl
  | boolSet => intros; rfl
  | recSetNil => intros; rfl
  | recSetCons f a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | fnSet a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | filter x s p ihs ihp =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    have hp : (fun v => asBool (eval ({ env with locals := l₁, globals := g₁ }.push x (.val v)) p))
        = (fun v => asBool (eval ({ env with locals := l₂, globals := g₂ }.push x (.val v)) p)) := by
      funext v
      exact congrArg asBool (ihp env ((x, .val v) :: l₁) g₁ ((x, .val v) :: l₂) g₂
        (push_agree x _ _ rfl p.fv l₁ g₁ l₂ g₂ sub_fv))
    rw [ihs env l₁ g₁ l₂ g₂ sub_fv, hp]
  | all x s p ihs ihp =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    have hp : (fun v => asBool (eval ({ env with locals := l₁, globals := g₁ }.push x (.val v)) p))
        = (fun v => asBool (eval ({ env with locals := l₂, globals := g₂ }.push x (.val v)) p)) := by
      funext v
      exact congrArg asBool (ihp env ((x, .val v) :: l₁) g₁ ((x, .val v) :: l₂) g₂
        (push_agree x _ _ rfl p.fv l₁ g₁ l₂ g₂ sub_fv))
    rw [ihs env l₁ g₁ l₂ g₂ sub_fv, hp]
  | ex x s p ihs ihp =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    have hp : (fun v => asBool (eval ({ env with locals := l₁, globals := g₁ }.push x (.val v)) p))
        = (fun v => asBool (eval ({ env with locals := l₂, globals := g₂ }.push x (.val v)) p)) := by
      funext v
      exact congrArg asBool (ihp env ((x, .val v) :: l₁) g₁ ((x, .val v) :: l₂) g₂
        (push_agree x _ _ rfl p.fv l₁ g₁ l₂ g₂ sub_fv))
    rw [ihs env l₁ g₁ l₂ g₂ sub_fv, hp]
  | fnCons x s p ihs ihp =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    have hp : (fun v => (v, eval ({ env with locals := l₁, globals := g₁ }.push x (.val v)) p))
        = (fun v => (v, eval ({ env with locals := l₂, globals := g₂ }.push x (.val v)) p)) := by
      funext v
      exact congrArg (Prod.mk v) (ihp env ((x, .val v) :: l₁) g₁ ((x, .val v) :: l₂) g₂
        (push_agree x _ _ rfl p.fv l₁ g₁ l₂ g₂ sub_fv))
    rw [ihs env l₁ g₁ l₂ g₂ sub_fv, hp]
  | recNil => intros; rfl
  | recCons f a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | tupNil => intros; rfl
  | tupCons a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | apply a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    rw [iha { env with keepLazy := true } l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | field r f ih =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [ih env l₁ g₁ l₂ g₂ sub_fv]
  | domain f ih =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [ih env l₁ g₁ l₂ g₂ sub_fv]
  | except f k v ihf ihk ihv =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    rw [ihf env l₁ g₁ l₂ g₂ sub_fv, ihk env l₁ g₁ l₂ g₂ sub_fv, ihv env l₁ g₁ l₂ g₂ sub_fv]
  | single a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | override a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [iha env l₁ g₁ l₂ g₂ sub_fv, ihb env l₁ g₁ l₂ g₂ sub_fv]
  | len s ih =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]; rw [ih env l₁ g₁ l₂ g₂ sub_fv]
  | subseq s m n ihs ihm ihn =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    rw [ihs env l₁ g₁ l₂ g₂ sub_fv, ihm env l₁ g₁ l₂ g₂ sub_fv, ihn env l₁ g₁ l₂ g₂ sub_fv]
  | letIn x e b ihe ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    have he : (Binding.lazy fun c k => eval ({ env with locals := l₁, globals := g₁ }.at c k) e)
        = (Binding.lazy fun c k => eval ({ env with locals := l₂, globals := g₂ }.at c k) e) := by
      congr 1; funext c k
      exact ihe (env.at c k) l₁ g₁ l₂ g₂ sub_fv
    exact ihb env ((x, _) :: l₁) g₁ ((x, _) :: l₂) g₂ (push_agree x _ _ he b.fv l₁ g₁ l₂ g₂ sub_fv)
  | call f a ih =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    have ha : (Binding.lazy fun c k => eval ({ env with locals := l₁, globals := g₁ }.at c k) a)
        = (Binding.lazy fun c k => eval ({ env with locals := l₂, globals := g₂ }.at c k) a) := by
      congr 1; funext c k
      exact ih (env.at c k) l₁ g₁ l₂ g₂ sub_fv
    rw [ha]
  | call2 f a b iha ihb =>
    intro env l₁ g₁ l₂ g₂ h
    simp only [eval]
    have ha : (Binding.lazy fun c k => eval ({ env with locals := l₁, globals := g₁ }.at c k) a)
        = (Binding.lazy fun c k => eval ({ env with locals := l₂, globals := g₂ }.at c k) a) := by
      congr 1; funext c k
      exact iha (env.at c k) l₁ g₁ l₂ g₂ sub_fv
    have hb : (Binding.lazy fun c k => eval ({ env with locals := l₁, globals := g₁ }.at c k) b)
        = (Binding.lazy fun c k => eval ({ env with locals := l₂, globals := g₂ }.at c k) b) := by
      congr 1; funext c k
      exact ihb (env.at c k) l₁ g₁ l₂ g₂ sub_fv
    rw [ha, hb]

/-- The same, for 2 environments with the same state, control, operators and order. -/
theorem eval_agree' (e : Expr) (env₁ env₂ : Env) (hops : env₁.ops = env₂.ops)
    (hord : env₁.ord = env₂.ord) (hctx : env₁.ctx = env₂.ctx) (hk : env₁.keepLazy = env₂.keepLazy)
    (h : ∀ z ∈ e.fv, lookupB env₁.locals env₁.globals z = lookupB env₂.locals env₂.globals z) :
    eval env₁ e = eval env₂ e := by
  have h1 : env₁ = { env₁ with locals := env₁.locals, globals := env₁.globals } := rfl
  have h2 : env₂ = { env₁ with locals := env₂.locals, globals := env₂.globals } := by
    cases env₁; cases env₂; simp_all
  rw [h1, h2]
  exact eval_agree e env₁ _ _ _ _ h

/-- A binder that `e` does not read changes nothing. -/
theorem eval_push_fresh (e : Expr) (env : Env) (x : String) (b : Binding) (hx : x ∉ e.fv) :
    eval (env.push x b) e = eval env e := by
  apply eval_agree' e (env.push x b) env rfl rfl rfl rfl
  intro z hz
  have hzx : z ≠ x := fun h => hx (h ▸ hz)
  exact lookupB_push_ne x z b env.locals env.globals hzx

theorem env_at_self (env : Env) : env.at env.ctx env.keepLazy = env := by
  cases env; rfl

/-- The lazy value of `a`, read where it is bound, is the value of `a`. -/
theorem force_thunk (env : Env) (a : Expr) :
    (thunk env a).force env.ctx env.keepLazy = eval env a := by
  simp [thunk, Binding.force, env_at_self]

set_option hygiene false in
macro "sub_nc" : term => `(fun y hy => hb y (by simp [Expr.binders, hy]))

theorem thunk_push_fresh (env : Env) (y : String) (b : Binding) (a : Expr) (hy : y ∉ a.fv) :
    thunk (env.push y b) a = thunk env a := by
  unfold thunk; congr 1; funext c k
  exact eval_push_fresh a (env.at c k) y b hy

/-- Two binders in either order, when their names differ. -/
theorem lookupB_swap (x y : String) (bx by' : Binding) (l g : List (String × Binding)) (hxy : y ≠ x)
    (z : String) : lookupB ((x, bx) :: (y, by') :: l) g z = lookupB ((y, by') :: (x, bx) :: l) g z := by
  by_cases hzx : z = x
  · subst hzx; simp [lookupB, find?, hxy.symm]
  · by_cases hzy : z = y
    · subst hzy; simp [lookupB, find?, hzx]
    · simp [lookupB, find?, hzx, hzy]

/-- Under a binder `y`: a substitution inside, or the lazy name pushed outside, give the same
body evaluation, when `y` is not `x` and not a name of `a`. -/
theorem push_subst_swap (env : Env) (x y : String) (a p : Expr) (v : Binding) (hxy : y ≠ x)
    (hy : y ∉ a.fv) :
    eval ((env.push y v).push x (thunk (env.push y v) a)) p =
      eval ((env.push x (thunk env a)).push y v) p := by
  rw [thunk_push_fresh env y v a hy]
  exact eval_agree' p ((env.push y v).push x (thunk env a)) ((env.push x (thunk env a)).push y v)
    rfl rfl rfl rfl (fun z _ => lookupB_swap x y (thunk env a) v env.locals env.globals hxy z)

/-- Under a binder `x` itself: the outer lazy name is hidden. -/
theorem push_shadow (env : Env) (x : String) (b v : Binding) (p : Expr) :
    eval ((env.push x b).push x v) p = eval (env.push x v) p := by
  refine eval_agree' p ((env.push x b).push x v) (env.push x v) rfl rfl rfl rfl ?_
  intro z _
  by_cases hzx : z = x
  · subst hzx; simp [Env.push, lookupB, find?]
  · simp [Env.push, lookupB, find?, hzx]

/-- A lazy name is its expression put in its place (the meaning of `LET` and of an operator
argument), when no binder of `e` captures a name of `a`. -/
theorem eval_subst (x : String) (a : Expr) (e : Expr) : ∀ (env : Env),
    (∀ y ∈ e.binders, y ∉ a.fv) →
    eval env (substE x a e) = eval (env.push x (thunk env a)) e := by
  induction e with
  | lit v => intros; rfl
  | var y =>
    intro env _
    by_cases hyx : y = x
    · subst hyx
      simp [substE, eval, lookupVar, Env.push, find?, force_thunk]
    · simp only [substE, if_neg hyx]
      exact (eval_push_fresh (.var y) env x _ (by simp [Expr.fv]; exact fun h => hyx h.symm)).symm
  | prime y => intros; rfl
  | after e ih =>
    intro env hb
    simp only [substE, eval]
    cases hn : env.ctx.nxt with
    | none => simp [Env.push, hn]
    | some s =>
      simp only [Env.push, hn]
      exact ih { env with ctx := ⟨s, none⟩ } sub_nc
  | not e ih =>
    intro env hb; simp only [substE, eval]; rw [ih env sub_nc]
  | and b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | or b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | implies b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | ite c b d ihc ihb ihd =>
    intro env hb; simp only [substE, eval]; rw [ihc env sub_nc, ihb env sub_nc, ihd env sub_nc]
  | case g v r ihg ihv ihr =>
    intro env hb; simp only [substE, eval]; rw [ihg env sub_nc, ihv env sub_nc, ihr env sub_nc]
  | other v ih =>
    intro env hb; simp only [substE, eval]; exact ih env sub_nc
  | caseEnd => intros; rfl
  | assert c m ih =>
    intro env hb; simp only [substE, eval]; rw [ih env sub_nc]
  | eq b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc] <;> rfl
  | ne b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc] <;> rfl
  | lt b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | le b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | gt b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | ge b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | add b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | sub b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | div b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | mem b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc] <;> rfl
  | notMem b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc] <;> rfl
  | subseteq b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc] <;> rfl
  | setNil => intros; rfl
  | setCons b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | interval b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | cup b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc] <;> rfl
  | diff b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc] <;> rfl
  | powerset b ih =>
    intro env hb; simp only [substE, eval]; rw [ih env sub_nc]
  | intSet => intros; rfl
  | strSet => intros; rfl
  | boolSet => intros; rfl
  | recSetNil => intros; rfl
  | recSetCons f b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc] <;> rfl
  | fnSet b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | filter y s p ihs ihp =>
    intro env hb
    have hy : y ∉ a.fv := hb y (by simp [Expr.binders])
    simp only [substE, eval]
    rw [ihs env sub_nc]
    by_cases hyx : y = x
    · subst hyx
      simp only [if_pos rfl, ↓reduceIte]
      have : (fun v => asBool (eval ((env.push y (thunk env a)).push y (.val v)) p)) =
          (fun v => asBool (eval (env.push y (.val v)) p)) := by
        funext v; rw [push_shadow]
      rw [this] <;> rfl
    · simp only [if_neg hyx]
      have : (fun v => asBool (eval (env.push y (.val v)) (substE x a p))) =
          (fun v => asBool (eval ((env.push x (thunk env a)).push y (.val v)) p)) := by
        funext v; rw [ihp (env.push y (.val v)) sub_nc, push_subst_swap env x y a p _ hyx hy]
      rw [this] <;> rfl
  | all y s p ihs ihp =>
    intro env hb
    have hy : y ∉ a.fv := hb y (by simp [Expr.binders])
    simp only [substE, eval]
    rw [ihs env sub_nc]
    by_cases hyx : y = x
    · subst hyx
      simp only [if_pos rfl, ↓reduceIte]
      have : (fun v => asBool (eval ((env.push y (thunk env a)).push y (.val v)) p)) =
          (fun v => asBool (eval (env.push y (.val v)) p)) := by
        funext v; rw [push_shadow]
      rw [this] <;> rfl
    · simp only [if_neg hyx]
      have : (fun v => asBool (eval (env.push y (.val v)) (substE x a p))) =
          (fun v => asBool (eval ((env.push x (thunk env a)).push y (.val v)) p)) := by
        funext v; rw [ihp (env.push y (.val v)) sub_nc, push_subst_swap env x y a p _ hyx hy]
      rw [this] <;> rfl
  | ex y s p ihs ihp =>
    intro env hb
    have hy : y ∉ a.fv := hb y (by simp [Expr.binders])
    simp only [substE, eval]
    rw [ihs env sub_nc]
    by_cases hyx : y = x
    · subst hyx
      simp only [if_pos rfl, ↓reduceIte]
      have : (fun v => asBool (eval ((env.push y (thunk env a)).push y (.val v)) p)) =
          (fun v => asBool (eval (env.push y (.val v)) p)) := by
        funext v; rw [push_shadow]
      rw [this] <;> rfl
    · simp only [if_neg hyx]
      have : (fun v => asBool (eval (env.push y (.val v)) (substE x a p))) =
          (fun v => asBool (eval ((env.push x (thunk env a)).push y (.val v)) p)) := by
        funext v; rw [ihp (env.push y (.val v)) sub_nc, push_subst_swap env x y a p _ hyx hy]
      rw [this] <;> rfl
  | fnCons y s p ihs ihp =>
    intro env hb
    have hy : y ∉ a.fv := hb y (by simp [Expr.binders])
    simp only [substE, eval]
    rw [ihs env sub_nc]
    by_cases hyx : y = x
    · subst hyx
      simp only [if_pos rfl, ↓reduceIte]
      have : (fun v => (v, eval ((env.push y (thunk env a)).push y (.val v)) p)) =
          (fun v => (v, eval (env.push y (.val v)) p)) := by
        funext v; rw [push_shadow]
      rw [this] <;> rfl
    · simp only [if_neg hyx]
      have : (fun v => (v, eval (env.push y (.val v)) (substE x a p))) =
          (fun v => (v, eval ((env.push x (thunk env a)).push y (.val v)) p)) := by
        funext v; rw [ihp (env.push y (.val v)) sub_nc, push_subst_swap env x y a p _ hyx hy]
      rw [this] <;> rfl
  | recNil => intros; rfl
  | recCons f b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc] <;> rfl
  | tupNil => intros; rfl
  | tupCons b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc] <;> rfl
  | apply b c ihb ihc =>
    intro env hb; simp only [substE, eval]
    rw [ihb { env with keepLazy := true } sub_nc, ihc env sub_nc] <;> rfl
  | field r f ih =>
    intro env hb; simp only [substE, eval]; rw [ih env sub_nc] <;> rfl
  | domain f ih =>
    intro env hb; simp only [substE, eval]; rw [ih env sub_nc]
  | except f k v ihf ihk ihv =>
    intro env hb; simp only [substE, eval]; rw [ihf env sub_nc, ihk env sub_nc, ihv env sub_nc]
  | single b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | override b c ihb ihc =>
    intro env hb; simp only [substE, eval]; rw [ihb env sub_nc, ihc env sub_nc]
  | len s ih =>
    intro env hb; simp only [substE, eval]; rw [ih env sub_nc]
  | subseq s m n ihs ihm ihn =>
    intro env hb; simp only [substE, eval]; rw [ihs env sub_nc, ihm env sub_nc, ihn env sub_nc]
  | letIn y e b ihe ihb =>
    intro env hb'
    have hb := hb'
    have hy : y ∉ a.fv := hb y (by simp [Expr.binders])
    simp only [substE, eval]
    have he : thunk env (substE x a e) = thunk (env.push x (thunk env a)) e := by
      unfold thunk; congr 1; funext c k
      exact ihe (env.at c k) sub_nc
    change eval (env.push y (thunk env (substE x a e))) _ =
      eval ((env.push x (thunk env a)).push y (thunk (env.push x (thunk env a)) e)) b
    rw [he]
    by_cases hyx : y = x
    · subst hyx; simp only [if_pos rfl, ↓reduceIte]; rw [push_shadow]
    · simp only [if_neg hyx]
      rw [ihb _ sub_nc, push_subst_swap env x y a b _ hyx hy]
  | call f b ih =>
    intro env hb
    simp only [substE, eval]
    have : (Binding.lazy fun c k => eval (env.at c k) (substE x a b)) =
        (Binding.lazy fun c k => eval ((env.push x (thunk env a)).at c k) b) := by
      congr 1; funext c k; exact ih (env.at c k) sub_nc
    rw [this] <;> rfl
  | call2 f b c ihb ihc =>
    intro env hb
    simp only [substE, eval]
    have h1 : (Binding.lazy fun c' k => eval (env.at c' k) (substE x a b)) =
        (Binding.lazy fun c' k => eval ((env.push x (thunk env a)).at c' k) b) := by
      congr 1; funext c' k; exact ihb (env.at c' k) sub_nc
    have h2 : (Binding.lazy fun c' k => eval (env.at c' k) (substE x a c)) =
        (Binding.lazy fun c' k => eval ((env.push x (thunk env a)).at c' k) c) := by
      congr 1; funext c' k; exact ihc (env.at c' k) sub_nc
    rw [h1, h2] <;> rfl

end Emitter
