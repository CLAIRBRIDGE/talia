import Talia.Ref.Select
import Talia.Ref.Theorems
import Talia.Ref.Lookup

/-!
# The reference: state maps with a fixed key set

Language reference, "State maps":
`state x[K]: T` is one value of type `T` for each key of the fixed key set `K`; `x |-> e` in
`init` gives every key the value `e`; `x[k]` reads the value of the key `k` ("map lookup key is
absent" when `k` is no key); `x'[k] = e` in `next` writes it ("indexed update is outside the
fixed domain" when `k` is no key, `src/explore/updates.rs`).

THE FORM. The core of the reference has no map: `expandMaps` rewrites a project with maps into
one without, after the selection of the spec and the scenario (the key set may read a param
that the scenario binds). The reader keeps a map as the state `x`, a read `x[k]` as the call of
`x[]` on `k`, a keyed write `x'[k] = e` as the write `(x[], let "" = k in e)` and a fill as the
write `(x[], e)` (`[` is in no name, and no name is empty). The expansion
- puts one state `x[v]` (the kind and range of `x`) in place of the map, for each key `v` of the
  key set, which it evaluates once, with no state (`mem_expandStates`, M1);
- adds the fn `x[]`, whose body reads the state `x[v]` for the key `v` and else fails with
  "map lookup key is absent" (`readFn_eval`, M2);
- rewrites each `next` with keyed writes into one branch per key, whose guard is the key, and
  one branch that fails with "indexed update is outside the fixed domain" (`exec_rewriteNext`,
  M3);
- gives every key of a fill its value (`expandWrites_fill`, `mem_expandWrites`, M5);
- keeps every other part (`ExpandsFile`, `ExpandsProject`, M6), and checks that no other use of
  a map name is left.
`keysEval` evaluates the key sets; `expandMaps` checks and expands the selected project.
`checkClaim_sound` carries `Expands` and proves the trace is a path of the expanded project.
OPEN: M3 for a whole body, including continuations and called actions. `exec_rewriteNext`
proves the single-statement case; structural `Expands` does not close the whole-body obligation.

LIMITS (each is refused, class model): a map state in a project with an instance; a primed
read `x'[k]`; a key that is no name and no literal; a `next` whose keyed writes have two keys; a
fill outside `init`; a key set that is no finite set of integers or that reads a state; more
than 10000 keys; any use of a map name other than `x[k]`, `x'[k] = e` and `x |-> e` (the reader:
`x.size`, `k in x`, `x == y`, a whole write `x' = ..` reach no slot).
The rewrite of a `next` is exact up to the depth bound: it runs two levels deeper
(`exec_rewriteNext`).
A fault reached while checking the path gives an `error` answer from `--trace`.
`--certify` reports that the checker failed and exits 1; the fault is not a deadlock.
-/

namespace Talia.Ref

/-! ## The names -/

/-- The state of the key `v` of the map `x`. -/
def slotName (x : String) (v : Int) : String := x ++ "[" ++ toString v ++ "]"

/-- The fn that reads the map `x`, and the target of its keyed writes and fills in the reader. -/
def readFnName (x : String) : String := x ++ "[]"

/-- A name with no opening bracket, independently of how it was obtained. -/
def BracketFree (x : String) : Prop := '[' ∉ x.data

/-- Generated names cannot equal a bracket-free original declaration name.
This does not assert that every output of the reader is bracket-free. -/
theorem bracketFree_ne_slotName {name : String} (h : BracketFree name)
    (x : String) (v : Int) : name ≠ slotName x v := by
  intro he
  apply h
  rw [he]
  simp [slotName, String.data_append]

/-- The same separation holds for the generated map-read function. -/
theorem bracketFree_ne_readFnName {name : String} (h : BracketFree name)
    (x : String) : name ≠ readFnName x := by
  intro he
  apply h
  rw [he]
  simp [readFnName, String.data_append]

/-- The binder of the expansion: the empty name, which no term of the reader holds. -/
def keyBinder : String := ""

/-- The two errors of the language (semantics.md; `src/explore/updates.rs`). -/
def lookupAbsent : String := "map lookup key is absent"
def outsideDomain : String := "indexed update is outside the fixed domain"

/-- The state of a key is never the binder. -/
theorem slotName_ne_keyBinder (x : String) (v : Int) : slotName x v ≠ keyBinder := by
  intro h
  have h2 := congrArg String.length h
  have h1 : ("]" : String).length = 1 := rfl
  have h0 : keyBinder.length = 0 := rfl
  simp only [slotName, String.length_append, h1, h0] at h2
  omega

/-- A key as a term. -/
def atomTerm : Atom → Term
  | .int v => .int v
  | .name a => .ref [] a false

/-- A term that is a key, as the key. -/
def termAtom : Term → Option Atom
  | .int v => some (.int v)
  | .ref [] a false => some (.name a)
  | _ => none

/-! ## The read (M2) -/

/-- The body of the fn `x[]`: for its argument (the binder) the state of that key, and for a
key that the map does not have the error of the language. -/
def readBody (x : String) : List Int → Term
  | [] => .unreachable lookupAbsent
  | v :: vs =>
    .ite (.bin .eq (.ref [] keyBinder false) (.int v)) (.ref [] (slotName x v) false) (readBody x vs)

/-- The fn `x[]` of the map `x` with the keys `ks`. -/
def readFn (x : String) (ks : List Int) : FnDecl :=
  { name := readFnName x, params := [keyBinder], body := readBody x ks }

/-- The shape of `readBody`, as a check. -/
def isReadBody (x : String) : List Int → Term → Bool
  | [], .unreachable m => m == lookupAbsent
  | v :: vs, .ite (.bin .eq (.ref [] k false) (.int u)) (.ref [] y false) rest =>
    k == keyBinder && u == v && y == slotName x v && isReadBody x vs rest
  | _, _ => false

/-- The check of the shape is exact. -/
theorem isReadBody_eq (x : String) : ∀ (ks : List Int) (tm : Term),
    isReadBody x ks tm = true → tm = readBody x ks
  | [], tm, h => by
    cases tm <;> simp [isReadBody] at h
    subst h
    rfl
  | v :: vs, tm, h => by
    match tm, h with
    | .ite (.bin .eq (.ref [] k false) (.int u)) (.ref [] y false) rest, h =>
      simp only [isReadBody, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hk, hu⟩, hy⟩, hr⟩ := h
      subst hk hu hy
      rw [isReadBody_eq x vs rest hr]
      rfl

/-- A value as an integer. -/
theorem asInt_ok {w : Val} {v : Int} (h : asInt w = .ok v) : w = .int v := by
  cases w with
  | int k =>
    simp only [asInt, pure, Except.pure, Except.ok.injEq] at h
    rw [h]
  | bool _ => simp [asInt] at h
  | set _ => simp [asInt] at h

/-! ### One step of the evaluator and of `exec` -/

theorem ok_bind {α β : Type} (x : α) (f : α → Res β) : ((Except.ok x : Res α) >>= f) = f x := rfl
theorem err_bind {α β : Type} (e : String) (f : α → Res β) :
    ((Except.error e : Res α) >>= f) = Except.error e := rfl
theorem pure_ok {α : Type} (x : α) : (pure x : Res α) = Except.ok x := rfl

theorem eval_int1 (o : Order) (D : Decls) (m : Nat) (sc : Scope) (s t : St) (v : Int) :
    eval o D (m + 1) sc s t (.int v) = .ok (.int v) := rfl
theorem eval_bool1 (o : Order) (D : Decls) (m : Nat) (sc : Scope) (s t : St) (b : Bool) :
    eval o D (m + 1) sc s t (.bool b) = .ok (.bool b) := rfl
theorem eval_unreachable1 (o : Order) (D : Decls) (m : Nat) (sc : Scope) (s t : St) (msg : String) :
    eval o D (m + 1) sc s t (.unreachable msg) = .error (unreachableFault msg) := rfl
theorem eval_setNil1 (o : Order) (D : Decls) (m : Nat) (sc : Scope) (s t : St) :
    eval o D (m + 1) sc s t .setNil = .ok (.set []) := rfl
theorem eval_name1 (D : Decls) (m : Nat) (sc : Scope) (s t : St) (x : String) :
    eval .scopeFirst D (m + 1) sc s t (.ref [] x false) =
      match sc.lookup x with
      | some v => .ok v
      | none => D.read [] x false s t := rfl
theorem eval_ite1 (o : Order) (D : Decls) (m : Nat) (sc : Scope) (s t : St) (c a b : Term) :
    eval o D (m + 1) sc s t (.ite c a b) =
      ((eval o D m sc s t c >>= asBool) >>= fun x =>
        if x then eval o D m sc s t a else eval o D m sc s t b) := rfl
theorem eval_eq1 (o : Order) (D : Decls) (m : Nat) (sc : Scope) (s t : St) (a b : Term) :
    eval o D (m + 1) sc s t (.bin .eq a b) =
      (eval o D m sc s t a >>= fun x => eval o D m sc s t b >>= fun y => op2 .eq x y) := rfl
theorem eval_or1 (o : Order) (D : Decls) (m : Nat) (sc : Scope) (s t : St) (a b : Term) :
    eval o D (m + 1) sc s t (.bin .or a b) =
      ((eval o D m sc s t a >>= asBool) >>= fun x =>
        if x then pure (.bool true)
        else (eval o D m sc s t b >>= asBool) >>= fun y => pure (.bool y)) := rfl
theorem eval_setCons1 (o : Order) (D : Decls) (m : Nat) (sc : Scope) (s t : St) (e r : Term) :
    eval o D (m + 1) sc s t (.setCons e r) =
      ((eval o D m sc s t e >>= asInt) >>= fun v =>
        (eval o D m sc s t r >>= asSet) >>= fun rs => pure (.set (v :: rs))) := rfl
theorem op2_eq_int (a b : Int) : op2 .eq (.int a) (.int b) = .ok (.bool (a == b)) := rfl

/-- The lookup of the binder alone. -/
theorem lookup_key (v : Val) : ([(keyBinder, v)] : Scope).lookup keyBinder = some v := by
  simp [List.lookup]

/-- The lookup of the state of a key in the scope of the binder: none. -/
theorem lookup_slot (x : String) (u : Int) (v : Val) :
    ([(keyBinder, v)] : Scope).lookup (slotName x u) = none := by
  have h : (slotName x u == keyBinder) = false := by simp [slotName_ne_keyBinder]
  simp [List.lookup, h]

/-- A key term has the value of its key. -/
theorem eval_atomTerm {D : Decls} {sc : Scope} {s t : St} {a : Atom} {v : Int}
    (m : Nat) (h : atomInt .scopeFirst D sc s t a = .ok v) :
    eval .scopeFirst D (m + 1) sc s t (atomTerm a) = .ok (.int v) := by
  cases a with
  | int u =>
    simp only [atomInt, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  | name x =>
    rw [atomTerm, eval_name1]
    simp only [atomInt, bound] at h
    cases hb : sc.lookup x with
    | some w =>
      rw [hb] at h
      rw [asInt_ok h]
    | none =>
      rw [hb] at h
      cases hr : D.read [] x false s t with
      | error e =>
        rw [hr] at h
        cases h
      | ok w =>
        rw [hr, ok_bind] at h
        rw [asInt_ok h]

/-- THE BODY OF THE READ, for the key `v`: the state `x[v]` when `v` is a key, else the error
"map lookup key is absent". -/
theorem readBody_eval {D : Decls} {s t : St} (x : String) (v : Int) :
    ∀ (ks : List Int) (m : Nat), ks.length + 3 ≤ m →
      eval .scopeFirst D m [(keyBinder, .int v)] s t (readBody x ks) =
        if v ∈ ks then D.read [] (slotName x v) false s t
        else .error (unreachableFault lookupAbsent)
  | [], m, hm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hm; omega⟩
    rw [readBody, eval_unreachable1]
    simp
  | u :: us, m, hm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by simp at hm; omega⟩
    have ih := readBody_eval (D := D) (s := s) (t := t) x v us (k + 2) (by simp at hm; omega)
    rw [readBody, eval_ite1, eval_eq1, eval_name1, lookup_key, eval_int1, ok_bind, ok_bind,
      op2_eq_int, ok_bind]
    simp only [asBool, pure_ok, ok_bind]
    by_cases hvu : v = u
    · subst hvu
      simp only [beq_self_eq_true, ↓reduceIte, eval_name1, lookup_slot, List.mem_cons, true_or]
    · have hb : (v == u) = false := by simp [hvu]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp [hvu]

/-- M2, THE READ OF A MAP: the fn `x[]` on the key `v` reads the state `x[v]` when `v` is a key of
the map, and fails with "map lookup key is absent" otherwise (no default value). -/
theorem readFn_call (w : World) (n : Nat) (c : Ctx) (x : String) (ks : List Int) (v : Int)
    (s t : St) (hf : c.find (readFnName x) = .fn (readFn x ks)) (hk : ks.length + 3 ≤ termFuel) :
    callName w (n + 2) c [] (readFnName x) [v] s t =
      if v ∈ ks then readName w n c [] (slotName x v) false s t
      else .error (unreachableFault lookupAbsent) := by
  simp only [callName, descend, hf, readFn, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_left]
  rw [readBody_eval x v ks termFuel hk]
  rfl

/-- M2 IN EVERY PLACE WHERE A VALUE IS READ: a guard, a right side of `next`, a `derived`, a
property, an action constraint and `init` all read a term with `eval` and the declarations of
their context; the read `x[k]` (the call of `x[]` on the key `k`) whose key has the value `v` is
the state `x[v]`, or the error. -/
theorem readFn_eval (w : World) (n m : Nat) (c : Ctx) (o : Order) (sc : Scope) (s t : St)
    (x : String) (ks : List Int) (a : Atom) (v : Int)
    (hf : c.find (readFnName x) = .fn (readFn x ks)) (hk : ks.length + 3 ≤ termFuel)
    (ha : atomInt o (decls w (n + 3) c) sc s t a = .ok v) :
    eval o (decls w (n + 3) c) (m + 1) sc s t (.call [] (readFnName x) [a]) =
      if v ∈ ks then readName w n c [] (slotName x v) false s t
      else .error (unreachableFault lookupAbsent) := by
  simp only [eval, resolvePath, atomsInt, ha, pure, Except.pure, bind, Except.bind]
  exact readFn_call w n c x ks v s t hf hk

/-! ## The keyed writes (M3) -/

/-- The keys of the maps of a project. -/
abbrev MapKeys := List (String × List Int)

/-- A keyed write as the reader keeps it: the map, the key and the value. -/
def keyedOf (mk : MapKeys) : String × Term → Option (String × Atom × Term)
  | (n, .letE z k e) =>
    if z == keyBinder then
      match mk.find? (fun m => readFnName m.1 == n), termAtom k with
      | some m, some a => some (m.1, a, e)
      | _, _ => none
    else none
  | _ => none

/-- The writes of a `next` for the key `v`: each keyed write goes to the state `x[v]`. -/
def retarget (mk : MapKeys) (v : Int) (ws : List (String × Term)) : List (String × Term) :=
  ws.map (fun wr =>
    match keyedOf mk wr with
    | some (x, _, e) => (slotName x v, e)
    | none => wr)

/-- The set `{0}`: the domain of a branch that is taken. -/
def oneSet : Term := .setCons (.int 0) .setNil

/-- `k == v1 || k == v2 || ...`. -/
def keyIn (kt : Term) : List Int → Term
  | [] => .bool false
  | v :: vs => .bin .or (.bin .eq kt (.int v)) (keyIn kt vs)

/-- One branch of the rewrite: the writes of the key `v`, taken only when the key is `v`. -/
def keyBranch (mk : MapKeys) (a : Atom) (ws : List (String × Term)) (v : Int) : Stmt :=
  .chooseIn keyBinder (.ite (.bin .eq (atomTerm a) (.int v)) oneSet .setNil)
    [.next (retarget mk v ws)]

/-- The branch of a key that no map has: the error of the language. -/
def outsideBranch (a : Atom) (ks : List Int) : Stmt :=
  .chooseIn keyBinder (.ite (keyIn (atomTerm a) ks) .setNil oneSet)
    [.letS keyBinder (.unreachable outsideDomain)]

/-- THE REWRITE OF A `next` WITH KEYED WRITES on the key `a`, for the keys `ks`. -/
def rewriteNext (mk : MapKeys) (a : Atom) (ks : List Int) (ws : List (String × Term)) : Stmt :=
  .choose (ks.map (keyBranch mk a ws) ++ [outsideBranch a ks])

/-- The keys that every map of `xs` has, in the order of the first. -/
def commonKeys (mk : MapKeys) : List String → List Int
  | [] => []
  | x :: xs =>
    ((mk.lookup x).getD []).filter (fun v => xs.all (fun y => ((mk.lookup y).getD []).contains v))

mutual
/-- The rewrite of a statement: each `next` with keyed writes. -/
def rewriteStmt (mk : MapKeys) : Stmt → Res Stmt
  | .next ws =>
    match ws.filterMap (keyedOf mk) with
    | [] => pure (.next ws)
    | (x, a, e) :: kw =>
      if !((x, a, e) :: kw).all (fun k => k.2.1 == a) then
        throw "refused: a next block whose keyed writes have two keys"
      else if (retarget mk 0 ws).any (fun wr => wr.2.mentions keyBinder) then
        throw "refused: a write that names the binder of the expansion"
      else pure (rewriteNext mk a (commonKeys mk (((x, a, e) :: kw).map (·.1))) ws)
  | .choose alts => do pure (.choose (← rewriteStmts mk alts))
  | .chooseIn x d body => do pure (.chooseIn x d (← rewriteStmts mk body))
  | st => pure st

/-- The rewrite of a list of statements. -/
def rewriteStmts (mk : MapKeys) : List Stmt → Res (List Stmt)
  | [] => pure []
  | st :: rest => do pure ((← rewriteStmt mk st) :: (← rewriteStmts mk rest))
end

/-- A list of statements that ends now. -/
theorem exec_nil (w : World) (n : Nat) (c : Ctx) (sc : Scope) (s : St) (p : Part) :
    exec w (n + 1) c sc [] s p = pure [p] := by
  simp [exec]

/-- Each element as a list of one, flattened: the list. -/
theorem mapM_single {l : List Part} {f : Part → Res (List Part)} (hf : ∀ q, f q = pure [q]) :
    (do let rs ← l.mapM f; pure rs.flatten : Res (List Part)) = pure l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.mapM_cons, hf] at ih ⊢
    cases h : l.mapM f with
    | error e =>
      rw [h] at ih
      cases ih
    | ok rs =>
      rw [h] at ih
      simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at ih ⊢
      simp [ih]

/-- The rename by the identity is the identity. -/
theorem Term.rename_id : ∀ tm : Term, tm.rename id = tm := by
  have hfix : ∀ z, fix id z = id := by
    intro z
    funext w
    simp only [fix, id]
    split <;> simp_all
  have hseg : Seg.rename id = id := by
    funext sg
    rcases sg with ⟨nm, _ | a⟩
    · rfl
    · cases a <;> rfl
  have hatom : Atom.rename id = id := by
    funext a
    cases a <;> rfl
  intro tm
  induction tm with
  | ref path x primed =>
    simp only [Term.rename, hseg, List.map_id]
    split <;> rfl
  | call path x args => simp [Term.rename, hseg, hatom]
  | enabled path x args => simp [Term.rename, hseg, hatom]
  | un op a ih => simp [Term.rename, ih]
  | bin op a b iha ihb => simp [Term.rename, iha, ihb]
  | ite c a b ihc iha ihb => simp [Term.rename, ihc, iha, ihb]
  | letE x v b ihv ihb => simp [Term.rename, ihv, hfix, ihb]
  | range lo hi ihl ihh => simp [Term.rename, ihl, ihh]
  | setCons e r ihe ihr => simp [Term.rename, ihe, ihr]
  | quant all x dom body ihd ihb => simp [Term.rename, ihd, hfix, ihb]
  | int v => rfl
  | bool b => rfl
  | setNil => rfl
  | refuse r => rfl
  | unreachable r => rfl

/-- A binder that a term does not mention changes no value of it. -/
theorem eval_fresh (D : Decls) (n : Nat) (sc : Scope) (s t : St) (z : String) (v : Val)
    (tm : Term) (h : tm.mentions z = false) :
    eval .scopeFirst D n ((z, v) :: sc) s t tm = eval .scopeFirst D n sc s t tm := by
  have := eval_rename D s t n id sc ((z, v) :: sc) tm
    (fun w hw => by
      have hwz : w ≠ z := by
        intro hwz
        rw [hwz, h] at hw
        cases hw
      exact lookup_cons_of_ne sc v hwz)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ hne => hne)
  rwa [Term.rename_id] at this

/-- `mapM` of two functions that agree on the list. -/
theorem mapM_congr' {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f g : α → m β} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      mapM_congr' l (fun b hb => h b (by simp [hb]))]

/-- The end of a list of statements does not read the scope. -/
theorem exec_nil_any (w : World) (n : Nat) (c : Ctx) (sc sc' : Scope) (s : St) (q : Part) :
    exec w n c sc [] s q = exec w n c sc' [] s q := by
  cases n <;> rfl

/-- A `next` whose terms do not mention a binder runs as without it. -/
theorem exec_next_fresh (w : World) (n : Nat) (c : Ctx) (sc : Scope) (s : St) (p : Part)
    (z : String) (v : Val) (ws : List (String × Term))
    (h : ∀ wr ∈ ws, wr.2.mentions z = false) :
    exec w (n + 1) c ((z, v) :: sc) [.next ws] s p = exec w (n + 1) c sc [.next ws] s p := by
  by_cases ha : p.alive = true
  · simp only [exec, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1
    · apply mapM_congr'
      intro wr hwr
      dsimp only
      rw [eval_fresh _ _ _ _ _ _ _ _ (h wr hwr)]
    · funext vals
      exact exec_nil_any w n c _ _ s _
  · simp [exec, ha]

/-- The value of `keyIn` on a key `v`: whether `v` is one of the keys. -/
theorem keyIn_eval {D : Decls} {sc : Scope} {s t : St} {a : Atom} {v : Int}
    (ha : atomInt .scopeFirst D sc s t a = .ok v) :
    ∀ (ks : List Int) (m : Nat), ks.length + 3 ≤ m →
      eval .scopeFirst D m sc s t (keyIn (atomTerm a) ks) = .ok (.bool (decide (v ∈ ks)))
  | [], m, hm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hm; omega⟩
    simp [keyIn, eval]
    rfl
  | u :: us, m, hm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by simp at hm; omega⟩
    have ih := keyIn_eval ha us (k + 2) (by simp at hm; omega)
    rw [keyIn, eval_or1, eval_eq1, eval_atomTerm k ha, eval_int1, ok_bind, ok_bind, op2_eq_int,
      ok_bind]
    simp only [asBool, pure_ok, ok_bind]
    by_cases hvu : v = u
    · subst hvu
      simp
    · have hb : (v == u) = false := by simp [hvu]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp only [ok_bind, asBool, pure_ok]
      simp [hvu]

/-- A `chooseIn` as the only statement: its paths are the paths of its body for each value. -/
theorem exec_chooseIn_one (w : World) (n : Nat) (c : Ctx) (sc : Scope) (x : String) (dom : Term)
    (body : List Stmt) (s : St) (p : Part) (hp : p.alive = true) :
    exec w (n + 2) c sc [.chooseIn x dom body] s p =
      (do
        let vs ← eval .scopeFirst (decls w (n + 1) c) termFuel sc s s dom >>= asSet
        let pss ← vs.mapM (fun v => exec w (n + 1) c ((x, .int v) :: sc) body s p)
        pure pss.flatten) := by
  simp only [exec, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext vs
  congr 1
  funext pss
  exact mapM_single (fun q => rfl)

/-- A `let` of an `unreachable`: the fault. -/
theorem exec_letS_unreachable (w : World) (n : Nat) (c : Ctx) (sc : Scope) (s : St) (p : Part)
    (x msg : String) (hp : p.alive = true) :
    exec w (n + 1) c sc [.letS x (.unreachable msg)] s p = .error (unreachableFault msg) := by
  obtain ⟨k, hk⟩ : ∃ k, termFuel = k + 1 := ⟨termFuel - 1, by unfold termFuel; omega⟩
  simp only [exec, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hk, eval_unreachable1]
  rfl

/-- The set `{0}`, evaluated. -/
theorem eval_oneSet (o : Order) (D : Decls) (m : Nat) (sc : Scope) (s t : St) :
    eval o D (m + 3) sc s t oneSet = .ok (.set [0]) := rfl

/-- The branch of one key, on the key `v`. -/
theorem exec_keyBranch (w : World) (n : Nat) (c : Ctx) (sc : Scope) (s : St) (p : Part)
    (mk : MapKeys) (a : Atom) (ws : List (String × Term)) (v u : Int) (hp : p.alive = true)
    (ha : atomInt .scopeFirst (decls w (n + 1) c) sc s s a = .ok v)
    (hf : ∀ wr ∈ retarget mk u ws, wr.2.mentions keyBinder = false) :
    exec w (n + 2) c sc [keyBranch mk a ws u] s p =
      if v = u then exec w (n + 1) c sc [.next (retarget mk u ws)] s p else pure [] := by
  obtain ⟨k, hk'⟩ : ∃ k, termFuel = k + 4 := ⟨termFuel - 4, by unfold termFuel; omega⟩
  rw [keyBranch, exec_chooseIn_one w n c sc _ _ _ s p hp, hk', eval_ite1, eval_eq1,
    eval_atomTerm (k + 1) ha, eval_int1, ok_bind, ok_bind, op2_eq_int, ok_bind]
  simp only [asBool, pure_ok, ok_bind]
  by_cases hvu : v = u
  · subst hvu
    rw [if_pos rfl]
    simp only [beq_self_eq_true, ↓reduceIte, eval_oneSet, ok_bind, asSet, pure_ok, List.mapM_cons,
      List.mapM_nil]
    rw [exec_next_fresh w n c sc s p keyBinder (.int 0) _ hf]
    cases hx : exec w (n + 1) c sc [.next (retarget mk v ws)] s p with
    | error e => rfl
    | ok l =>
      simp only [ok_bind, List.flatten_cons, List.flatten_nil, List.append_nil]
  · have hb : (v == u) = false := by simp [hvu]
    rw [if_neg hvu]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, eval_setNil1, asSet, pure_ok, ok_bind,
      List.mapM_nil, List.flatten_nil]
    try rfl

/-- The branch of a key that no map has, on the key `v`. -/
theorem exec_outsideBranch (w : World) (n : Nat) (c : Ctx) (sc : Scope) (s : St) (p : Part)
    (a : Atom) (ks : List Int) (v : Int) (hp : p.alive = true) (hk : ks.length + 5 ≤ termFuel)
    (ha : atomInt .scopeFirst (decls w (n + 1) c) sc s s a = .ok v) :
    exec w (n + 2) c sc [outsideBranch a ks] s p =
      if v ∈ ks then pure [] else .error (unreachableFault outsideDomain) := by
  obtain ⟨k, hk'⟩ : ∃ k, termFuel = k + 4 := ⟨termFuel - 4, by unfold termFuel; omega⟩
  rw [outsideBranch, exec_chooseIn_one w n c sc _ _ _ s p hp, hk', eval_ite1,
    keyIn_eval ha ks (k + 3) (by omega), ok_bind]
  simp only [asBool, pure_ok, ok_bind]
  by_cases hv : v ∈ ks
  · rw [if_pos hv]
    simp only [hv, decide_true, ↓reduceIte, eval_setNil1, asSet, pure_ok, ok_bind, List.mapM_nil,
      List.flatten_nil]
    try rfl
  · rw [if_neg hv]
    simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, eval_oneSet, asSet, pure_ok,
      ok_bind, List.mapM_cons, exec_letS_unreachable w n c _ s p keyBinder outsideDomain hp]
    rfl

/-- A `choose` as the only statement: its paths are the paths of its branches. -/
theorem exec_choose_one (w : World) (n : Nat) (c : Ctx) (sc : Scope) (alts : List Stmt) (s : St)
    (p : Part) (hp : p.alive = true) :
    exec w (n + 2) c sc [.choose alts] s p =
      (do
        let pss ← alts.mapM (fun alt => exec w (n + 1) c sc [alt] s p)
        pure pss.flatten) := by
  simp only [exec, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext pss
  exact mapM_single (fun q => rfl)

/-- The paths of a list of branches, one branch first. -/
theorem flat_cons (F : Stmt → Res (List Part)) (x : Stmt) (xs : List Stmt) :
    (do let pss ← (x :: xs).mapM F; pure pss.flatten : Res (List Part)) =
      (do
        let a ← F x
        let b ← (do let pss ← xs.mapM F; pure pss.flatten)
        pure (a ++ b)) := by
  rw [List.mapM_cons]
  cases F x <;> cases xs.mapM F <;> rfl

/-- A branch with no path adds nothing. -/
theorem nil_bind_append (X : Res (List Part)) :
    (do let a ← (pure [] : Res (List Part)); let b ← X; pure (a ++ b)) = X := by
  cases X <;> rfl

/-- Nothing after a branch adds nothing. -/
theorem bind_append_nil (X : Res (List Part)) :
    (do let a ← X; let b ← (pure [] : Res (List Part)); pure (a ++ b)) = X := by
  cases X with
  | error e => rfl
  | ok l => exact congrArg Except.ok (List.append_nil l)

/-- The branches of the keys: the branch of the key `v` gives `R`, every other branch nothing. -/
theorem alts_keys (F : Stmt → Res (List Part)) (kb : Int → Stmt) (R : Res (List Part)) (v : Int)
    (tail : List Stmt) :
    ∀ (ks : List Int), ks.Nodup → (∀ u ∈ ks, F (kb u) = if v = u then R else pure []) →
      (do let pss ← (ks.map kb ++ tail).mapM F; pure pss.flatten : Res (List Part)) =
        if v ∈ ks then
          (do let a ← R; let b ← (do let pss ← tail.mapM F; pure pss.flatten); pure (a ++ b))
        else (do let pss ← tail.mapM F; pure pss.flatten)
  | [], _, _ => by
    rw [List.map_nil, List.nil_append, if_neg (by simp)]
  | u :: us, hnd, hF => by
    have hnd' := List.nodup_cons.1 hnd
    have ih := alts_keys F kb R v tail us hnd'.2 (fun u' hu' => hF u' (by simp [hu']))
    rw [List.map_cons, List.cons_append, flat_cons, hF u (by simp), ih]
    by_cases hvu : v = u
    · subst hvu
      rw [if_pos rfl, if_neg hnd'.1, if_pos (by simp)]
    · rw [if_neg hvu, nil_bind_append]
      by_cases hc : v ∈ us
      · rw [if_pos hc, if_pos (by simp [hc])]
      · rw [if_neg hc, if_neg (by simp [hvu, hc])]

/-- M3, THE REWRITE OF A `next` WITH KEYED WRITES (C3): in every scope and state in which the key
has the value `v`, the rewrite has exactly the paths of the `next` whose keyed writes go to the
state `x[v]` of the key (the same outs, events and faults: the branches of the other keys
evaluate nothing), when `v` is a key; else the error of the language, "indexed update is
outside the fixed domain". It runs two levels deeper. -/
theorem exec_rewriteNext (w : World) (n : Nat) (c : Ctx) (sc : Scope) (s : St) (p : Part)
    (mk : MapKeys) (a : Atom) (ks : List Int) (ws : List (String × Term)) (v : Int)
    (hp : p.alive = true) (hnd : ks.Nodup) (hk : ks.length + 5 ≤ termFuel)
    (ha : atomInt .scopeFirst (decls w (n + 1) c) sc s s a = .ok v)
    (hf : ∀ u ∈ ks, ∀ wr ∈ retarget mk u ws, wr.2.mentions keyBinder = false) :
    exec w (n + 3) c sc [rewriteNext mk a ks ws] s p =
      if v ∈ ks then exec w (n + 1) c sc [.next (retarget mk v ws)] s p
      else .error (unreachableFault outsideDomain) := by
  have hF : ∀ u ∈ ks, exec w (n + 2) c sc [keyBranch mk a ws u] s p =
      if v = u then exec w (n + 1) c sc [.next (retarget mk v ws)] s p else pure [] := by
    intro u hu
    rw [exec_keyBranch w n c sc s p mk a ws v u hp ha (hf u hu)]
    by_cases h : v = u
    · subst h
      rfl
    · rw [if_neg h, if_neg h]
  rw [rewriteNext, exec_choose_one w (n + 1) c sc _ s p hp,
    alts_keys (fun alt => exec w (n + 2) c sc [alt] s p) (keyBranch mk a ws)
      (exec w (n + 1) c sc [.next (retarget mk v ws)] s p) v [outsideBranch a ks] ks hnd hF,
    flat_cons, exec_outsideBranch w n c sc s p a ks v hp hk ha]
  by_cases hv : v ∈ ks
  · rw [if_pos hv, if_pos hv, if_pos hv, List.mapM_nil]
    show (do
        let a ← exec w (n + 1) c sc [.next (retarget mk v ws)] s p
        let b ← (pure [] : Res (List Part))
        pure (a ++ b)) = _
    exact bind_append_nil _
  · rw [if_neg hv, if_neg hv, if_neg hv]
    rfl

/-- M4, TWO WRITES TO ONE KEY IN ONE STEP: the keyed writes of one key go to one state `x[v]`
(`retarget`), and two writes to one state in one step are the fault of the reference, as for
any state. -/
theorem applyLoop_twice (lay : Layout) (t : St) (done : List Nat) (ip : IPath) (y : String)
    (a b : Int) (rest : List (IPath × String × Int)) (i : Nat)
    (hi : lay.findIdx? (· == (ip, y)) = some i) (hd : done.contains i = false) (hs : i < t.size) :
    applyLoop lay ((ip, y, a) :: (ip, y, b) :: rest) t done =
      .error s!"fault: two writes to {fullName ip y} in one step" := by
  have hs' : ¬ i ≥ t.size := Nat.not_le.mpr hs
  simp only [applyLoop, hi, hd, Bool.false_eq_true, ↓reduceIte, hs', List.contains_cons,
    beq_self_eq_true, Bool.true_or]
  rfl

/-! ## The states (M1) and the fills (M5) -/

/-- The states of a project after the expansion: a map `x` with the keys `ks` is one state
`x[v]` for each key `v`, with the kind and range of `x`; every other state stays. -/
def expandStates (mk : MapKeys) (sts : List StateDecl) : List StateDecl :=
  sts.flatMap (fun d =>
    match mk.lookup d.name with
    | some ks => ks.map (fun v => { d with name := slotName d.name v })
    | none => [d])

/-- M1, THE SLOTS: a state of the expansion is a state of the project that is no map, or the
state `x[v]` of a key `v` of a map `x` (the kind and range of `x`). -/
theorem mem_expandStates (mk : MapKeys) (sts : List StateDecl) (d' : StateDecl) :
    d' ∈ expandStates mk sts ↔
      (d' ∈ sts ∧ mk.lookup d'.name = none) ∨
      ∃ d ∈ sts, ∃ ks, mk.lookup d.name = some ks ∧ ∃ v ∈ ks,
        d' = { d with name := slotName d.name v } := by
  simp only [expandStates, List.mem_flatMap]
  constructor
  · rintro ⟨d, hd, hm⟩
    cases hk : mk.lookup d.name with
    | none =>
      rw [hk] at hm
      simp only [List.mem_singleton] at hm
      subst hm
      exact Or.inl ⟨hd, hk⟩
    | some ks =>
      rw [hk] at hm
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
      exact Or.inr ⟨d, hd, ks, hk, v, hv, rfl⟩
  · rintro (⟨hd, hk⟩ | ⟨d, hd, ks, hk, v, hv, rfl⟩)
    · exact ⟨d', hd, by rw [hk]; exact List.mem_singleton_self d'⟩
    · exact ⟨d, hd, by rw [hk]; exact List.mem_map_of_mem hv⟩

/-- A fill as the reader keeps it, the write `(x[], e)` of a map `x` with no key: the map,
its keys and the value. -/
def fillOf (mk : MapKeys) : String × Term → Option (String × List Int × Term)
  | (n, e) =>
    match keyedOf mk (n, e) with
    | some _ => none
    | none =>
      match mk.find? (fun m => readFnName m.1 == n) with
      | some m => some (m.1, m.2, e)
      | none => none

/-- The writes of `init` after the expansion: a fill of the map `x` is one write of its value
to each state `x[v]`; every other write stays. -/
def expandWrites (mk : MapKeys) (ws : List (String × Term)) : List (String × Term) :=
  ws.flatMap (fun wr =>
    match fillOf mk wr with
    | some (x, ks, e) => ks.map (fun v => (slotName x v, e))
    | none => [wr])

/-- M5, THE FILL: a fill of the map `x` gives each key `v` of `x` the term of the fill; no key
is missed. -/
theorem expandWrites_fill (mk : MapKeys) (ws : List (String × Term)) (wr : String × Term)
    (x : String) (ks : List Int) (e : Term) (hw : wr ∈ ws) (hf : fillOf mk wr = some (x, ks, e))
    (v : Int) (hv : v ∈ ks) : (slotName x v, e) ∈ expandWrites mk ws := by
  simp only [expandWrites, List.mem_flatMap]
  exact ⟨wr, hw, by rw [hf]; exact List.mem_map_of_mem hv⟩

/-- M5, NOTHING ELSE: each write of the expansion is a write of `init` that is no fill, or the
value of a fill for one key of its map. -/
theorem mem_expandWrites (mk : MapKeys) (ws : List (String × Term)) (wr' : String × Term) :
    wr' ∈ expandWrites mk ws ↔
      (wr' ∈ ws ∧ fillOf mk wr' = none) ∨
      ∃ wr ∈ ws, ∃ x ks e, fillOf mk wr = some (x, ks, e) ∧ ∃ v ∈ ks, wr' = (slotName x v, e) := by
  simp only [expandWrites, List.mem_flatMap]
  constructor
  · rintro ⟨wr, hw, hm⟩
    cases hk : fillOf mk wr with
    | none =>
      rw [hk] at hm
      simp only [List.mem_singleton] at hm
      subst hm
      exact Or.inl ⟨hw, hk⟩
    | some f =>
      obtain ⟨x, ks, e⟩ := f
      rw [hk] at hm
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
      exact Or.inr ⟨wr, hw, x, ks, e, hk, v, hv, rfl⟩
  · rintro (⟨hw, hk⟩ | ⟨wr, hw, x, ks, e, hk, v, hv, rfl⟩)
    · exact ⟨wr', hw, by rw [hk]; exact List.mem_singleton_self wr'⟩
    · exact ⟨wr, hw, by rw [hk]; exact List.mem_map_of_mem hv⟩

/-! ## One file (part of C1) -/

/-- A statement of `init`: a `next` with its fills expanded (M5). A fill in any other place stays
and is refused by the check of the expansion (no other use of a map name). -/
def fillStmt (mk : MapKeys) : Stmt → Stmt
  | .next ws => .next (expandWrites mk ws)
  | st => st

/-- An action after the expansion: its name and its params (the labels and `fair` read them),
with the rewrite of its body (M3). -/
def expandAction (mk : MapKeys) (a : Action) : Res Action := do
  let body ← rewriteStmts mk a.body
  pure { a with body := body }

/-- The read fns of the maps `xs` (M2). -/
def readFns (mk : MapKeys) (xs : List String) : List FnDecl :=
  xs.filterMap (fun x => (mk.lookup x).map (readFn x))

/-- THE EXPANSION OF ONE FILE, for the keys `mk` of the maps of the project. -/
def expandFile (mk : MapKeys) (f : File) : Res File := do
  let acts ← f.actions.mapM (expandAction mk)
  let step ← match f.step with
    | some st => do
      let st' ← rewriteStmts mk st
      pure (some st')
    | none => pure none
  pure { f with
    states := expandStates mk f.states
    init := f.init.map (List.map (fillStmt mk))
    actions := acts
    step := step
    fns := f.fns ++ readFns mk (f.maps.map (·.1))
    maps := [] }

/-- WHAT THE EXPANSION OF A FILE MEANS: the states of M1, the fills of M5 in `init`, each action
with its name and params and the rewrite of its body (M3), the step block rewritten, the read fn
of each map of the file added (M2), no map left, and every other part kept (M6). -/
def ExpandsFile (mk : MapKeys) (f g : File) : Prop :=
  g.name = f.name ∧ g.uses = f.uses ∧ g.consts = f.consts ∧ g.params = f.params ∧
  g.states = expandStates mk f.states ∧ g.init = f.init.map (List.map (fillStmt mk)) ∧
  g.actions.map (·.name) = f.actions.map (·.name) ∧
  g.actions.map (·.params) = f.actions.map (·.params) ∧
  (∀ b ∈ g.actions, ∃ a ∈ f.actions, b.name = a.name ∧ b.params = a.params ∧
    rewriteStmts mk a.body = .ok b.body) ∧
  g.fns = f.fns ++ readFns mk (f.maps.map (·.1)) ∧ g.deriveds = f.deriveds ∧ g.props = f.props ∧
  g.insts = f.insts ∧
  ((f.step = none ∧ g.step = none) ∨
    ∃ st st', f.step = some st ∧ g.step = some st' ∧ rewriteStmts mk st = .ok st') ∧
  g.fairs = f.fairs ∧ g.constraints = f.constraints ∧ g.allowDeadlock = f.allowDeadlock ∧
  g.specs = f.specs ∧ g.unread = f.unread ∧ g.refusals = f.refusals ∧
  g.specDecls = f.specDecls ∧ g.scenarios = f.scenarios ∧ g.enums = f.enums ∧ g.envs = f.envs ∧
  g.maps = []

/-- The results of `mapM` in order: a field that each result keeps from its entry. -/
theorem mapM_map_eq {α β γ : Type} (f : α → Res β) (φ : β → γ) (φ' : α → γ)
    (hφ : ∀ a b, f a = .ok b → φ b = φ' a) :
    ∀ (l : List α) (l' : List β), l.mapM f = .ok l' → l'.map φ = l.map φ'
  | [], l', h => by
    simp only [List.mapM_nil] at h
    cases h
    rfl
  | a :: l, l', h => by
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | error e =>
      rw [hfa] at h
      cases h
    | ok b =>
      cases hl : l.mapM f with
      | error e =>
        rw [hfa, hl] at h
        cases h
      | ok bs =>
        rw [hfa, hl] at h
        cases h
        rw [List.map_cons, List.map_cons, hφ a b hfa, mapM_map_eq f φ φ' hφ l bs hl]

/-- An action after its expansion keeps its name and params and has the rewrite of its body. -/
theorem expandAction_ok {mk : MapKeys} {a b : Action} (h : expandAction mk a = .ok b) :
    b.name = a.name ∧ b.params = a.params ∧ rewriteStmts mk a.body = .ok b.body := by
  unfold expandAction at h
  cases hr : rewriteStmts mk a.body with
  | error e =>
    rw [hr] at h
    cases h
  | ok body =>
    rw [hr] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩

/-- THE EXPANSION OF A FILE MEANS `ExpandsFile`. -/
theorem expandFile_ok {mk : MapKeys} {f g : File} (h : expandFile mk f = .ok g) :
    ExpandsFile mk f g := by
  unfold expandFile at h
  cases ha : f.actions.mapM (expandAction mk) with
  | error e =>
    rw [ha] at h
    cases h
  | ok acts =>
    rw [ha, ok_bind] at h
    have hn := mapM_map_eq (expandAction mk) (·.name) (·.name)
      (fun _ _ hb => (expandAction_ok hb).1) f.actions acts ha
    have hpa := mapM_map_eq (expandAction mk) (·.params) (·.params)
      (fun _ _ hb => (expandAction_ok hb).2.1) f.actions acts ha
    have hb : ∀ b ∈ acts, ∃ a ∈ f.actions, b.name = a.name ∧ b.params = a.params ∧
        rewriteStmts mk a.body = .ok b.body := by
      intro b hbm
      obtain ⟨a, ham, hab⟩ := mapM_mem (expandAction mk) f.actions acts ha b hbm
      exact ⟨a, ham, expandAction_ok hab⟩
    cases hs : f.step with
    | none =>
      rw [hs] at h
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hn, hpa, hb, rfl, rfl, rfl, rfl, Or.inl ⟨hs, rfl⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some st =>
      rw [hs] at h
      dsimp only at h
      cases hr : rewriteStmts mk st with
      | error e =>
        rw [hr] at h
        cases h
      | ok st' =>
        rw [hr] at h
        cases h
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hn, hpa, hb, rfl, rfl, rfl, rfl,
          Or.inr ⟨st, st', hs, rfl, hr⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The project (part of C1; the keys `mk` are given here) -/

/-- THE EXPANSION OF A PROJECT for the keys `mk`: each file expanded, the entry kept. -/
def expandProject (mk : MapKeys) (q : Project) : Res Project := do
  let fs ← q.files.mapM (expandFile mk)
  pure { q with files := fs }

/-- WHAT THE EXPANSION OF A PROJECT MEANS: the same entry, the same files in the same order, and
each file of `q'` the expansion of its file of `q`. -/
def ExpandsProject (mk : MapKeys) (q q' : Project) : Prop :=
  q'.entry = q.entry ∧ q'.files.map (·.name) = q.files.map (·.name) ∧
    ∀ g ∈ q'.files, ∃ f ∈ q.files, ExpandsFile mk f g

/-- THE EXPANSION OF A PROJECT MEANS `ExpandsProject`. -/
theorem expandProject_ok {mk : MapKeys} {q q' : Project} (h : expandProject mk q = .ok q') :
    ExpandsProject mk q q' := by
  unfold expandProject at h
  cases hf : q.files.mapM (expandFile mk) with
  | error e =>
    rw [hf] at h
    cases h
  | ok fs =>
    rw [hf] at h
    cases h
    refine ⟨rfl, mapM_map_eq (expandFile mk) (·.name) (·.name)
      (fun _ _ hg => (expandFile_ok hg).1) q.files fs hf, ?_⟩
    intro g hg
    obtain ⟨f, hfm, hfg⟩ := mapM_mem (expandFile mk) q.files fs hf g hg
    exact ⟨f, hfm, expandFile_ok hfg⟩

/-! ## The key sets (C2d) and the expansion of a project -/

/-- At most this many keys in one map. -/
def maxKeys : Nat := 10000

/-- THE KEY SET OF A MAP (C2d): its term `K`, evaluated ONCE, after the selection (a param of
the template is a const there, with the term of the scenario), in the context of the entry,
with NO STATE: the layout is empty, so a read of a state is a refusal ("... is no state"). The
value is a finite set of integers with no key twice and at most `maxKeys` keys; anything else
is refused or a fault. -/
def keysEval (q : Project) (K : Term) : Res (List Int) :=
  match eval .scopeFirst (decls { proj := q, lay := [] } deepFuel (entryCtx q)) termFuel [] #[] #[]
      K >>= asSet with
  | .error e => .error e
  | .ok ks =>
    if ks.Nodup then
      if ks.length ≤ maxKeys then .ok ks
      else .error s!"refused: a state map with more than {maxKeys} keys"
    else .error "refused: a key set that holds a key twice"

/-- What `keysEval` gives: the set that `K` evaluates to, with no key twice. -/
theorem keysEval_ok {q : Project} {K : Term} {ks : List Int} (h : keysEval q K = .ok ks) :
    (eval .scopeFirst (decls { proj := q, lay := [] } deepFuel (entryCtx q)) termFuel [] #[] #[]
      K >>= asSet) = .ok ks ∧ ks.Nodup ∧ ks.length ≤ maxKeys := by
  unfold keysEval at h
  split at h
  · cases h
  · rename_i ks' hks
    split at h
    · rename_i hn
      split at h
      · rename_i hl
        cases h
        exact ⟨hks, hn, hl⟩
      · cases h
    · cases h

/-- Each map of a project, with its key set as written. -/
def mapDecls (q : Project) : List (String × Term) := q.files.flatMap (·.maps)

/-- The keys of one map. -/
def mapKeyOf (q : Project) (m : String × Term) : Res (String × List Int) :=
  match keysEval q m.2 with
  | .error e => .error e
  | .ok ks => .ok (m.1, ks)

theorem mapKeyOf_ok {q : Project} {m : String × Term} {b : String × List Int}
    (h : mapKeyOf q m = .ok b) : b.1 = m.1 ∧ keysEval q m.2 = .ok b.2 := by
  unfold mapKeyOf at h
  split at h
  · cases h
  · rename_i ks hks
    cases h
    exact ⟨rfl, hks⟩

/-- An argument or index names the map. -/
def Atom.usesMapName (x : String) : Atom → Bool
  | .name y => y == x
  | .int _ => false

/-- A path names the map as a segment or as an index argument. -/
def pathUsesMapName (x : String) (path : Path) : Bool :=
  path.any (fun seg => seg.name == x || (seg.index.map (Atom.usesMapName x)).getD false)

/-- A term names `x`, including argument and path-index atoms. -/
def Term.usesName (x : String) : Term → Bool
  | .ref path y _ => y == x || pathUsesMapName x path
  | .call path y args => y == x || pathUsesMapName x path || args.any (Atom.usesMapName x)
  | .enabled path y args => y == x || pathUsesMapName x path || args.any (Atom.usesMapName x)
  | .un _ a => a.usesName x
  | .bin _ a b => a.usesName x || b.usesName x
  | .ite c a b => c.usesName x || a.usesName x || b.usesName x
  | .letE _ v b => v.usesName x || b.usesName x
  | .range lo hi => lo.usesName x || hi.usesName x
  | .setCons e r => e.usesName x || r.usesName x
  | .quant _ _ d b => d.usesName x || b.usesName x
  | _ => false

mutual
/-- A statement names `x`, or writes `x` or `x[]` (a whole write, or a keyed write or a fill
that the expansion did not take). -/
def Stmt.usesName (x : String) : Stmt → Bool
  | .require e => e.usesName x
  | .assert _ e => e.usesName x
  | .letS _ e => e.usesName x
  | .next ws => ws.any (fun wr => wr.1 == x || wr.1 == readFnName x || wr.2.usesName x)
  | .call path y args => y == x || pathUsesMapName x path || args.any (Atom.usesMapName x)
  | .choose alts => stmtsUseName x alts
  | .chooseIn _ d body => d.usesName x || stmtsUseName x body
  | .refuse _ => false

/-- A list of statements names `x`. -/
def stmtsUseName (x : String) : List Stmt → Bool
  | [] => false
  | st :: rest => st.usesName x || stmtsUseName x rest
end

/-- A file names `x` anywhere: a declaration, a term, a write. -/
def File.usesName (x : String) (f : File) : Bool :=
  f.states.any (·.name == x) || f.consts.any (fun c => c.1 == x || c.2.usesName x) ||
  f.deriveds.any (fun d => d.1 == x || d.2.usesName x) ||
  f.props.any (fun pr => pr.name == x || pr.body.usesName x || pr.goal.usesName x) ||
  (f.init.map (stmtsUseName x)).getD false ||
  f.actions.any (fun a => a.name == x || stmtsUseName x a.body) ||
  (f.step.map (stmtsUseName x)).getD false ||
  f.constraints.any (·.usesName x) || f.fns.any (fun g => g.name == x || g.body.usesName x) ||
  f.fairs.any (fun fl => fl.name == x || pathUsesMapName x fl.path ||
    (fl.args.map (fun args => args.any (Atom.usesMapName x))).getD false) ||
  f.insts.any (·.name == x)

/-- C2a: a map name that is left in the expansion: any use of the map `x` other than `x[k]`,
`x'[k] = e` in a `next` of an action or of the step block, and `x |-> e` in `init` (`x.size`,
`k in x`, `x == y`, `x` as an argument, a whole write `x' = ..`, a keyed write in `init`, a
fill outside `init`). -/
def otherUse (q' : Project) (x : String) : Bool := q'.files.any (File.usesName x)

/-- Check the generated declarations in the entry template's actual lookup closure.
Maps outside that closure are not used by a map project with no instances. -/
def mapNamespaceOK (q q' : Project) (mk : MapKeys) : Bool :=
  let source := closure q q.entry
  let expanded := closure q' q'.entry
  let names := (source.flatMap (·.maps)).map (·.1)
  mk.all (fun (x, ks) =>
    if names.contains x then
      match findDecl source x with
      | .state original =>
        match findDecl expanded (readFnName x) with
        | .fn f =>
          source.any (fun file =>
            file.maps.any (fun m => m.1 == x) && file.states.any (fun d => d.name == x)) &&
          decide (original.name = x) &&
          decide (f.name = readFnName x) &&
          decide (f.params = [keyBinder]) &&
          isReadBody x ks f.body &&
          ks.all (fun v =>
            match findDecl expanded (slotName x v) with
            | .state d => decide (d.name = slotName x v) && decide (d.kind = original.kind)
            | _ => false)
        | _ => false
      | _ => false
    else true)

/-- The namespace check gives the unique original state, generated function and slots. -/
theorem mapNamespaceOK_lookup {q q' : Project} {mk : MapKeys} {x : String} {ks : List Int}
    (h : mapNamespaceOK q q' mk = true) (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1)) :
    ∃ original f,
      findDecl (closure q q.entry) x = .state original ∧ original.name = x ∧
      (closure q q.entry).any (fun file =>
        file.maps.any (fun m => m.1 == x) && file.states.any (fun d => d.name == x)) = true ∧
      findDecl (closure q' q'.entry) (readFnName x) = .fn f ∧
      f.name = readFnName x ∧ f.params = [keyBinder] ∧ f.body = readBody x ks ∧
      ∀ v ∈ ks, ∃ d,
        findDecl (closure q' q'.entry) (slotName x v) = .state d ∧
        d.name = slotName x v ∧ d.kind = original.kind := by
  simp only [mapNamespaceOK, List.all_eq_true] at h
  have hx := h (x, ks) hm
  have hh : (((closure q q.entry).flatMap (·.maps)).map (·.1)).contains x = true := by
    simpa using here
  simp only [hh, ↓reduceIte] at hx
  cases hs : findDecl (closure q q.entry) x with
  | state original =>
    cases hf : findDecl (closure q' q'.entry) (readFnName x) with
    | fn f =>
      simp only [hs, hf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
      obtain ⟨⟨⟨⟨⟨hhome, hname⟩, hfn⟩, hparams⟩, hbody⟩, hslots⟩ := hx
      refine ⟨original, f, rfl, hname, hhome, rfl, hfn, hparams,
        isReadBody_eq x ks f.body hbody, ?_⟩
      intro v hv
      have hd := hslots v hv
      cases ht : findDecl (closure q' q'.entry) (slotName x v) with
      | state d =>
        simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at hd
        exact ⟨d, rfl, hd.1, hd.2⟩
      | _ => simp [ht] at hd
    | _ => simp [hs, hf] at hx
  | _ => simp [hs] at hx

/-- The write-kind lookup in a source template. -/
def sourceStateKind (files : List File) (x : String) : Res SKind :=
  match findDecl files x with
  | .state d => pure d.kind
  | _ => throw s!"refused: a write to {x}, which is no state of the module"

/-- A checked map slot has exactly the kind found at the original map name. -/
theorem mapNamespaceOK_slot_kind {q q' : Project} {mk : MapKeys} {x : String} {ks : List Int}
    (h : mapNamespaceOK q q' mk = true) (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1))
    (v : Int) (hv : v ∈ ks) :
    sourceStateKind (closure q q.entry) x =
      sourceStateKind (closure q' q'.entry) (slotName x v) := by
  obtain ⟨original, _, hs, _, _, _, _, _, _, hslots⟩ := mapNamespaceOK_lookup h hm here
  obtain ⟨slot, ht, _, hk⟩ := hslots v hv
  simp only [sourceStateKind, hs, ht, hk]

/-- An ordinary source identifier cannot spell a generated name or the
internal empty binder. Literal and diagnostic strings are not identifiers. -/
def sourceIdent (x : String) : Bool :=
  !x.isEmpty && !x.data.any (fun c => c == '[' || c == ']')

/-- A checked ordinary identifier cannot be a generated slot or map reader. -/
theorem sourceIdent_bracketFree {x : String} (h : sourceIdent x = true) : BracketFree x := by
  simp only [sourceIdent, Bool.and_eq_true] at h
  intro hin
  have hy : x.data.any (fun c => c == '[' || c == ']') = true :=
    List.any_eq_true.mpr ⟨'[', hin, by simp⟩
  rw [hy] at h
  simp at h

theorem sourceIdent_ne_keyBinder {x : String} (h : sourceIdent x = true) :
    x ≠ keyBinder := by
  intro he
  subst x
  change false = true at h
  contradiction

/-- No checked ordinary identifier can be confused with a generated slot. -/
theorem sourceIdent_ne_slot {x : String} (h : sourceIdent x = true)
    (mapName : String) (v : Int) : x ≠ slotName mapName v :=
  bracketFree_ne_slotName (sourceIdent_bracketFree h) mapName v

/-- No checked ordinary identifier can be confused with a generated reader. -/
theorem sourceIdent_ne_reader {x : String} (h : sourceIdent x = true)
    (mapName : String) : x ≠ readFnName mapName :=
  bracketFree_ne_readFnName (sourceIdent_bracketFree h) mapName

theorem sourceIdent_reader_false (x : String) : sourceIdent (readFnName x) = false := by
  cases h : sourceIdent (readFnName x) with
  | false => rfl
  | true => exact False.elim ((sourceIdent_ne_reader h x) rfl)

/-- Filtering state declarations by a checked ordinary non-map name is
unchanged by map expansion. Generated slot names cannot match that name. -/
theorem expandStates_filter_ordinary (mk : MapKeys) (states : List StateDecl)
    (x : String) (hx : sourceIdent x = true) (hmap : mk.lookup x = none) :
    (expandStates mk states).filter (fun d => d.name == x) =
      states.filter (fun d => d.name == x) := by
  induction states with
  | nil => rfl
  | cons d rest ih =>
    unfold expandStates at ih
    simp only [expandStates, List.flatMap_cons, List.filter_append, ih]
    cases hd : mk.lookup d.name with
    | none =>
      by_cases hname : (d.name == x) = true <;> simp [hname]
    | some keys =>
      have hne : d.name ≠ x := by
        intro he
        rw [he, hmap] at hd
        cases hd
      have hdname : (d.name == x) = false := by simp [hne]
      have hslot : ∀ v, (slotName d.name v == x) = false := by
        intro v
        have hne' : slotName d.name v ≠ x := Ne.symm (sourceIdent_ne_slot hx d.name v)
        simp [hne']
      have hnil : (keys.map (fun v => { d with name := slotName d.name v })).filter
          (fun slot => slot.name == x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro slot hslotMem
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hslotMem
        simp [hslot v]
      simp [hdname, hnil]

/-- Generated reader declarations cannot capture an ordinary checked name. -/
theorem readFns_filter_ordinary (mk : MapKeys) (maps : List String)
    (x : String) (hx : sourceIdent x = true) :
    (readFns mk maps).filter (fun f => f.name == x) = [] := by
  induction maps with
  | nil => rfl
  | cons name rest ih =>
    unfold readFns at ih
    cases hk : mk.lookup name with
    | none => simpa [readFns, hk] using ih
    | some keys =>
      have hne : readFnName name ≠ x := Ne.symm (sourceIdent_ne_reader hx name)
      simp only [readFns, List.filterMap_cons, hk, Option.map_some, List.filter_cons, ih]
      simp [readFn, hne]

/-- The reader's indexed-name spelling, with a nonempty ordinary base. -/
def sourceIndexedName (x : String) : Bool :=
  match x.data.reverse with
  | ']' :: '[' :: base => !base.isEmpty && !base.any (fun c => c == '[' || c == ']')
  | _ => false

def sourceAtom : Atom → Bool
  | .int _ => true
  | .name x => sourceIdent x

def sourcePath (p : Path) : Bool :=
  p.all (fun s => sourceIdent s.name && (s.index.map sourceAtom).getD true)

/-- Hygiene of an original expression. A generated read-function spelling
is allowed only in the reader's unqualified, single-atom call position. -/
def sourceTerm : Term → Bool
  | .ref p x _ => sourcePath p && sourceIdent x
  | .call p x args =>
    sourcePath p && args.all sourceAtom &&
      (sourceIdent x || (p.isEmpty && args.length == 1 && sourceIndexedName x))
  | .enabled p x args => sourcePath p && sourceIdent x && args.all sourceAtom
  | .un _ a => sourceTerm a
  | .bin _ a b => sourceTerm a && sourceTerm b
  | .ite c a b => sourceTerm c && sourceTerm a && sourceTerm b
  | .letE x v b => sourceIdent x && sourceTerm v && sourceTerm b
  | .range a b => sourceTerm a && sourceTerm b
  | .setCons a b => sourceTerm a && sourceTerm b
  | .quant _ x d b => sourceIdent x && sourceTerm d && sourceTerm b
  | _ => true

/-- A checked source atom cannot mention the generated key binder. -/
theorem sourceAtom_no_keyBinder (a : Atom) (h : sourceAtom a = true) :
    a.mentions keyBinder = false := by
  cases a with
  | int v => rfl
  | name x =>
    have hx : sourceIdent x = true := h
    simp [Atom.mentions, sourceIdent_ne_keyBinder hx]

theorem sourceAtoms_no_keyBinder :
    ∀ args : List Atom, args.all sourceAtom = true → atomsMention args keyBinder = false
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [atomsMention, sourceAtom_no_keyBinder a h.1, sourceAtoms_no_keyBinder rest h.2]

theorem sourcePath_no_keyBinder :
    ∀ path : Path, sourcePath path = true → pathMentions path keyBinder = false
  | [], _ => rfl
  | ⟨_, none⟩ :: rest, h => by
    simp only [sourcePath, List.all_cons, Option.map_none, Option.getD_none,
      Bool.and_true, Bool.and_eq_true] at h
    simp [pathMentions, segMentions, sourcePath_no_keyBinder rest h.2]
  | ⟨_, some a⟩ :: rest, h => by
    simp only [sourcePath, List.all_cons, Option.map_some, Option.getD_some,
      Bool.and_eq_true] at h
    simp [pathMentions, segMentions, sourceAtom_no_keyBinder a h.1.2,
      sourcePath_no_keyBinder rest h.2]

/-- Checked source terms are fresh for the administrative key binder, even
under nested binders, arguments and path indices. -/
theorem sourceTerm_no_keyBinder :
    ∀ tm : Term, sourceTerm tm = true → tm.mentions keyBinder = false
  | .int _, _ => rfl
  | .bool _, _ => rfl
  | .setNil, _ => rfl
  | .refuse _, _ => rfl
  | .unreachable _, _ => rfl
  | .ref path x primed, h => by
    simp only [sourceTerm, Bool.and_eq_true] at h
    simp [Term.mentions, sourcePath_no_keyBinder path h.1, sourceIdent_ne_keyBinder h.2]
  | .call path x args, h => by
    simp only [sourceTerm, Bool.and_eq_true] at h
    simp [Term.mentions, sourcePath_no_keyBinder path h.1.1, sourceAtoms_no_keyBinder args h.1.2]
  | .enabled path x args, h => by
    simp only [sourceTerm, Bool.and_eq_true] at h
    simp [Term.mentions, sourcePath_no_keyBinder path h.1.1, sourceAtoms_no_keyBinder args h.2]
  | .un _ a, h => by
    exact sourceTerm_no_keyBinder a h
  | .bin _ a b, h => by
    simp only [sourceTerm, Bool.and_eq_true] at h
    simp [Term.mentions, sourceTerm_no_keyBinder a h.1, sourceTerm_no_keyBinder b h.2]
  | .ite c a b, h => by
    simp only [sourceTerm, Bool.and_eq_true] at h
    simp [Term.mentions, sourceTerm_no_keyBinder c h.1.1,
      sourceTerm_no_keyBinder a h.1.2, sourceTerm_no_keyBinder b h.2]
  | .letE x v b, h => by
    simp only [sourceTerm, Bool.and_eq_true] at h
    simp [Term.mentions, sourceIdent_ne_keyBinder h.1.1,
      sourceTerm_no_keyBinder v h.1.2, sourceTerm_no_keyBinder b h.2]
  | .range lo hi, h => by
    simp only [sourceTerm, Bool.and_eq_true] at h
    simp [Term.mentions, sourceTerm_no_keyBinder lo h.1, sourceTerm_no_keyBinder hi h.2]
  | .setCons e rest, h => by
    simp only [sourceTerm, Bool.and_eq_true] at h
    simp [Term.mentions, sourceTerm_no_keyBinder e h.1, sourceTerm_no_keyBinder rest h.2]
  | .quant _ x dom body, h => by
    simp only [sourceTerm, Bool.and_eq_true] at h
    simp [Term.mentions, sourceIdent_ne_keyBinder h.1.1,
      sourceTerm_no_keyBinder dom h.1.2, sourceTerm_no_keyBinder body h.2]

/-- A source write in a normal body, or in the top-level initialization
block. The empty binder is recognized only as the keyed-write marker. -/
def sourceWrite (inInit : Bool) (wr : String × Term) : Bool :=
  if sourceIdent wr.1 then sourceTerm wr.2
  else if sourceIndexedName wr.1 then
    if inInit then sourceTerm wr.2
    else match wr.2 with
      | .letE x key rhs =>
        x == keyBinder && (termAtom key).isSome && sourceTerm key && sourceTerm rhs
      | _ => false
  else false

mutual
def sourceStmt (inInit : Bool) : Stmt → Bool
  | .require e => sourceTerm e
  | .assert x e => sourceIdent x && sourceTerm e
  | .letS x e => sourceIdent x && sourceTerm e
  | .next ws => ws.all (sourceWrite inInit)
  | .call p x args => sourcePath p && sourceIdent x && args.all sourceAtom
  | .choose alts => sourceStmts false alts
  | .chooseIn x dom body => sourceIdent x && sourceTerm dom && sourceStmts false body
  | .refuse _ => true

def sourceStmts (inInit : Bool) : List Stmt → Bool
  | [] => true
  | st :: rest => sourceStmt inInit st && sourceStmts inInit rest
end

def sourceFair (f : Fair) : Bool :=
  sourcePath f.path && sourceIdent f.name && (f.args.map (List.all · sourceAtom)).getD true

def sourceUse (u : Use) : Bool :=
  sourceIdent u.file && match u.sel with
    | .names ns => ns.all sourceIdent
    | _ => true

/-- Check identifier positions throughout the selected source file, including
metadata that selection may carry into executable declarations. -/
def sourceFile (f : File) : Bool :=
  sourceIdent f.name && f.uses.all sourceUse &&
  f.consts.all (fun (x, e) => sourceIdent x && sourceTerm e) &&
  f.params.all sourceIdent &&
  f.states.all (fun d => sourceIdent d.name &&
    (d.range.map (fun (lo, hi) => sourceTerm lo && sourceTerm hi)).getD true &&
    match d.kind with | .enum ty => sourceIdent ty | _ => true) &&
  (f.init.map (sourceStmts true)).getD true &&
  f.actions.all (fun a => sourceIdent a.name && a.params.all sourceIdent && sourceStmts false a.body) &&
  f.fns.all (fun g => sourceIdent g.name && g.params.all sourceIdent && sourceTerm g.body) &&
  f.deriveds.all (fun (x, e) => sourceIdent x && sourceTerm e) &&
  f.props.all (fun p => sourceIdent p.name && sourceTerm p.body && sourceTerm p.goal) &&
  f.insts.all (fun i => sourceIdent i.name && sourceIdent i.module &&
    (i.index.map (fun (x, e) => sourceIdent x && sourceTerm e)).getD true &&
    i.args.all (fun (x, e) => sourceIdent x && sourceTerm e) &&
    (i.maps.map (List.all · (fun (x, e) => sourceIdent x && sourceTerm e))).getD true) &&
  (f.step.map (sourceStmts false)).getD true &&
  f.fairs.all sourceFair && f.constraints.all sourceTerm &&
  f.unread.all (fun u => sourceIdent u.1) &&
  f.specDecls.all (fun spec => sourceIdent spec.name && spec.fairs.all sourceFair &&
    spec.constraints.all sourceTerm && spec.runs.all sourceIdent) &&
  f.scenarios.all (fun scenario => sourceIdent scenario.name &&
    (scenario.owner.map sourceIdent).getD true &&
    scenario.values.all (fun (x, e) => sourceIdent x && sourceTerm e)) &&
  f.enums.all (fun (x, cases) => sourceIdent x && cases.all sourceIdent) &&
  f.envs.all sourceIdent &&
  f.maps.all (fun (x, dom) => sourceIdent x && sourceTerm dom)

def sourceHygiene (q : Project) : Bool :=
  sourceIdent q.entry && (closure q q.entry).all sourceFile &&
    q.files.all (fun f => f.maps.all (fun (x, dom) => sourceIdent x && sourceTerm dom))

/-- THE EXPANSION OF THE MAPS of the selected project `q`: the key set of each map (`keysEval`),
then `expandProject`; refused for a map in a project with an instance, for two maps with one
name, for two states with one name after the expansion, and for any other use of a map name
(C2a). The entry closure must also have unique source and generated declarations with the
expected kinds and read function. A project with no map is kept as it is. -/
def expandMaps (q : Project) : Res (MapKeys × Project) :=
  if (mapDecls q).isEmpty then .ok ([], q)
  else if !sourceHygiene q then
    .error "refused: a generated map identifier in source syntax"
  else if q.files.any (fun f => !f.insts.isEmpty) then
    .error "refused: a state map in a project with an instance (not in the reference yet)"
  else if ((mapDecls q).map (·.1)).Nodup then
    match (mapDecls q).mapM (mapKeyOf q) with
    | .error e => .error e
    | .ok mk =>
      match expandProject mk q with
      | .error e => .error e
      | .ok q' =>
        if ((q'.files.flatMap (·.states)).map (·.name)).Nodup then
          if ((mapDecls q).map (·.1)).any (otherUse q') then
            .error "refused: a state map that is used other than as x[k], x'[k] = e and x |-> e"
          else if mapNamespaceOK q q' mk then .ok (mk, q')
          else .error "refused: a generated map name clashes in the entry template"
        else .error "refused: two states with one name after the expansion of the maps"
  else .error "refused: two state maps with one name"

/-- C1, WHAT THE EXPANSION MEANS: a project with no map is kept; else the keys `mk` are one entry
for each map of `q`, in order, with no name twice, each the key set that `keysEval` gives (C2d,
no key twice); the project has no instance; `q'` is `expandProject mk q` (`ExpandsProject`: M1,
M2, M3 per `next`, M5, M6); the states of `q'` have distinct names (so the state `x[v]` of each
key is its own state: M1 and M4); and no map name is used in `q'` (C2a). -/
def Expands (q : Project) (mk : MapKeys) (q' : Project) : Prop :=
  (mapDecls q = [] ∧ mk = [] ∧ q' = q) ∨
  (sourceHygiene q = true ∧ q.files.any (fun f => !f.insts.isEmpty) = false ∧
    mk.map (·.1) = (mapDecls q).map (·.1) ∧ (mk.map (·.1)).Nodup ∧
    (∀ m ∈ mk, ∃ K, (m.1, K) ∈ mapDecls q ∧ keysEval q K = .ok m.2 ∧ m.2.Nodup) ∧
     expandProject mk q = .ok q' ∧ ExpandsProject mk q q' ∧
     ((q'.files.flatMap (·.states)).map (·.name)).Nodup ∧
     ((mapDecls q).map (·.1)).any (otherUse q') = false ∧ mapNamespaceOK q q' mk = true)

/-- THE EXPANSION MEANS `Expands`. -/
theorem expandMaps_ok {q q' : Project} {mk : MapKeys} (h : expandMaps q = .ok (mk, q')) :
    Expands q mk q' := by
  unfold expandMaps at h
  split at h
  · rename_i hm
    cases h
    refine Or.inl ⟨?_, rfl, rfl⟩
    cases hmq : mapDecls q with
    | nil => rfl
    | cons _ _ =>
      rw [hmq] at hm
      simp at hm
  · split at h
    · cases h
    · rename_i hhygiene
      split at h
      · cases h
      · rename_i hi
        split at h
        · rename_i hnd
          split at h
          · cases h
          · rename_i mk0 hk
            split at h
            · cases h
            · rename_i q0 he
              split at h
              · rename_i hsn
                split at h
                · cases h
                · rename_i hu
                  split at h
                  · rename_i hnames
                    cases h
                    have hn := mapM_map_eq (mapKeyOf q) (·.1) (·.1) (fun _ _ hb => (mapKeyOf_ok hb).1)
                      (mapDecls q) mk hk
                    refine Or.inr ⟨by simpa using hhygiene, by simpa using hi,
                      hn, by rw [hn]; exact hnd, ?_, he,
                      expandProject_ok he, hsn, by simpa using hu, by simpa using hnames⟩
                    intro m hm
                    obtain ⟨a, ha, hab⟩ := mapM_mem (mapKeyOf q) (mapDecls q) mk hk m hm
                    obtain ⟨h1, h2⟩ := mapKeyOf_ok hab
                    refine ⟨a.2, by rw [h1]; exact ha, h2, (keysEval_ok h2).2.1⟩
                  · cases h
              · cases h
        · cases h

/-- An admitted expansion with a map carries the actual namespace check. -/
theorem Expands.namespace {q q' : Project} {mk : MapKeys} {x : String} {ks : List Int}
    (h : Expands q mk q') (hm : (x, ks) ∈ mk) : mapNamespaceOK q q' mk = true := by
  rcases h with ⟨_, hmk, _⟩ | h
  · rw [hmk] at hm
    simp at hm
  · exact h.2.2.2.2.2.2.2.2.2

/-- Hygiene is a checked fact of each admitted nonempty map expansion. -/
theorem Expands.source_hygiene {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk) :
    sourceHygiene q = true := by
  rcases h with ⟨_, he, _⟩ | h
  · rw [he] at hm
    simp at hm
  · exact h.1

/-- Every input of a successful ordered `mapM` has a corresponding output. -/
theorem mapM_source_member {α β : Type} (f : α → Res β) :
    ∀ (xs : List α) (ys : List β) (a : α),
      xs.mapM f = .ok ys → a ∈ xs → ∃ b ∈ ys, f a = .ok b
  | [], _, _, _, ha => by simp at ha
  | x :: rest, ys, a, h, ha => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | error err => simp [hx, bind, Except.bind] at h
    | ok y =>
      cases hr : rest.mapM f with
      | error err => simp [hx, hr, bind, Except.bind] at h
      | ok zs =>
        simp only [hx, hr, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h
        subst ys
        rcases List.mem_cons.mp ha with he | ha
        · subst a
          exact ⟨y, by simp, hx⟩
        · obtain ⟨b, hb, he⟩ := mapM_source_member f rest zs a hr ha
          exact ⟨b, by simp [hb], he⟩

/-- Every source action in a successfully expanded file has the actual
corresponding rewritten action in that file. -/
theorem expandFile_action_forward {mk : MapKeys} {f g : File} {a : Action}
    (h : expandFile mk f = .ok g) (ha : a ∈ f.actions) :
    ∃ b ∈ g.actions, b.name = a.name ∧ b.params = a.params ∧
      rewriteStmts mk a.body = .ok b.body := by
  unfold expandFile at h
  cases hacts : f.actions.mapM (expandAction mk) with
  | error err => simp [hacts, bind, Except.bind] at h
  | ok acts =>
    rw [hacts, ok_bind] at h
    cases hstep : f.step with
    | none =>
      rw [hstep] at h
      cases h
      obtain ⟨b, hb, he⟩ := mapM_source_member (expandAction mk) f.actions acts a hacts ha
      exact ⟨b, hb, expandAction_ok he⟩
    | some body =>
      rw [hstep] at h
      dsimp only at h
      cases hre : rewriteStmts mk body with
      | error err => simp [hre, bind, Except.bind] at h
      | ok rewritten =>
        rw [hre] at h
        cases h
        obtain ⟨b, hb, he⟩ := mapM_source_member (expandAction mk) f.actions acts a hacts ha
        exact ⟨b, hb, expandAction_ok he⟩

/-- Statement-list rewriting is an ordered `mapM` of statement rewriting. -/
theorem rewriteStmts_eq_mapM (mk : MapKeys) :
    ∀ body : List Stmt, rewriteStmts mk body = body.mapM (rewriteStmt mk)
  | [] => rfl
  | st :: rest => by
    simp only [rewriteStmts, List.mapM_cons, rewriteStmts_eq_mapM mk rest]

/-- Every original statement in a successfully rewritten list has its
corresponding rewritten statement in that list. -/
theorem rewriteStmts_member_forward (mk : MapKeys)
    {source target : List Stmt} {st : Stmt}
    (h : rewriteStmts mk source = .ok target) (hm : st ∈ source) :
    ∃ out ∈ target, rewriteStmt mk st = .ok out := by
  rw [rewriteStmts_eq_mapM] at h
  exact mapM_source_member (rewriteStmt mk) source target st h hm

/-- Each file returned by closure lookup is a member of the project. -/
theorem closure_file_member {q : Project} {root : String} {f : File}
    (hf : f ∈ closure q root) : f ∈ q.files := by
  unfold closure at hf
  obtain ⟨name, _, hfind⟩ := List.mem_filterMap.mp hf
  unfold Project.file? at hfind
  exact List.mem_of_find?_eq_some hfind

/-- Each original project file has a corresponding expanded file when the
admitted expansion contains a map. -/
theorem Expands.source_file_expanded {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    {f : File} (hf : f ∈ q.files) :
    ∃ g ∈ q'.files, ExpandsFile mk f g := by
  rcases h with ⟨_, he, _⟩ | ⟨_, _, _, _, _, hexpand, _, _, _, _⟩
  · rw [he] at hm
    simp at hm
  · unfold expandProject at hexpand
    cases hfiles : q.files.mapM (expandFile mk) with
    | error err => simp [hfiles, bind, Except.bind] at hexpand
    | ok files =>
      simp only [hfiles, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hexpand
      cases hexpand
      obtain ⟨g, hg, he⟩ := mapM_source_member (expandFile mk) q.files files f hfiles hf
      exact ⟨g, hg, expandFile_ok he⟩

/-- The corresponding expanded file is the actual result of `expandFile`,
which also preserves the positional source-to-target action relation. -/
theorem Expands.source_file_expanded_exact {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    {f : File} (hf : f ∈ q.files) :
    ∃ g ∈ q'.files, expandFile mk f = .ok g := by
  rcases h with ⟨_, he, _⟩ | ⟨_, _, _, _, _, hexpand, _, _, _, _⟩
  · rw [he] at hm
    simp at hm
  · unfold expandProject at hexpand
    cases hfiles : q.files.mapM (expandFile mk) with
    | error err => simp [hfiles, bind, Except.bind] at hexpand
    | ok files =>
      simp only [hfiles, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hexpand
      cases hexpand
      exact mapM_source_member (expandFile mk) q.files files f hfiles hf

/-- A successful key-table lookup identifies an actual table entry. -/
theorem mapKeys_lookup_member :
    ∀ (mk : MapKeys) (x : String) (ks : List Int),
      mk.lookup x = some ks → (x, ks) ∈ mk
  | [], _, _, h => by simp at h
  | (name, keys) :: rest, x, ks, h => by
    cases he : (x == name) with
    | true =>
      simp only [List.lookup_cons, he] at h
      have hx : x = name := by simpa using he
      cases h
      simp [hx]
    | false =>
      simp only [List.lookup_cons, he] at h
      exact List.mem_cons_of_mem _ (mapKeys_lookup_member rest x ks h)

/-- The admitted table never gives two key lists to one map name. -/
theorem Expands.map_names_nodup {q q' : Project} {mk : MapKeys}
    (h : Expands q mk q') : (mk.map (·.1)).Nodup := by
  rcases h with ⟨_, he, _⟩ | h
  · simp [he]
  · exact h.2.2.2.1

/-- The generated reader spelling is injective in its source map name. -/
theorem readFnName_injective {a b : String} (h : readFnName a = readFnName b) : a = b := by
  have hd := congrArg String.data h
  simp only [readFnName, String.data_append] at hd
  exact String.ext (List.append_cancel_right hd)

/-- In a unique table, the indexed-reader spelling finds the original map
entry selected by membership. -/
theorem mapKeys_find_reader :
    ∀ (mk : MapKeys) (x : String) (ks : List Int),
      (mk.map (·.1)).Nodup → (x, ks) ∈ mk →
        mk.find? (fun m => readFnName m.1 == readFnName x) = some (x, ks)
  | [], _, _, _, hm => by simp at hm
  | m :: rest, x, ks, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with he | hm
    · subst m
      simp
    · have hne : m.1 ≠ x := by
        intro he
        apply hn.1
        rw [he]
        exact List.mem_map_of_mem hm
      have hf : readFnName m.1 ≠ readFnName x := fun he =>
        hne (readFnName_injective he)
      have hb : (readFnName m.1 == readFnName x) = false := by simp [hf]
      simp only [List.find?_cons, hb]
      exact mapKeys_find_reader rest x ks hn.2 hm

/-- A canonical keyed write is recognized using the admitted map table. -/
theorem Expands.keyedOf_canonical {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (a : Atom) (rhs : Term) :
    keyedOf mk (readFnName x, .letE keyBinder (atomTerm a) rhs) =
      some (x, a, rhs) := by
  have hf := mapKeys_find_reader mk x ks h.map_names_nodup hm
  cases a <;> simp [keyedOf, hf, atomTerm, termAtom]

/-- A checked ordinary write target is never interpreted as an indexed
marker, regardless of the shape of its RHS. -/
theorem keyedOf_ordinary_none (mk : MapKeys) (name : String) (rhs : Term)
    (h : sourceIdent name = true) : keyedOf mk (name, rhs) = none := by
  have hn : mk.find? (fun m => readFnName m.1 == name) = none := by
    apply List.find?_eq_none.mpr
    intro m _
    have he : readFnName m.1 ≠ name := Ne.symm (sourceIdent_ne_reader h m.1)
    simp [he]
  cases rhs <;> simp [keyedOf, hn]

/-- Every key list in a nonempty admitted expansion is unique and bounded by
the same checked limit that `keysEval` enforces. -/
theorem Expands.map_keys_limits {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk) :
    ks.Nodup ∧ ks.length ≤ maxKeys := by
  rcases h with ⟨_, he, _⟩ | h
  · rw [he] at hm
    simp at hm
  · obtain ⟨K, _, hk, hn⟩ := h.2.2.2.2.1 (x, ks) hm
    exact ⟨hn, (keysEval_ok hk).2.2⟩

/-- Admitted map readers fit within the reference term-depth budget. -/
theorem Expands.map_keys_termFuel {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk) :
    ks.length + 3 ≤ termFuel := by
  have hlen := (h.map_keys_limits hm).2
  unfold maxKeys at hlen
  unfold termFuel
  omega

/-- Intersecting admitted key lists preserves uniqueness and stays within
the fixed term-fuel bound needed by the generated key guards. -/
theorem Expands.commonKeys_limits {q q' : Project} {mk : MapKeys}
    (h : Expands q mk q') (names : List String) :
    (commonKeys mk names).Nodup ∧ (commonKeys mk names).length + 5 ≤ termFuel := by
  cases names with
  | nil => simp [commonKeys, termFuel]
  | cons first rest =>
    cases hl : mk.lookup first with
    | none => simp [commonKeys, hl, termFuel]
    | some keys =>
      have hmem := mapKeys_lookup_member mk first keys hl
      obtain ⟨hn, hlen⟩ := h.map_keys_limits hmem
      have hf : (keys.filter (fun v =>
          rest.all (fun y => ((mk.lookup y).getD []).contains v))).length ≤ keys.length :=
        List.length_filter_le _ _
      simp only [commonKeys, hl, Option.getD_some]
      constructor
      · exact hn.filter _
      · unfold maxKeys at hlen
        unfold termFuel
        omega

/-- Every original map name is absent from the checked uses of each
expanded file. This is the existing `otherUse` admission fact, not a new
source-language restriction. -/
theorem Expands.expanded_file_no_map_name {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    {g : File} (hg : g ∈ q'.files) : g.usesName x = false := by
  rcases h with ⟨_, he, _⟩ | h
  · rw [he] at hm
    simp at hm
  · have hnames := h.2.2.1
    have hmember : x ∈ (mapDecls q).map (·.1) := by
      rw [← hnames]
      exact List.mem_map_of_mem hm
    have hnone := h.2.2.2.2.2.2.2.2.1
    have hother := (List.any_eq_false.mp hnone) x hmember
    unfold otherUse at hother
    exact Bool.eq_false_iff.mpr ((List.any_eq_false.mp (Bool.eq_false_iff.mpr hother)) g hg)

/-- A statement in a list inherits absence of a given source name. -/
theorem stmtsUseName_false_member (x : String) :
    ∀ (body : List Stmt) (st : Stmt),
      stmtsUseName x body = false → st ∈ body → st.usesName x = false
  | [], _, _, hm => by simp at hm
  | a :: rest, st, h, hm => by
    simp only [stmtsUseName, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact stmtsUseName_false_member x rest st h.2 hm

/-- Every statement in a checked block is checked, with its original context. -/
theorem sourceStmts_member {inInit : Bool} {body : List Stmt} {st : Stmt}
    (h : sourceStmts inInit body = true) (hm : st ∈ body) :
    sourceStmt inInit st = true := by
  induction body with
  | nil => simp at hm
  | cons a rest ih =>
    simp only [sourceStmts, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact ih h.2 hm

/-- Syntactic occurrence in a body, including arbitrarily nested choice
alternatives and `chooseIn` bodies. -/
inductive StmtOccurs (needle : Stmt) : List Stmt → Prop where
  | direct {body} : needle ∈ body → StmtOccurs needle body
  | choice {body alts} : Stmt.choose alts ∈ body → StmtOccurs needle alts → StmtOccurs needle body
  | chooseIn {body x dom inner} :
      Stmt.chooseIn x dom inner ∈ body → StmtOccurs needle inner → StmtOccurs needle body

/-- Successful structural rewriting preserves the occurrence of each
successfully rewritten statement through nested choices. -/
theorem rewriteStmts_occurs_forward (mk : MapKeys) {needle out : Stmt}
    (hneedle : rewriteStmt mk needle = .ok out)
    {source : List Stmt} (ho : StmtOccurs needle source) :
    ∀ target, rewriteStmts mk source = .ok target → StmtOccurs out target := by
  induction ho with
  | direct hm =>
    intro target htarget
    obtain ⟨mapped, hmem, hmap⟩ := rewriteStmts_member_forward mk htarget hm
    rw [hneedle] at hmap
    cases hmap
    exact StmtOccurs.direct hmem
  | @choice body alts hm _ ih =>
    intro target htarget
    obtain ⟨mapped, hmem, hmap⟩ := rewriteStmts_member_forward mk htarget hm
    simp only [rewriteStmt] at hmap
    cases halts : rewriteStmts mk alts with
    | error err => simp [halts, bind, Except.bind] at hmap
    | ok alts' =>
      simp only [halts, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hmap
      subst mapped
      exact StmtOccurs.choice hmem (ih alts' halts)
  | @chooseIn body x dom inner hm _ ih =>
    intro target htarget
    obtain ⟨mapped, hmem, hmap⟩ := rewriteStmts_member_forward mk htarget hm
    simp only [rewriteStmt] at hmap
    cases hinner : rewriteStmts mk inner with
    | error err => simp [hinner, bind, Except.bind] at hmap
    | ok inner' =>
      simp only [hinner, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hmap
      subst mapped
      exact StmtOccurs.chooseIn hmem (ih inner' hinner)

/-- A successfully rewritten body also proves that every nested source
statement has some successful rewrite in the corresponding target body. -/
theorem rewriteStmts_occurs_rewrite (mk : MapKeys) {needle : Stmt}
    {source : List Stmt} (ho : StmtOccurs needle source) :
    ∀ target, rewriteStmts mk source = .ok target →
      ∃ out, rewriteStmt mk needle = .ok out ∧ StmtOccurs out target := by
  induction ho with
  | direct hm =>
    intro target htarget
    obtain ⟨out, hmem, hmap⟩ := rewriteStmts_member_forward mk htarget hm
    exact ⟨out, hmap, StmtOccurs.direct hmem⟩
  | @choice body alts hm _ ih =>
    intro target htarget
    obtain ⟨mapped, hmem, hmap⟩ := rewriteStmts_member_forward mk htarget hm
    simp only [rewriteStmt] at hmap
    cases halts : rewriteStmts mk alts with
    | error err => simp [halts, bind, Except.bind] at hmap
    | ok alts' =>
      simp only [halts, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hmap
      subst mapped
      obtain ⟨out, hneedle, hoccurs⟩ := ih alts' halts
      exact ⟨out, hneedle, StmtOccurs.choice hmem hoccurs⟩
  | @chooseIn body x dom inner hm _ ih =>
    intro target htarget
    obtain ⟨mapped, hmem, hmap⟩ := rewriteStmts_member_forward mk htarget hm
    simp only [rewriteStmt] at hmap
    cases hinner : rewriteStmts mk inner with
    | error err => simp [hinner, bind, Except.bind] at hmap
    | ok inner' =>
      simp only [hinner, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hmap
      subst mapped
      obtain ⟨out, hneedle, hoccurs⟩ := ih inner' hinner
      exact ⟨out, hneedle, StmtOccurs.chooseIn hmem hoccurs⟩

/-- The successful rewrite of a keyed `next` determines its common-key
decision tree and both checks performed before generating that tree. -/
theorem rewriteStmt_keyed_shape (mk : MapKeys) (writes : List (String × Term))
    (x : String) (a : Atom) (e : Term) (kw : List (String × Atom × Term))
    (out : Stmt)
    (hkeyed : writes.filterMap (keyedOf mk) = (x, a, e) :: kw)
    (h : rewriteStmt mk (.next writes) = .ok out) :
    ((x, a, e) :: kw).all (fun k => k.2.1 == a) = true ∧
    (retarget mk 0 writes).any (fun wr => wr.2.mentions keyBinder) = false ∧
    out = rewriteNext mk a (commonKeys mk (((x, a, e) :: kw).map (·.1))) writes := by
  simp only [rewriteStmt, hkeyed] at h
  split at h
  · cases h
  · rename_i hsame
    split at h
    · cases h
    · rename_i hfresh
      cases h
      exact ⟨by simpa using hsame, by simpa using hfresh, rfl⟩

/-- A paired source and expanded step block is related by the actual
statement-list rewrite, not merely by matching names. -/
theorem ExpandsFile.step_rewrite {mk : MapKeys} {f g : File}
    (h : ExpandsFile mk f g) {source target : List Stmt}
    (hs : f.step = some source) (ht : g.step = some target) :
    rewriteStmts mk source = .ok target := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hstep, _⟩ := h
  rcases hstep with ⟨hn, _⟩ | ⟨s, t, hs', ht', hr⟩
  · rw [hs] at hn
    cases hn
  · rw [hs] at hs'
    rw [ht] at ht'
    cases hs'
    cases ht'
    exact hr

/-- An original step block in a paired file has a successfully rewritten
expanded step block. -/
theorem ExpandsFile.step_exists {mk : MapKeys} {f g : File}
    (h : ExpandsFile mk f g) {source : List Stmt} (hs : f.step = some source) :
    ∃ target, g.step = some target ∧ rewriteStmts mk source = .ok target := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hstep, _⟩ := h
  rcases hstep with ⟨hn, _⟩ | ⟨s, t, hs', ht', hr⟩
  · rw [hs] at hn
    cases hn
  · rw [hs] at hs'
    cases hs'
    exact ⟨t, ht', hr⟩

/-- Nested statements inherit a checked original body's source hygiene. -/
theorem sourceStmts_occurs {body : List Stmt} {needle : Stmt}
    (h : sourceStmts false body = true) (ho : StmtOccurs needle body) :
    sourceStmt false needle = true := by
  revert h
  induction ho with
  | direct hm =>
    intro h
    exact sourceStmts_member h hm
  | choice hm _ ih =>
    intro h
    have hs := sourceStmts_member h hm
    exact ih (by simpa [sourceStmt] using hs)
  | chooseIn hm _ ih =>
    intro h
    have hs := sourceStmts_member h hm
    simp only [sourceStmt, Bool.and_eq_true] at hs
    exact ih hs.2

/-- A no-map-name fact also reaches nested choice bodies. -/
theorem stmtsUseName_false_occurs {body : List Stmt} {needle : Stmt} (x : String)
    (h : stmtsUseName x body = false) (ho : StmtOccurs needle body) :
    needle.usesName x = false := by
  revert h
  induction ho with
  | direct hm =>
    intro h
    exact stmtsUseName_false_member x _ needle h hm
  | choice hm _ ih =>
    intro h
    have hs := stmtsUseName_false_member x _ _ h hm
    exact ih (by simpa [Stmt.usesName] using hs)
  | chooseIn hm _ ih =>
    intro h
    have hs := stmtsUseName_false_member x _ _ h hm
    simp only [Stmt.usesName, Bool.or_eq_false_iff] at hs
    exact ih hs.2

/-- An expanded file's no-map-name fact applies to its step block. -/
theorem File.step_no_map_name {g : File} {body : List Stmt} {x : String}
    (h : g.usesName x = false) (hb : g.step = some body) :
    stmtsUseName x body = false := by
  simp only [File.usesName, Bool.or_eq_false_iff, hb,
    Option.map_some, Option.getD_some] at h
  exact h.1.1.1.1.2

/-- Every action body in an expanded file inherits its file's no-map-name
fact, including called actions and their nested statements. -/
theorem File.action_no_map_name {g : File} {a : Action} {x : String}
    (h : g.usesName x = false) (ha : a ∈ g.actions) :
    stmtsUseName x a.body = false := by
  simp only [File.usesName, Bool.or_eq_false_iff] at h
  have hall := h.1.1.1.1.1.2
  have ha' := (List.any_eq_false.mp hall) a ha
  exact (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr ha')).2

/-- A generated branch that actually exists inherits the no-map-name fact
of its rewritten keyed `next`. An empty key intersection has no such branch. -/
theorem rewriteNext_branch_no_name (mk : MapKeys) (a : Atom) (ks : List Int)
    (writes : List (String × Term)) (v : Int) (x : String)
    (hv : v ∈ ks) (h : (rewriteNext mk a ks writes).usesName x = false) :
    (Stmt.next (retarget mk v writes)).usesName x = false := by
  have hbranch : keyBranch mk a writes v ∈
      ks.map (keyBranch mk a writes) ++ [outsideBranch a ks] :=
    List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  simp only [rewriteNext, Stmt.usesName] at h
  have hb := stmtsUseName_false_member x _ _ h hbranch
  simp only [keyBranch, Stmt.usesName, stmtsUseName, Bool.or_false,
    Bool.or_eq_false_iff] at hb
  exact hb.2

/-- Files in the original entry closure inherit the checked source shape. -/
theorem Expands.source_file_hygiene {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    {f : File} (hf : f ∈ closure q q.entry) : sourceFile f = true := by
  have hh := h.source_hygiene hm
  simp only [sourceHygiene, Bool.and_eq_true, List.all_eq_true] at hh
  exact hh.1.2 f hf

/-- An original step block inherits its file's checked statement shape. -/
theorem sourceFile_step {f : File} {body : List Stmt}
    (h : sourceFile f = true) (hb : f.step = some body) :
    sourceStmts false body = true := by
  simp only [sourceFile, Bool.and_eq_true, hb, Option.map_some, Option.getD_some] at h
  exact h.1.1.1.1.1.1.1.1.2

/-- A scalar write in a checked statement has a checked original RHS. -/
theorem sourceWrite_scalar_rhs {inInit : Bool} {x : String} {rhs : Term}
    (h : sourceWrite inInit (x, rhs) = true) (hx : sourceIdent x = true) :
    sourceTerm rhs = true := by
  simpa [sourceWrite, hx] using h

/-- A checked keyed write checks its original key and RHS while treating the
empty binder only as a marker, not as an ordinary source binder. -/
theorem sourceWrite_keyed_rhs {x : String} {key rhs : Term}
    (h : sourceWrite false (x, .letE keyBinder key rhs) = true)
    (hx : sourceIdent x = false) :
    sourceTerm key = true ∧ sourceTerm rhs = true := by
  simp only [sourceWrite, hx, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact ⟨h.1.2, h.2⟩
  · contradiction

/-- An action body in a checked file is itself checked. -/
theorem sourceFile_action {f : File} {a : Action}
    (h : sourceFile f = true) (ha : a ∈ f.actions) :
    sourceStmts false a.body = true := by
  simp only [sourceFile, Bool.and_eq_true] at h
  have hs := h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [List.all_eq_true, Bool.and_eq_true] at hs
  exact (hs a ha).2

/-- A checked original block supplies the hygienic original RHS for each
canonical keyed write it contains. -/
theorem sourceStmts_keyed_rhs {body : List Stmt} (hbody : sourceStmts false body = true)
    {writes : List (String × Term)} (hst : Stmt.next writes ∈ body)
    {mapName : String} {key rhs : Term}
    (hw : (readFnName mapName, .letE keyBinder key rhs) ∈ writes) :
    sourceTerm key = true ∧ sourceTerm rhs = true := by
  have hs := sourceStmts_member hbody hst
  simp only [sourceStmt, List.all_eq_true] at hs
  exact sourceWrite_keyed_rhs (hs _ hw) (sourceIdent_reader_false mapName)

/-- A checked original block supplies the hygienic RHS of an ordinary
scalar write it contains. -/
theorem sourceStmts_scalar_rhs {body : List Stmt} (hbody : sourceStmts false body = true)
    {writes : List (String × Term)} (hst : Stmt.next writes ∈ body)
    {name : String} {rhs : Term} (hw : (name, rhs) ∈ writes)
    (hn : sourceIdent name = true) : sourceTerm rhs = true := by
  have hs := sourceStmts_member hbody hst
  simp only [sourceStmt, List.all_eq_true] at hs
  exact sourceWrite_scalar_rhs (hs _ hw) hn

/-- Nested canonical keyed writes inherit checked key and RHS terms. -/
theorem sourceStmts_occurs_keyed_rhs {body : List Stmt}
    (hbody : sourceStmts false body = true) {writes : List (String × Term)}
    (hst : StmtOccurs (.next writes) body) {mapName : String} {key rhs : Term}
    (hw : (readFnName mapName, .letE keyBinder key rhs) ∈ writes) :
    sourceTerm key = true ∧ sourceTerm rhs = true := by
  have hs := sourceStmts_occurs hbody hst
  simp only [sourceStmt, List.all_eq_true] at hs
  exact sourceWrite_keyed_rhs (hs _ hw) (sourceIdent_reader_false mapName)

/-- Nested ordinary scalar writes inherit checked RHS terms. -/
theorem sourceStmts_occurs_scalar_rhs {body : List Stmt}
    (hbody : sourceStmts false body = true) {writes : List (String × Term)}
    (hst : StmtOccurs (.next writes) body) {name : String} {rhs : Term}
    (hw : (name, rhs) ∈ writes) (hn : sourceIdent name = true) :
    sourceTerm rhs = true := by
  have hs := sourceStmts_occurs hbody hst
  simp only [sourceStmt, List.all_eq_true] at hs
  exact sourceWrite_scalar_rhs (hs _ hw) hn

/-- A scalar RHS in an admitted original step block is checked as a
consequence of project admission, not an additional body assumption. -/
theorem Expands.step_scalar_rhs {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    {f : File} (hf : f ∈ closure q q.entry) {body : List Stmt}
    (hb : f.step = some body) {writes : List (String × Term)}
    (hst : Stmt.next writes ∈ body) {name : String} {rhs : Term}
    (hw : (name, rhs) ∈ writes) (hn : sourceIdent name = true) :
    sourceTerm rhs = true := by
  have hbody := sourceFile_step (h.source_file_hygiene hm hf) hb
  have hstmt := sourceStmts_member hbody hst
  simp only [sourceStmt, List.all_eq_true] at hstmt
  exact sourceWrite_scalar_rhs (hstmt (name, rhs) hw) hn

/-- Scalar RHS freshness follows from admission and source-body membership. -/
theorem Expands.step_scalar_rhs_fresh {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    {f : File} (hf : f ∈ closure q q.entry) {body : List Stmt}
    (hb : f.step = some body) {writes : List (String × Term)}
    (hst : Stmt.next writes ∈ body) {name : String} {rhs : Term}
    (hw : (name, rhs) ∈ writes) (hn : sourceIdent name = true) :
    rhs.mentions keyBinder = false :=
  sourceTerm_no_keyBinder rhs (h.step_scalar_rhs hm hf hb hst hw hn)

/-- The marker of a checked keyed write is internal; its key and RHS are
checked source terms and its RHS is fresh for the generated binder. -/
theorem Expands.step_keyed_rhs_fresh {q q' : Project} {mk : MapKeys}
    {x : String} {ks : List Int} (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    {f : File} (hf : f ∈ closure q q.entry) {body : List Stmt}
    (hb : f.step = some body) {writes : List (String × Term)}
    (hst : Stmt.next writes ∈ body) {mapName : String} {key rhs : Term}
    (hw : (readFnName mapName, .letE keyBinder key rhs) ∈ writes) :
    sourceTerm key = true ∧ sourceTerm rhs = true ∧ rhs.mentions keyBinder = false := by
  have hbody := sourceFile_step (h.source_file_hygiene hm hf) hb
  have hstmt := sourceStmts_member hbody hst
  simp only [sourceStmt, List.all_eq_true] at hstmt
  have hrhs := sourceWrite_keyed_rhs
    (hstmt (readFnName mapName, .letE keyBinder key rhs) hw)
    (sourceIdent_reader_false mapName)
  exact ⟨hrhs.1, hrhs.2, sourceTerm_no_keyBinder rhs hrhs.2⟩

/-- The checked lookup facts are available from the admitted expansion itself. -/
theorem Expands.map_lookup {q q' : Project} {mk : MapKeys} {x : String} {ks : List Int}
    (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1)) :
    ∃ original f,
      findDecl (closure q q.entry) x = .state original ∧ original.name = x ∧
      (closure q q.entry).any (fun file =>
        file.maps.any (fun m => m.1 == x) && file.states.any (fun d => d.name == x)) = true ∧
      findDecl (closure q' q'.entry) (readFnName x) = .fn f ∧
      f.name = readFnName x ∧ f.params = [keyBinder] ∧ f.body = readBody x ks ∧
      ∀ v ∈ ks, ∃ d,
        findDecl (closure q' q'.entry) (slotName x v) = .state d ∧
        d.name = slotName x v ∧ d.kind = original.kind :=
  mapNamespaceOK_lookup (h.namespace hm) hm here

/-- The source write-kind lookup and each admitted slot write-kind lookup agree. -/
theorem Expands.map_slot_kind {q q' : Project} {mk : MapKeys} {x : String} {ks : List Int}
    (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1))
    (v : Int) (hv : v ∈ ks) :
    sourceStateKind (closure q q.entry) x =
      sourceStateKind (closure q' q'.entry) (slotName x v) :=
  mapNamespaceOK_slot_kind (h.namespace hm) hm here v hv

/-- The generated function found in the admitted entry closure is exactly `readFn`. -/
theorem Expands.map_readFn {q q' : Project} {mk : MapKeys} {x : String} {ks : List Int}
    (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1)) :
    (entryCtx q').find (readFnName x) = .fn (readFn x ks) := by
  obtain ⟨_, f, _, _, _, hf, hn, hp, hb, _⟩ := h.map_lookup hm here
  have he : f = readFn x ks := by
    cases f
    simp_all [readFn]
  simpa [entryCtx, Ctx.find, he] using hf

/-- Every admitted map read uses the checked function and therefore reads the
corresponding slot, or gives the map lookup fault. The relation between source
and expanded state values is a separate whole-body obligation. -/
theorem Expands.map_read_eval {q q' : Project} {mk : MapKeys} {x : String} {ks : List Int}
    (h : Expands q mk q') (hm : (x, ks) ∈ mk)
    (here : x ∈ ((closure q q.entry).flatMap (·.maps)).map (·.1))
    (w : World) (n m : Nat) (o : Order) (sc : Scope) (s t : St) (a : Atom) (v : Int)
    (hk : ks.length + 3 ≤ termFuel)
    (ha : atomInt o (decls w (n + 3) (entryCtx q')) sc s t a = .ok v) :
    eval o (decls w (n + 3) (entryCtx q')) (m + 1) sc s t
        (.call [] (readFnName x) [a]) =
      if v ∈ ks then readName w n (entryCtx q') [] (slotName x v) false s t
      else .error (unreachableFault lookupAbsent) :=
  readFn_eval w n m (entryCtx q') o sc s t x ks a v (h.map_readFn hm here) hk ha

/-- Two lists of files with the same field, position by position: the same flattened field. -/
theorem flatMap_of_map_eq {α β γ : Type} (f : α → List γ) (g : β → List γ) :
    ∀ (l : List α) (l' : List β), l'.map g = l.map f → l'.flatMap g = l.flatMap f
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatMap_cons, h.1, flatMap_of_map_eq f g l l' h.2]

/-- A file keeps its refusals in the expansion. -/
theorem expandFile_refusals {mk : MapKeys} {f g : File} (h : expandFile mk f = .ok g) :
    g.refusals = f.refusals := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ := expandFile_ok h
  exact hr

/-- The expansion keeps the refusals of the files. -/
theorem expandMaps_refusals {q q' : Project} {mk : MapKeys} (h : expandMaps q = .ok (mk, q')) :
    q'.files.flatMap (·.refusals) = q.files.flatMap (·.refusals) := by
  rcases expandMaps_ok h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, he, _, _, _⟩
  · rfl
  · unfold expandProject at he
    cases hf : q.files.mapM (expandFile mk) with
    | error e =>
      rw [hf] at he
      cases he
    | ok fs =>
      rw [hf] at he
      cases he
      exact flatMap_of_map_eq _ _ q.files fs
        (mapM_map_eq (expandFile mk) (·.refusals) (·.refusals)
          (fun _ _ hg => expandFile_refusals hg) q.files fs hf)

/-! ## The check of a claim (M7) -/

/-- THE CHECK OF THE TRACE OF ONE JOB of the pair `(S, C)`: the project of the pair, then the
expansion of its maps, then `checkJobTrace` on the expansion. -/
def checkClaim (p : Project) (S C actual job : String) (trace : List Named) : Res Unit :=
  match selectProject p S C with
  | .error e => .error e
  | .ok q =>
    match expandMaps q with
    | .error e => .error e
    | .ok r => checkJobTrace r.2 actual job trace

/-- THE SOUNDNESS OF THE CHECK OF A CLAIM of the pair `(S, C)`, stated about the MODEL `p`: when
the check accepts the trace,
- `S` is a spec of `p` (or `p` has no spec and `S` is `main`), with no clause that the reference
  does not read (`sp.refusals = []`: a spec with a state `constraint` is refused);
- `C` is a scenario of `p` that `S` runs (or `S` runs none and `C` is its name), and each of its
  bindings names a param of the template;
- the project `q` of the pair keeps `p` (`Keeps`) and has exactly the fair clauses, the action
  constraints and the `allow Deadlock` of `S`;
- the expansion `q'` of the maps of `q` is what `Expands` says (M1 to M6, C2a, C2d);
- THE TRACE IS A PATH OF `q'`: the integer states that the reader rebuilt from the report (not proved)
  give `sts` (`toStates` places them in the layout by name); the first
   is the initial state of `q'`, each next one is a step of the `step` block of `q'` from the one before
  it (a step of `succOf`; the names of the actions are not compared), no state before the last is
  stopped by a failed action constraint, and the end of the trace shows the property of the job
  (`EndFact`: the last state breaks the invariant, the last step breaks the step invariant, the last
  state has the body of the `reach`, a path from the last state or the state before it fails the
  assert, or the last state has no step and `S` allows no deadlock). -/
theorem checkClaim_sound {p : Project} {S C actual job : String} {trace : List Named}
    (h : checkClaim p S C actual job trace = .ok ()) :
    ∃ q sp binds, selectProject p S C = .ok q ∧ findSpec p S = .ok sp ∧ sp.name = S ∧
      (sp ∈ specsOf p ∨ (specsOf p = [] ∧ sp = { name := "main" })) ∧ sp.refusals = [] ∧
      ((∃ sc ∈ scenariosOf p, sc.name = C ∧ runsScenario sp sc = true ∧ binds = sc.values) ∨
       ((scenariosOf p).filter (runsScenario sp) = [] ∧ C = sp.name ∧ paramsOf p = [] ∧
         binds = [])) ∧
      (∀ b ∈ binds, b.1 ∈ paramsOf p) ∧
      Keeps (tmplNames p) (homeOf p S) sp binds p q ∧
      (∀ fl ∈ (closure q q.entry).flatMap (·.fairs), fl ∈ sp.fairs) ∧
      (∀ fl ∈ sp.fairs, fl ∈ (closure q q.entry).flatMap (·.fairs)) ∧
      (∀ E ∈ entryConstraints q, E ∈ sp.constraints) ∧
      (∀ E ∈ sp.constraints, E ∈ entryConstraints q) ∧
      allowsDeadlock q = sp.allowDeadlock ∧
      ∃ mk q', expandMaps q = .ok (mk, q') ∧ Expands q mk q' ∧ projectRefusals q' = [] ∧
      ∃ lay stmts e rf sts, layoutOf q' = .ok lay ∧ stepBlock q' = .ok stmts ∧
        traceTarget { proj := q', lay := lay } actual job = .ok (e, rf) ∧
        (e = .deadlock → allowsDeadlock q' = false) ∧
        toStates lay (statesFor e trace) = .ok sts ∧
        ∃ s0 ns, initState { proj := q', lay := lay } = .ok s0 ∧ sts = s0 :: ns.map (·.1) ∧
          Chain (nodeSys { proj := q', lay := lay } stmts) ((s0, false) :: ns) ∧
          EndFact { proj := q', lay := lay } stmts e rf (lastTwo none (s0, false) ns) := by
  unfold checkClaim at h
  split at h
  · cases h
  · rename_i q hq
    split at h
    · cases h
    · rename_i mkq hx
      obtain ⟨mk, q'⟩ := mkq
      change checkJobTrace q' actual job trace = .ok () at h
      obtain ⟨sp, binds, hsp, hb, hbp, hk⟩ := selectProject_keeps hq
      obtain ⟨sp', hsp', hf1, hc1, hd1, hf2, hc2, hd2, hr⟩ := selectSpec_clauses hq
      rw [hsp] at hsp'
      injection hsp' with hsp'
      subst hsp'
      obtain ⟨hnone, lay, stmts, e, rf, sts, hlay, hst, ht, hdl, hsts, hpath⟩ := checkJobTrace_path h
      have hrefs : sp.refusals = [] := by
        cases hrs : sp.refusals with
        | nil => rfl
        | cons r rest =>
          have hm := refusal_in_project (p := q') (by
            rw [expandMaps_refusals hx]
            exact hr r (by rw [hrs]; exact List.mem_cons_self))
          rw [hnone] at hm
          cases hm
      have hdeq : allowsDeadlock q = sp.allowDeadlock := by
        cases hq' : allowsDeadlock q with
        | true => exact (hd1 hq').symm
        | false =>
          cases hs : sp.allowDeadlock with
          | false => rfl
          | true => rw [hd2 hs] at hq'; cases hq'
      exact ⟨q, sp, binds, hq, hsp, (findSpec_spec hsp).1, (findSpec_spec hsp).2, hrefs,
        findScenario_spec hb, hbp, hk, hf1, hf2, hc1, hc2, hdeq, mk, q', hx, expandMaps_ok hx,
        hnone, lay, stmts, e, rf, sts, hlay, hst, ht, hdl, hsts, hpath⟩

end Talia.Ref
