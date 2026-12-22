import Talia.Ref.Inst

/-!
# The reference: two rules of the language that the reader applies

The test `certificate::reference::tool_lean` found two
places where the reference gave a verdict that the language does not give. Both are rules of
the language text, and the reader applies them before the meaning (`Sem.lean`, `Inst.lean`)
sees the project, so no definition of the meaning and no theorem about it changes.

1. A PRIMED READ IN A `next` VALUE. `docs/reference/language.md` ("Actions, updates, and
   writes"): the writes of one `next` are simultaneous; a bare name reads the state before the
   step and `name'` reads the value after the step; a state that the block does not write is
   preserved; `derived` values: "`name'` uses the value after that step". The order of the
   writes does not matter (`next { o' = c'  c' = c + 1 }` gives `o = c`). Where the text is
   silent, the Rust checker decides, and the reader follows it: a cycle of primed values
   (`x' = y'  y' = x'`, also `x' = x' + 1`) is the compile error "primed state values form a
   cycle", and a primed read outside `next` (in `require`, `let`, `assert`, the domain of
   `choose`) is the compile error "primed state values may be read only inside next or an
   invariant" (measured on 2026-11-16). The reader puts in the place of
   each primed read the value that the block writes (or the unprimed name of a state that it
   does not write, or the body of a derived value with each state read primed), until no
   primed read is left (`resolveWrites`). A cycle, a capture of a name by a binder, or a primed
   read outside `next` becomes a refused statement. `exec` reads a primed name in a `next`
   value on the state before the step; after the reader no such name is left
   (`resolveStmts_clean`), so that rule of `exec` is never used on a project of the reader.

2. A FAIR CLAUSE OF AN ACTION THAT THE STEP REACHES ONLY THROUGH ANOTHER ACTION. `fair(b)` is `WF_vars(B)`, the fairness of the relation of `b`:
   "`fair t` means `t` as the step can take it". The reference matches a fair clause to the
   names of the actions of a step (`fairMatches`). When the step never takes the named action,
   and the action is a plain wrapper (no parameter, a body of one call with literal arguments
   or none), the relation of the wrapper is the relation of the call: the reader names the
   called action in the clause (`resolveFair`). Any other fair clause of an action that the
   step never takes refuses the model: the fairness of its relation is not modelled.
-/

namespace Talia.Ref

/-! ## A primed read in a `next` value -/

/-- A term reads a primed name. -/
def Term.primed : Term → Bool
  | .ref _ _ pr => pr
  | .un _ a => a.primed
  | .bin _ a b => a.primed || b.primed
  | .ite c a b => c.primed || a.primed || b.primed
  | .letE _ v b => v.primed || b.primed
  | .range lo hi => lo.primed || hi.primed
  | .setCons e r => e.primed || r.primed
  | .quant _ _ dom body => dom.primed || body.primed
  | _ => false

/-- Each free read of a name of `names` (a state or a derived value of the template) primed: the
body of a derived value read after the step. -/
def Term.primeNames (names : List String) : List String → Term → Term
  | bs, .ref [] x false =>
    if !bs.contains x && names.contains x then .ref [] x true else .ref [] x false
  | bs, .un o a => .un o (a.primeNames names bs)
  | bs, .bin o a b => .bin o (a.primeNames names bs) (b.primeNames names bs)
  | bs, .ite c a b => .ite (c.primeNames names bs) (a.primeNames names bs) (b.primeNames names bs)
  | bs, .letE x v b => .letE x (v.primeNames names bs) (b.primeNames names (x :: bs))
  | bs, .range lo hi => .range (lo.primeNames names bs) (hi.primeNames names bs)
  | bs, .setCons e r => .setCons (e.primeNames names bs) (r.primeNames names bs)
  | bs, .quant al x dom body =>
    .quant al x (dom.primeNames names bs) (body.primeNames names (x :: bs))
  | _, tm => tm

/-- ONE ROUND of the rule: each primed read of the term is replaced by the value that the block
writes (`ws`), by the body of a derived value (`dv`) with each state read primed, or by the
unprimed name of a state that the block does not write (it is preserved). `none`: a primed read
that the rule does not resolve: a name with a path, a bound name, no state and no derived value,
or a replacement whose free name a binder around the place would capture (`bs`: the binders of
the term, `scope`: the binders of the action). -/
def Term.unprime (ws dv : List (String × Term)) (names scope : List String) :
    List String → Term → Option Term
  | bs, .ref path x pr =>
    if !pr then some (.ref path x pr)
    else if !path.isEmpty || bs.contains x || scope.contains x then none
    else
      match ws.lookup x with
      | some e => if (freeNames [] e).any (fun y => bs.contains y) then none else some e
      | none =>
        match dv.lookup x with
        | some b =>
          let b' := b.primeNames names []
          if (freeNames [] b').any (fun y => bs.contains y || scope.contains y) then none
          else some b'
        | none => if names.contains x then some (.ref [] x false) else none
  | bs, .un o a => (a.unprime ws dv names scope bs).map (.un o)
  | bs, .bin o a b => do
    let a' ← a.unprime ws dv names scope bs
    let b' ← b.unprime ws dv names scope bs
    pure (.bin o a' b')
  | bs, .ite c a b => do
    let c' ← c.unprime ws dv names scope bs
    let a' ← a.unprime ws dv names scope bs
    let b' ← b.unprime ws dv names scope bs
    pure (.ite c' a' b')
  | bs, .letE x v b => do
    let v' ← v.unprime ws dv names scope bs
    let b' ← b.unprime ws dv names scope (x :: bs)
    pure (.letE x v' b')
  | bs, .range lo hi => do
    let lo' ← lo.unprime ws dv names scope bs
    let hi' ← hi.unprime ws dv names scope bs
    pure (.range lo' hi')
  | bs, .setCons e r => do
    let e' ← e.unprime ws dv names scope bs
    let r' ← r.unprime ws dv names scope bs
    pure (.setCons e' r')
  | bs, .quant al x dom body => do
    let dom' ← dom.unprime ws dv names scope bs
    let body' ← body.unprime ws dv names scope (x :: bs)
    pure (.quant al x dom' body')
  | _, tm => some tm

/-- THE WRITES OF ONE `next` with no primed read: rounds of `Term.unprime` until no primed read is
left. With acyclic reads each round removes one level, so the bound (the writes and the derived
values, and one) is enough; a cycle never ends, and `none` stands for it. -/
def resolveWrites (dv : List (String × Term)) (names scope : List String) :
    Nat → List (String × Term) → Option (List (String × Term))
  | 0, ws => if ws.any (fun w => w.2.primed) then none else some ws
  | k + 1, ws =>
    if ws.any (fun w => w.2.primed) then
      match ws.mapM (fun w => (w.2.unprime ws dv names scope []).map (fun e => (w.1, e))) with
      | none => none
      | some ws' => resolveWrites dv names scope k ws'
    else some ws

/-- The text of a refused primed read outside `next` (the compile error of the checker). -/
def primeOutside : String :=
  "a primed read outside next (the checker: primed state values may be read only inside next or an invariant)"

/-- The text of a `next` whose primed reads the rule does not resolve. -/
def primeCycle : String :=
  "a primed read in next that the reader does not resolve (a cycle of primed values, which the checker refuses, or a binder that would capture a name)"

/-- THE STATEMENTS with the rule applied: each `next` with its primed reads resolved, a primed
read outside `next` refused. `scope` holds the binders of the action so far. -/
def resolveStmts (dv : List (String × Term)) (names : List String) :
    Nat → List String → List Stmt → List Stmt
  | 0, _, _ => [.refuse "the statements are too deep for the reader"]
  | _ + 1, _, [] => []
  | n + 1, scope, st :: rest =>
    match st with
    | .require e =>
      (if e.primed then .refuse primeOutside else .require e) :: resolveStmts dv names n scope rest
    | .assert nm e =>
      (if e.primed then .refuse primeOutside else .assert nm e) ::
        resolveStmts dv names n scope rest
    | .letS x e =>
      (if e.primed then .refuse primeOutside else .letS x e) ::
        resolveStmts dv names n (x :: scope) rest
    | .next ws =>
      (match resolveWrites dv names scope (ws.length + dv.length + 1) ws with
       | some ws' => .next ws'
       | none => .refuse primeCycle) :: resolveStmts dv names n scope rest
    | .call path a args => .call path a args :: resolveStmts dv names n scope rest
    | .choose alts => .choose (resolveStmts dv names n scope alts) :: resolveStmts dv names n scope rest
    | .chooseIn x dom body =>
      (if dom.primed then .refuse primeOutside
       else .chooseIn x dom (resolveStmts dv names n (x :: scope) body)) ::
        resolveStmts dv names n scope rest
    | .refuse r => .refuse r :: resolveStmts dv names n scope rest

/-- No `next` of the statements, down to the depth `n`, writes a value with a primed read. -/
def stmtsClean : Nat → List Stmt → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, st :: rest =>
    (match st with
     | .next ws => !ws.any (fun w => w.2.primed)
     | .choose alts => stmtsClean n alts
     | .chooseIn _ _ body => stmtsClean n body
     | _ => true) && stmtsClean n rest

/-- The rounds end with writes that read no primed name. -/
theorem resolveWrites_clean {dv : List (String × Term)} {names scope : List String} :
    ∀ (k : Nat) (ws ws' : List (String × Term)), resolveWrites dv names scope k ws = some ws' →
      ws'.any (fun w => w.2.primed) = false
  | 0, ws, ws', h => by
    simp only [resolveWrites] at h
    split at h
    · cases h
    · rename_i hn
      cases h
      simpa using hn
  | k + 1, ws, ws', h => by
    simp only [resolveWrites] at h
    split at h
    · split at h
      · cases h
      · exact resolveWrites_clean k _ ws' h
    · rename_i hn
      cases h
      simpa using hn

/-- THE RULE LEAVES NO PRIMED READ IN A `next` VALUE: down to the depth of the reader, each `next`
of the result writes values that read no primed name, and below that depth a refused statement
stands. So `exec` never reads a primed name in a `next` value of a project of the reader. -/
theorem resolveStmts_clean (dv : List (String × Term)) (names : List String) :
    ∀ (n : Nat) (scope : List String) (stmts : List Stmt),
      stmtsClean n (resolveStmts dv names n scope stmts) = true
  | 0, _, _ => rfl
  | n + 1, _, [] => rfl
  | n + 1, scope, st :: rest => by
    have ih := resolveStmts_clean dv names n
    cases st with
    | require e =>
      simp only [resolveStmts, stmtsClean, Bool.and_eq_true]
      refine ⟨?_, ih scope rest⟩
      by_cases hp : e.primed = true
      · rw [if_pos hp]
      · rw [if_neg hp]
    | assert nm e =>
      simp only [resolveStmts, stmtsClean, Bool.and_eq_true]
      refine ⟨?_, ih scope rest⟩
      by_cases hp : e.primed = true
      · rw [if_pos hp]
      · rw [if_neg hp]
    | letS x e =>
      simp only [resolveStmts, stmtsClean, Bool.and_eq_true]
      refine ⟨?_, ih (x :: scope) rest⟩
      by_cases hp : e.primed = true
      · rw [if_pos hp]
      · rw [if_neg hp]
    | next ws =>
      simp only [resolveStmts, stmtsClean, Bool.and_eq_true]
      refine ⟨?_, ih scope rest⟩
      cases hw : resolveWrites dv names scope (ws.length + dv.length + 1) ws with
      | none => rfl
      | some ws' =>
        show (!ws'.any (fun w => w.2.primed)) = true
        rw [resolveWrites_clean _ ws ws' hw]
        rfl
    | call path a args =>
      simp only [resolveStmts, stmtsClean, Bool.and_eq_true]
      exact ⟨by trivial, ih scope rest⟩
    | choose alts =>
      simp only [resolveStmts, stmtsClean, Bool.and_eq_true]
      exact ⟨ih scope alts, ih scope rest⟩
    | chooseIn x dom body =>
      simp only [resolveStmts, stmtsClean, Bool.and_eq_true]
      refine ⟨?_, ih scope rest⟩
      by_cases hp : dom.primed = true
      · rw [if_pos hp]
      · rw [if_neg hp]
        exact ih (x :: scope) body
    | refuse r =>
      simp only [resolveStmts, stmtsClean, Bool.and_eq_true]
      exact ⟨by trivial, ih scope rest⟩

/-- The names of the states and of the derived values of the template of a file, and the
derived values. -/
def primeNamesOf (p : Project) (f : File) : List String × List (String × Term) :=
  let tmpl := closure p f.name
  let dv := tmpl.flatMap (·.deriveds)
  ((tmpl.flatMap (·.states)).map (·.name) ++ dv.map (·.1), dv)

/-- An `init` that reads a primed name is refused (the checker: a compile error). -/
def resolveInit (stmts : List Stmt) : List Stmt :=
  if stmts.any (fun st => match st with
      | .next ws => ws.any (fun w => w.2.primed)
      | _ => false) then [.refuse primeOutside]
  else stmts

/-- THE RULE OF A PRIMED READ on each action, `step` block and `init` of each file. -/
def resolvePrimes (p : Project) : Project :=
  { p with files := p.files.map (fun f =>
      let (names, dv) := primeNamesOf p f
      { f with
        actions := f.actions.map (fun a => { a with body := resolveStmts dv names deepFuel a.params a.body })
        step := f.step.map (resolveStmts dv names deepFuel [])
        init := f.init.map resolveInit }) }

/-! ## A fair clause of a wrapper -/

/-- The names of the actions that statements call. -/
def calledIn : Nat → List Stmt → List String
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, st :: rest =>
    (match st with
     | .call _ a _ => [a]
     | .choose alts => calledIn n alts
     | .chooseIn _ _ body => calledIn n body
     | _ => []) ++ calledIn n rest

/-- The actions with a name, in each file. -/
def actionsNamed (p : Project) (a : String) : List Action :=
  p.files.flatMap (fun f => f.actions.filter (·.name == a))

/-- The names that the step can take: the calls of the `step` block of the entry, and the calls
of the actions with those names, until no name is new. -/
def reachCalls (p : Project) : Nat → List String → List String
  | 0, known => known
  | k + 1, known =>
    let more := known.flatMap (fun a => (actionsNamed p a).flatMap (fun act => calledIn deepFuel act.body))
    let next := (known ++ more).eraseDups
    if next.length == known.length then known else reachCalls p k next

/-- The names of the actions that a step of the entry takes. -/
def stepCalls (p : Project) : List String :=
  let start := (closure p p.entry).flatMap (fun f => (f.step.map (calledIn deepFuel)).getD [])
  reachCalls p ((p.files.flatMap (·.actions)).length + 1) start.eraseDups

/-- A PLAIN WRAPPER: the only action with the name has no parameter and a body of one call in
its own module, with literal arguments or none; the call and its arguments. -/
def plainWrapper (p : Project) (a : String) : Option (String × List Atom) :=
  match actionsNamed p a with
  | [act] =>
    if act.params.isEmpty then
      match act.body with
      | [.call [] b args] =>
        if args.all (fun x => match x with
            | .int _ => true
            | .name _ => false) then some (b, args) else none
      | _ => none
    else none
  | _ => none

/-- THE FAIR CLAUSE as the step can take it: a clause of an action that the step takes stays; a
clause of a plain wrapper names the called action (its relation); any other clause is refused. -/
def resolveFair (p : Project) (called : List String) : Nat → Fair → Except String Fair
  | 0, _ => .error "a fair clause with a chain of wrappers that is too long"
  | k + 1, f =>
    if called.contains f.name then .ok f
    else
      match plainWrapper p f.name with
      | some (b, args) =>
        resolveFair p called k { f with name := b, args := if args.isEmpty then f.args else some args }
      | none =>
        .error s!"a fair clause names {f.name}, which no step takes and which is no plain wrapper of an action that a step takes (the fairness of its relation is not modelled)"

/-- THE RULE OF A FAIR CLAUSE on each file of the template of the entry (the fair clauses that
`fairUnits` reads): each clause as the step can take it; a clause that the rule refuses is a
refusal of the model. -/
def resolveFairs (p : Project) : Project :=
  let called := stepCalls p
  let fuel := (p.files.flatMap (·.actions)).length + 1
  let entry := (closure p p.entry).map (·.name)
  { p with files := p.files.map (fun f =>
      if !entry.contains f.name then f else
      let rs := f.fairs.map (resolveFair p called fuel)
      { f with
        fairs := rs.filterMap (fun r => match r with
          | .ok fl => some fl
          | .error _ => none)
        refusals := f.refusals ++ rs.filterMap (fun r => match r with
          | .error e => some e
          | .ok _ => none)
        -- The fair clauses of each spec, with the refusals of that spec (`Select.lean`).
        specDecls := f.specDecls.map (fun sp =>
          let rs := sp.fairs.map (resolveFair p called fuel)
          { sp with
            fairs := rs.filterMap (fun r => match r with
              | .ok fl => some fl
              | .error _ => none)
            refusals := sp.refusals ++ rs.filterMap (fun r => match r with
              | .error e => some e
              | .ok _ => none) }) }) }

end Talia.Ref
