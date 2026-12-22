import Talia.Ref.Inst

/-!
# The rewrite of `inst` as a function: `flatten`

 The checker does not give an instance its meaning directly: it FLATTENS a project
into one module with no `inst` and no `use` (`src/modules/flatten.rs`). This file is a model
of that rewrite, pass by pass and in the order of the checker:

1. `Term.bp`, `bpFile`: each binder of the template of an instance with the name of a
   declaration of the template gets the name `$local_x` (`binder_names.rs`).
2. `stepNames`, `frameProp`: a step invariant of the template gets its frame,
   `unchanged || P`, BEFORE the names change (`instance_frames.rs`).
3. `Term.fl` with `tmplRen`: each declared name of the template gets the name of the copy,
   `a__n` (`rewrite_names.rs`); with `entryRen`: `a.n` of the owner becomes `a__n`
   (`rewrite_expr.rs`).
4. `tw`, `twProp`, `twInv`: the walk that gives each read of a temporal property its reading
   (`temporal_reads.rs`, `flatten/owner_reads.rs`).
5. `flatten`: the declarations of the entry first, then those of each instance in the
   order of the `inst` lines; each `init` of an instance joins the `init` of the entry
   (`flatten.rs`, `deferred.rs`).

The result is a project with ONE file. Its meaning is `check` of `Inst.lean` with that file
as the entry: the flat side and the reference side use one definition.

What this function holds (stages S1 and S2): plain instances of modules that load no file
and hold no instance. Each other form is refused with a reason that names its stage.
-/

namespace Talia.Ref

/-- Why `flatten` gives no flat project. -/
structure Refusal where
  reason : String
  deriving Repr, BEq, Inhabited

/-- The name of the declaration `x` of the instance `a` in the flat module
(`flatten/planning.rs`, `format!("{}__{}", ..)`). -/
def flatName (a x : String) : String := a ++ "__" ++ x

/-- The name that the binder pass gives (`generated_names.rs`, `local`). -/
def localName (x : String) : String := "$local_" ++ x

/-- The names that a file declares (`binder_names.rs`, the set of the pass). -/
def File.declNames (f : File) : List String :=
  f.states.map (·.name) ++ f.actions.map (·.name) ++ f.props.map (·.name) ++
    f.consts.map (·.1) ++ f.params ++ f.fns.map (·.name) ++ f.deriveds.map (·.1)

/-- Each name that a file declares, its instances and the declarations that the reader
does not read included, in the order of `declsNamed`. -/
def File.allNames (f : File) : List String :=
  f.states.map (·.name) ++ f.consts.map (·.1) ++ f.params ++ f.actions.map (·.name) ++
    f.fns.map (·.name) ++ f.deriveds.map (·.1) ++ f.props.map (·.name) ++
    f.insts.map (·.name) ++ f.unread.map (·.1)

/-- The new name of a binder: `$local_x` when a declaration has the name `x`
(`binder_names.rs`, `rename`). -/
def bName (ds : List String) (x : String) : String := if ds.contains x then localName x else x

/-! ## Pass 1: the binders of a template (`binder_names.rs`) -/

/-- The binder pass in an index or an argument. -/
def Atom.bp (β : String → String) (bs : List String) : Atom → Atom
  | .int v => .int v
  | .name x => if bs.contains x then .name (β x) else .name x

/-- The binder pass in one step of a path. -/
def Seg.bp (β : String → String) (bs : List String) : Seg → Seg
  | ⟨nm, none⟩ => ⟨nm, none⟩
  | ⟨nm, some a⟩ => ⟨nm, some (a.bp β bs)⟩

/-- THE BINDER PASS on a term. `bs` holds the bound names. A binder gets its new name, and
a use that the checker reads from the scope follows it. A use that the checker reads from
the declaration (a primed name, the name of a call, the operand of `enabled`) keeps its
name. -/
def Term.bp (β : String → String) : List String → Term → Term
  | bs, .ref path x primed =>
    if path.isEmpty && !primed && bs.contains x then .ref [] (β x) false
    else .ref (path.map (Seg.bp β bs)) x primed
  | bs, .call path x args => .call (path.map (Seg.bp β bs)) x (args.map (Atom.bp β bs))
  | bs, .enabled path x args => .enabled (path.map (Seg.bp β bs)) x (args.map (Atom.bp β bs))
  | bs, .un op a => .un op (a.bp β bs)
  | bs, .bin op a b => .bin op (a.bp β bs) (b.bp β bs)
  | bs, .ite c a b => .ite (c.bp β bs) (a.bp β bs) (b.bp β bs)
  | bs, .letE x v b => .letE (β x) (v.bp β bs) (b.bp β (x :: bs))
  | bs, .range lo hi => .range (lo.bp β bs) (hi.bp β bs)
  | bs, .setCons e r => .setCons (e.bp β bs) (r.bp β bs)
  | bs, .quant all x dom body => .quant all (β x) (dom.bp β bs) (body.bp β (x :: bs))
  | _, .int v => .int v
  | _, .bool b => .bool b
  | _, .setNil => .setNil
  | _, .refuse r => .refuse r
  | _, .unreachable r => .unreachable r

/-- The bound names after a statement: a `let` binds its name for the rest of the list. -/
def bindAfter (bs : List String) : Stmt → List String
  | .letS x _ => x :: bs
  | _ => bs

mutual

/-- The binder pass on one statement. -/
def bpStmt (β : String → String) (bs : List String) : Stmt → Stmt
  | .require e => .require (e.bp β bs)
  | .assert nm e => .assert nm (e.bp β bs)
  | .letS x e => .letS (β x) (e.bp β bs)
  | .next ws => .next (ws.map (fun w => (w.1, w.2.bp β bs)))
  | .call path a args => .call (path.map (Seg.bp β bs)) a (args.map (Atom.bp β bs))
  | .choose alts => .choose (bpAlts β bs alts)
  | .chooseIn x dom body => .chooseIn (β x) (dom.bp β bs) (bpStmts β (x :: bs) body)
  | .refuse r => .refuse r

/-- The binder pass on the alternatives of a `choose`. -/
def bpAlts (β : String → String) (bs : List String) : List Stmt → List Stmt
  | [] => []
  | a :: rest => bpStmt β bs a :: bpAlts β bs rest

/-- The binder pass on a list of statements. -/
def bpStmts (β : String → String) (bs : List String) : List Stmt → List Stmt
  | [] => []
  | st :: rest => bpStmt β bs st :: bpStmts β (bindAfter bs st) rest

end

/-- The binder pass on an action: its parameters are binders. -/
def bpAction (β : String → String) (a : Action) : Action :=
  { name := a.name, params := a.params.map β, body := bpStmts β a.params a.body }

/-- The binder pass on a property. -/
def bpProp (β : String → String) (p : Property) : Property :=
  { p with body := p.body.bp β [], goal := p.goal.bp β [] }

/-- THE BINDER PASS on the file of a template (`rename_template_binders`). -/
def bpFile (f : File) : File :=
  let β := bName f.declNames
  { f with
    consts := f.consts.map (fun c => (c.1, c.2.bp β []))
    states := f.states.map (fun d =>
      { d with range := d.range.map (fun r => (r.1.bp β [], r.2.bp β [])) })
    init := f.init.map (bpStmts β [])
    actions := f.actions.map (bpAction β)
    fns := f.fns.map (fun g =>
      { name := g.name, params := g.params.map β, body := g.body.bp β g.params })
    deriveds := f.deriveds.map (fun d => (d.1, d.2.bp β []))
    props := f.props.map (bpProp β) }

/-! ## Pass 2: the frame of a step invariant (`instance_frames.rs`) -/

/-- A term reads a step: a primed name, or a free name of `steps` (an action or a step
invariant). A bound name is no such read (the fix in the Rust checker).
`scp` is false only in the faulty variant of `Bad.lean`. -/
def stepT (scp : Bool) (steps : List String) : List String → Term → Bool
  | bs, .ref path x primed =>
    primed || (path.isEmpty && !(scp && bs.contains x) && steps.contains x)
  | _, .call path x _ => path.isEmpty && steps.contains x
  | bs, .un _ a => stepT scp steps bs a
  | bs, .bin _ a b => stepT scp steps bs a || stepT scp steps bs b
  | bs, .ite c a b => stepT scp steps bs c || stepT scp steps bs a || stepT scp steps bs b
  | bs, .letE x v b => stepT scp steps bs v || stepT scp steps (x :: bs) b
  | bs, .range lo hi => stepT scp steps bs lo || stepT scp steps bs hi
  | bs, .setCons e r => stepT scp steps bs e || stepT scp steps bs r
  | bs, .quant _ x dom body => stepT scp steps bs dom || stepT scp steps (x :: bs) body
  | _, _ => false

/-- One round of `step_names`: each invariant that reads a step joins the names. -/
def stepRound (scp : Bool) (props : List Property) (steps : List String) : List String :=
  props.foldl (fun acc pr =>
    if pr.kind == .invariant && !acc.contains pr.name && stepT scp acc [] pr.body
    then acc ++ [pr.name] else acc) steps

/-- A function applied `n` times. -/
def iter {α : Type} (g : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter g n (g x)

/-- THE STEP NAMES of a file (`src/check/step_names.rs`): the actions, and each invariant
that reads a step, one round for each link of a chain of reads by name. -/
def stepNames (scp : Bool) (f : File) : List String :=
  iter (stepRound scp f.props) (f.props.length + 1) (f.actions.map (·.name))

/-- `n' == n` for each state: the frame is unchanged (`frame_unchanged`). The checker joins
the equalities from the left and in the order of the names; here the first state is the
outer left operand. -/
def unchOf : List String → Term
  | [] => .bool true
  | [n] => .bin .eq (.ref [] n true) (.ref [] n false)
  | n :: rest => .bin .and (.bin .eq (.ref [] n true) (.ref [] n false)) (unchOf rest)

/-- THE FRAME of a step invariant of an instance: `unchanged || P`, the frame on the left
(`framed_block`). The body is replaced in place: a read of the invariant by name reads the
framed formula. -/
def frameProp (steps states : List String) (p : Property) : Property :=
  if p.kind == .invariant && steps.contains p.name then
    { p with body := .bin .or (unchOf states) p.body }
  else p

/-! ## Pass 3: the names of the copy (`rewrite_names.rs`, `rewrite_expr.rs`) -/

/-- What a free name becomes. `ref` is a read of a name; `callee` is the name of a call, of
`enabled` and of a call statement (`none`: the form is refused); `atom` is a name in an
index or an argument; `target` is a state that `next` writes. -/
structure Ren where
  ref : Path → String → Bool → Term
  callee : Path → String → Option String
  atom : String → Atom
  target : String → String

/-- The rename in an index or an argument. -/
def Atom.fl (r : Ren) (bs : List String) : Atom → Atom
  | .int v => .int v
  | .name x => if bs.contains x then .name x else r.atom x

/-- THE RENAME of the declared names of a term. A bound name stays (`rewrite_names.rs`,
`name`: the locals first). -/
def Term.fl (r : Ren) : List String → Term → Term
  | bs, .ref path x primed =>
    if path.isEmpty && !primed && bs.contains x then .ref [] x false else r.ref path x primed
  | bs, .call path x args =>
    match r.callee path x with
    | some y => .call [] y (args.map (Atom.fl r bs))
    | none => .refuse s!"flatten: the call of {x} is not rewritten at this stage"
  | bs, .enabled path x args =>
    match r.callee path x with
    | some y => .enabled [] y (args.map (Atom.fl r bs))
    | none => .refuse s!"flatten: enabled of {x} is not rewritten at this stage"
  | bs, .un op a => .un op (a.fl r bs)
  | bs, .bin op a b => .bin op (a.fl r bs) (b.fl r bs)
  | bs, .ite c a b => .ite (c.fl r bs) (a.fl r bs) (b.fl r bs)
  | bs, .letE x v b => .letE x (v.fl r bs) (b.fl r (x :: bs))
  | bs, .range lo hi => .range (lo.fl r bs) (hi.fl r bs)
  | bs, .setCons e r' => .setCons (e.fl r bs) (r'.fl r bs)
  | bs, .quant all x dom body => .quant all x (dom.fl r bs) (body.fl r (x :: bs))
  | _, .int v => .int v
  | _, .bool b => .bool b
  | _, .setNil => .setNil
  | _, .refuse rs => .refuse rs
  | _, .unreachable rs => .unreachable rs

mutual

/-- The rename in one statement. -/
def flStmt (r : Ren) (bs : List String) : Stmt → Stmt
  | .require e => .require (e.fl r bs)
  | .assert nm e => .assert (r.target nm) (e.fl r bs)
  | .letS x e => .letS x (e.fl r bs)
  | .next ws => .next (ws.map (fun w => (r.target w.1, w.2.fl r bs)))
  | .call path a args =>
    match r.callee path a with
    | some y => .call [] y (args.map (Atom.fl r bs))
    | none => .refuse s!"flatten: the call of {a} is not rewritten at this stage"
  | .choose alts => .choose (flAlts r bs alts)
  | .chooseIn x dom body => .chooseIn x (dom.fl r bs) (flStmts r (x :: bs) body)
  | .refuse rs => .refuse rs

/-- The rename in the alternatives of a `choose`. -/
def flAlts (r : Ren) (bs : List String) : List Stmt → List Stmt
  | [] => []
  | a :: rest => flStmt r bs a :: flAlts r bs rest

/-- The rename in a list of statements. -/
def flStmts (r : Ren) (bs : List String) : List Stmt → List Stmt
  | [] => []
  | st :: rest => flStmt r bs st :: flStmts r (bindAfter bs st) rest

end

/-- THE NAMES OF A COPY: a declared name `x` of the template of the instance `a` becomes
`a__x`; a param becomes its argument (`rewrite_names.rs:66`). -/
def tmplRen (a : String) (ds : List String) (ps : List (String × Int)) : Ren :=
  { ref := fun path x primed =>
      if path.isEmpty then
        match ps.lookup x with
        | some v => .int v
        | none =>
          if ds.contains x then .ref [] (flatName a x) primed
          else .refuse s!"flatten: unknown name {x} in the module of {a}"
      else .refuse "flatten: an instance path in the module of an instance (stage S3)"
    callee := fun path x =>
      if path.isEmpty then
        if ds.contains x then some (flatName a x)
        else if x == "max" || x == "min" then some x else none
      else none
    atom := fun x =>
      match ps.lookup x with
      | some v => .int v
      | none => if ds.contains x then .name (flatName a x) else .name x
    target := fun x => flatName a x }

/-- One instance as the owner sees it: its name and the declared names of its module. -/
abbrev InstTable := List (String × List String)

/-- THE NAMES OF THE OWNER: `a.x` becomes `a__x` (`rewrite_expr.rs`, `instance_path`); a
name of the entry keeps its name (`symbols.rs:41`). -/
def entryRen (insts : InstTable) : Ren :=
  { ref := fun path x primed =>
      match path with
      | [] => .ref [] x primed
      | [seg] =>
        match seg.index, insts.lookup seg.name with
        | none, some ds =>
          if ds.contains x then .ref [] (flatName seg.name x) primed
          else .refuse s!"flatten: unknown name {seg.name}.{x}"
        | _, _ => .refuse "flatten: a path that is no plain instance of the entry (stages S3, S4)"
      | _ => .refuse "flatten: a path through two instances (stage S3)"
    callee := fun path x =>
      match path with
      | [] => some x
      | [seg] =>
        match seg.index, insts.lookup seg.name with
        | none, some ds => if ds.contains x then some (flatName seg.name x) else none
        | _, _ => none
      | _ => none
    atom := fun x => .name x
    target := fun x => x }

/-! ## Pass 4: the reading in a temporal property (`temporal_reads.rs`)

The walk (`tw`) keeps the place of a formula: `ev` is true when the nearest operator around
it is `eventually`, `neg` is true under an odd count of `!` since that operator. The reading
at a place is ANGLE when `ev != neg`, else FRAMED. -/

/-- The switches of the walk. Each is true in the rewrite of the checker; a faulty variant
of `TemporalBad.lean` drops one or two. -/
structure TSw where
  /-- A binder of a step value with its scope is one step formula (fault 1 without it). -/
  binder : Bool := true
  /-- The temporal properties of the instance get their reading (fault 2 without it). -/
  own : Bool := true
  /-- A test of an action is a step formula (fault 3 without it). -/
  acts : Bool := true
  /-- The test of an action knows the bound names (fault 4 without it and without `binders`). -/
  scope : Bool := true
  /-- The binder pass runs before the walk (fault 6 without it). -/
  binders : Bool := true
  /-- A read by name at an angle place gets the angle reading (fault 9 without it). -/
  angle : Bool := true

/-- The compile error of the checker for a read whose reading the rule does not give
(`temporal_reads.rs`, `STEP_READ_PLACEMENT`): in a temporal property, in an invariant of the
owner and in an action constraint. -/
def stepReadPlacement : String :=
  "a step invariant cannot be read here: a property reads a step invariant of an instance only under !, &&, ||, =>, <=>, all, any, or in an arm of if or case"

/-- The depth bound of the walk, above the depth of the term (`twProp`, `twInvBody`): the
walk goes down one level for each level of the term, and one for each name of a formula of
the owner that it opens. -/
def twFuel : Nat := 100000

/-- What the walk knows (`TemporalReads`). `names`: the framed step invariants. `acts`: the
actions of the template (empty for the entry). `unch`: `unchanged` of the copy (`none` for
the entry: its step is read over the whole model). `frameOf`: `unchanged` of the declaration
of a name. `formulas`: the invariants of the owner that read a step invariant of an instance,
with their bodies. A read at a place with no sign is an error in each walk: in a temporal
property, and since 2026-11-13 in an invariant of the owner too. -/
structure TW where
  names : List String
  acts : List String
  unch : Option Term
  frameOf : String → Option Term
  formulas : List (String × Term)
  sw : TSw

/-- A term reads a step (`reads_step`): a primed value, or a test of an action outside
`enabled`. A bound name is no action. -/
def TW.readsStep (W : TW) (bs : List String) (t : Term) : Bool :=
  stepT W.sw.scope (if W.sw.acts then W.acts else []) bs t

/-- A term reads a name of the list `names`, at any depth (`first_read`, with the list
`TW.reads` of the walk). A bound name is no read. -/
def firstRead (names : List String) : List String → Term → Bool
  | bs, .ref path x _ => path.isEmpty && !bs.contains x && names.contains x
  | bs, .call path x _ => path.isEmpty && !bs.contains x && names.contains x
  | bs, .un _ a => firstRead names bs a
  | bs, .bin _ a b => firstRead names bs a || firstRead names bs b
  | bs, .ite c a b => firstRead names bs c || firstRead names bs a || firstRead names bs b
  | bs, .letE x v b => firstRead names bs v || firstRead names (x :: bs) b
  | bs, .range lo hi => firstRead names bs lo || firstRead names bs hi
  | bs, .setCons e r => firstRead names bs e || firstRead names bs r
  | bs, .quant _ x dom body => firstRead names bs dom || firstRead names (x :: bs) body
  | _, _ => false

/-- THE NAMES WHOSE READING DEPENDS ON THE SIGN OF THE PLACE (`first_read`): a framed step
invariant of the walk (`names`), or the name of a formula of the owner (`formulas`), which
stands for a formula over such names. The test does not ask `inside`. -/
def TW.reads (W : TW) : List String := W.formulas.map (·.1) ++ W.names

/-- THE CAPTURE, only in a faulty variant: with no binder pass, a state name of
the frame that a binder around the place binds is read as the bound value, with its prime
too. -/
def capT (bs : List String) : Term → Term
  | .ref path x primed =>
    if path.isEmpty && bs.contains x then .ref [] x false else .ref path x primed
  | .bin op a b => .bin op (capT bs a) (capT bs b)
  | t => t

/-- `unchanged` as it stands at a place: the formula itself after the binder pass (no binder
has the name of a state); the captured formula in the variant with no binder pass. -/
def TW.frameAt (W : TW) (bs : List String) (u : Term) : Term :=
  if W.sw.binders then u else capT bs u

/-- THE READING OF A STEP FORMULA with no name (`step_formula`): `!unchanged && F` at an
angle place, `unchanged || F` at a framed place. The entry has no `unchanged`: the formula
stays. -/
def TW.stepFormula (W : TW) (bs : List String) (ev neg : Bool) (tm : Term) : Term :=
  match W.unch with
  | some u =>
    if ev != neg then .bin .and (.un .not (W.frameAt bs u)) tm else .bin .or (W.frameAt bs u) tm
  | none => tm

/-- A read at a place that the walk does not follow is an error (`no_read`). -/
def TW.noRead (W : TW) (bs : List String) (tm : Term) : Except String Unit :=
  if firstRead W.reads bs tm then .error stepReadPlacement else .ok ()

/-- A `let` of the block binds a step value: its value reads a step and reads no step
invariant by name (`let_reads_step`). -/
def letChain (W : TW) : List String → Term → Bool
  | bs, .letE x v b => (W.readsStep bs v && !firstRead W.reads bs v) || letChain W (x :: bs) b
  | _, _ => false

/-- A term is a block with a `let`. -/
def isLet : Term → Bool
  | .letE _ _ _ => true
  | _ => false

/-- THE WALK (`TemporalReads::expr`, `block`): each read of the body of a temporal property
gets its reading. `inside` holds the names of the formulas of the owner that the walk is
inside; `bs` the bound names; `ev` and `neg` the place. -/
def tw (W : TW) : Nat → List String → List String → Bool → Bool → Term → Except String Term
  | 0, _, _, _, _, _ => .error "flatten: a formula is too deep for the walk"
  | n + 1, inside, bs, ev, neg, tm =>
    let other : Except String Term := do
      W.noRead bs tm
      if !firstRead W.reads bs tm && W.readsStep bs tm then pure (W.stepFormula bs ev neg tm)
      else pure tm
    let sides (different : Bool) (a b : Term) : Except String Term :=
      if !firstRead W.reads bs a && !firstRead W.reads bs b then
        (if W.readsStep bs tm then pure (W.stepFormula bs ev neg tm) else pure tm)
      else do
        let l ← tw W n inside bs ev neg a
        let r ← tw W n inside bs ev neg b
        let ln ← tw W n inside bs ev (!neg) a
        let rn ← tw W n inside bs ev (!neg) b
        if different then
          pure (.bin .or (.bin .and l (.un .not rn)) (.bin .and (.un .not ln) r))
        else pure (.bin .or (.bin .and l r) (.bin .and (.un .not ln) (.un .not rn)))
    match tm with
    | .ref path x primed =>
      if path.isEmpty && !primed && !bs.contains x then
        match (if ev != neg && !inside.contains x then W.formulas.lookup x else none) with
        | some body =>
          if isLet body || (freeNames [] body).any bs.contains then .error stepReadPlacement
          else tw W n (x :: inside) bs ev neg body
        | none =>
          if (W.formulas.lookup x).isSome then pure tm
          else if W.names.contains x then
            if ev != neg && W.sw.angle then
              match W.frameOf x with
              | some u => pure (.bin .and (.un .not (W.frameAt bs u)) tm)
              | none => .error stepReadPlacement
            else pure tm
          else other
      else other
    | .call path x _ =>
      if path.isEmpty && !bs.contains x && W.names.contains x then .error stepReadPlacement
      else other
    | .letE x v b =>
      if W.unch.isSome && W.sw.binder && letChain W bs tm then pure (W.stepFormula bs ev neg tm)
      else do
        W.noRead bs v
        let b' ← tw W n inside (x :: bs) ev neg b
        pure (.letE x v b')
    | .quant all x dom body => do
      W.noRead bs dom
      if W.unch.isSome && W.sw.binder && W.readsStep bs dom then
        pure (W.stepFormula bs ev neg tm)
      else do
        let b' ← tw W n inside (x :: bs) ev neg body
        pure (.quant all x dom b')
    | .ite c a b => do
      W.noRead bs c
      if W.unch.isSome && W.sw.binder && W.readsStep bs c then
        pure (W.stepFormula bs ev neg tm)
      else do
        let a' ← tw W n inside bs ev neg a
        let b' ← tw W n inside bs ev neg b
        pure (.ite c a' b')
    | .un .not a => do
      let a' ← tw W n inside bs ev (!neg) a
      pure (.un .not a')
    | .bin .and a b => do
      let a' ← tw W n inside bs ev neg a
      let b' ← tw W n inside bs ev neg b
      pure (.bin .and a' b')
    | .bin .or a b => do
      let a' ← tw W n inside bs ev neg a
      let b' ← tw W n inside bs ev neg b
      pure (.bin .or a' b')
    | .bin .imp a b => do
      let a' ← tw W n inside bs ev (!neg) a
      let b' ← tw W n inside bs ev neg b
      pure (.bin .imp a' b')
    | .bin .iff a b => sides false a b
    | .bin .eq a b => sides false a b
    | .bin .ne a b => sides true a b
    | _ => other

/-- The depth of a term: the count of levels below its head. -/
def Term.depth : Term → Nat
  | .un _ a => a.depth + 1
  | .bin _ a b => max a.depth b.depth + 1
  | .ite c a b => max c.depth (max a.depth b.depth) + 1
  | .letE _ v b => max v.depth b.depth + 1
  | .range lo hi => max lo.depth hi.depth + 1
  | .setCons e r => max e.depth r.depth + 1
  | .quant _ _ dom body => max dom.depth body.depth + 1
  | _ => 0

/-- The walk on a temporal property (`TemporalReads::property`). An error of the walk is a
compile error of the checker; here the property is refused with its text. -/
def twProp (W : TW) (p : Property) : Property :=
  match p.kind with
  | .temporal sh =>
    let pl := shapePlace sh
    match tw W (twFuel + p.body.depth) [] [] pl.1.1 pl.1.2 p.body,
        tw W (twFuel + p.goal.depth) [] [] pl.2.1 pl.2.2 p.goal with
    | .ok b, .ok g => { p with body := b, goal := g }
    | .error r, _ => { p with kind := .refused r }
    | _, .error r => { p with kind := .refused r }
  | _ => p

/-- The walk on the body of an invariant of the owner (`TemporalReads::invariant`, `block`):
the value of each `let` of the block is a place with no sign (`no_read`), its name is bound, and the value of the block is read as under `always`. -/
def twInvBody (W : TW) : List String → Term → Except String Term
  | bs, .letE x v b => do
    W.noRead bs v
    let b' ← twInvBody W (x :: bs) b
    pure (.letE x v b')
  | bs, t => tw W (twFuel + t.depth) [] bs false false t

/-- THE VALUE OF A LET OF AN INVARIANT OF THE OWNER IS TESTED: a top-level `let` whose value reads a step invariant of an instance by name is the
placement refusal, as `let x = q` then `!x`. -/
theorem twInvBody_letRead (W : TW) (bs : List String) (x : String) (v b : Term)
    (h : firstRead W.reads bs v = true) :
    twInvBody W bs (.letE x v b) = .error stepReadPlacement := by
  simp only [twInvBody, TW.noRead, h] <;> rfl

/-- The walk on an invariant of the owner. -/
def twInv (W : TW) (p : Property) : Property :=
  match twInvBody W [] p.body with
  | .ok b => { p with body := b }
  | .error r => { p with kind := .refused r }

/-- The framed step invariants of a file (`framed_step_invariants`). -/
def framedNames (scp : Bool) (m1 : File) : List String :=
  let steps := stepNames scp m1
  (m1.props.filter (fun p => p.kind == .invariant && steps.contains p.name)).map (·.name)

/-- What the walk knows for the template of an instance (`read_own_step_invariants`): the
names before the rename. -/
def copyTW (scp : Bool) (sw : TSw) (m1 : File) : TW :=
  let u := unchOf (m1.states.map (·.name))
  { names := framedNames scp m1, acts := m1.actions.map (·.name), unch := some u
    frameOf := fun _ => some u, formulas := [], sw := sw }

/-! ## The file of one instance -/

/-- THE FILE OF ONE INSTANCE (`instantiate`, `frame_step_invariants`): the file of a template
after the binder pass, the frames, the walk of each temporal property (before the rename)
and the rename: the declarations of the copy `a`. `scp` is false only in a faulty variant of
`Bad.lean`; `sw` holds the switches of the walk and of the binder pass (`sw.binders`). -/
def instFile (scp : Bool) (sw : TSw) (a : String) (ps : List (String × Int)) (m : File) :
    File :=
  let ds := m.declNames
  let m1 := if sw.binders then bpFile m else m
  let steps := stepNames scp m1
  let states := m1.states.map (·.name)
  let r := tmplRen a ds ps
  let W := copyTW scp sw m1
  { name := a
    consts := m1.consts.map (fun c => (flatName a c.1, c.2.fl r []))
    states := m1.states.map (fun d =>
      { name := flatName a d.name, range := d.range.map (fun rg => (rg.1.fl r [], rg.2.fl r [])), kind := d.kind })
    init := m1.init.map (flStmts r [])
    actions := m1.actions.map (fun act =>
      { name := flatName a act.name, params := act.params, body := flStmts r act.params act.body })
    fns := m1.fns.map (fun g =>
      { name := flatName a g.name, params := g.params, body := g.body.fl r g.params })
    deriveds := m1.deriveds.map (fun d => (flatName a d.1, d.2.fl r []))
    props := m1.props.map (fun p =>
      match p.kind with
      | .temporal _ =>
        let q := if sw.own then twProp W p else p
        { name := flatName a q.name, kind := q.kind, body := q.body.fl r [],
          goal := q.goal.fl r [] }
      | _ =>
        let q := frameProp steps states p
        { name := flatName a q.name, kind := q.kind, body := q.body.fl r [],
          goal := q.goal.fl r [] }) }

/-! ## The whole rewrite -/

/-- Each binder name of a term. -/
def Term.binders : Term → List String
  | .un _ a => a.binders
  | .bin _ a b => a.binders ++ b.binders
  | .ite c a b => c.binders ++ a.binders ++ b.binders
  | .letE x v b => x :: (v.binders ++ b.binders)
  | .range lo hi => lo.binders ++ hi.binders
  | .setCons e r => e.binders ++ r.binders
  | .quant _ x dom body => x :: (dom.binders ++ body.binders)
  | _ => []

mutual

/-- Each binder name of a statement. -/
def stmtBinders : Stmt → List String
  | .require e => e.binders
  | .assert _ e => e.binders
  | .letS x e => x :: e.binders
  | .next ws => ws.flatMap (fun w => w.2.binders)
  | .call _ _ _ => []
  | .choose alts => stmtsBinders alts
  | .chooseIn x dom body => x :: (dom.binders ++ stmtsBinders body)
  | .refuse _ => []

/-- Each binder name of a list of statements. -/
def stmtsBinders : List Stmt → List String
  | [] => []
  | st :: rest => stmtBinders st ++ stmtsBinders rest

end

/-- Each binder name of a file: of its terms, its statements and its parameters of
actions. -/
def File.binders (f : File) : List String :=
  f.props.flatMap (fun p => p.body.binders ++ p.goal.binders) ++
    f.actions.flatMap (fun a => a.params ++ stmtsBinders a.body) ++
    (f.init.map stmtsBinders).getD [] ++ (f.step.map stmtsBinders).getD [] ++
    f.fns.flatMap (fun g => g.params ++ g.body.binders) ++
    f.consts.flatMap (fun c => c.2.binders) ++ f.deriveds.flatMap (fun d => d.2.binders)

/-- The arguments of an `inst` line as integers: each param of the module is bound one
time, by a literal (`instantiate.rs:69`; the reference reads an argument one time, so a
state as an argument is not rewritten here). -/
def instArgs (i : Inst) (m : File) : Except Refusal (List (String × Int)) := do
  let ps ← i.args.mapM (fun a =>
    match a.2 with
    | .int v => pure (a.1, v)
    | .un .neg (.int v) => pure (a.1, -v)
    | _ => throw (Refusal.mk s!"an argument of {i.name} that is no literal"))
  if m.params.all (fun p => (ps.filter (·.1 == p)).length == 1) &&
      ps.all (fun a => m.params.contains a.1) then pure ps
  else throw ⟨s!"the arguments of {i.name} do not bind each param of {i.module} one time"⟩

/-- One instance of the entry with the file of its module. -/
structure Plan where
  inst : Inst
  file : File
  args : List (String × Int)

/-- The plan of one `inst` line. At this stage the instance is plain, and its module loads
no file and holds no instance. -/
def planOne (p : Project) (i : Inst) : Except Refusal Plan :=
  if i.index.isSome then .error (Refusal.mk s!"{i.name}: an indexed instance (stage S4)")
  else if i.maps.isSome then .error (Refusal.mk s!"{i.name}: an instance with maps (stage S6)")
  else
    match p.files.filter (·.name == i.module) with
    | [m] =>
      if !m.uses.isEmpty then
        .error (Refusal.mk s!"{i.module}: a module that loads a file (stage S3)")
      else if !m.insts.isEmpty then
        .error (Refusal.mk s!"{i.module}: an instance inside a module (stage S3)")
      else if m.states.isEmpty then
        .error (Refusal.mk s!"{i.module} has no state to instantiate")
      else
        match instArgs i m with
        | .error r => .error r
        | .ok args => .ok { inst := i, file := m, args := args }
    | _ => .error (Refusal.mk s!"unknown module {i.module}")

/-- THE PLAN (`flatten/planning.rs`, `plan_instances`): for each `inst` line of the entry,
in order, the file of its module. An entry with an action constraint is refused here: the
model of the rewrite does not walk an action constraint (a limit of the model, not of the
checker;). -/
def plan (p : Project) (e : File) : Except Refusal (List Plan) :=
  if e.constraints.isEmpty then e.insts.mapM (planOne p)
  else .error (Refusal.mk "an action constraint (the model of the rewrite does not walk it)")

/-- AN ACCEPTED PLAN HAS NO ACTION CONSTRAINT: each theorem with `plan p e = .ok plans` (and so
each theorem with `flatten p = .ok q`) speaks of an entry with no action constraint. -/
theorem plan_noConstraint {p : Project} {e : File} {plans : List Plan}
    (h : plan p e = .ok plans) : e.constraints = [] := by
  unfold plan at h
  cases hc : e.constraints with
  | nil => rfl
  | cons E rest =>
    rw [hc] at h
    simp at h

/-- An accepted plan is the plan of each `inst` line. -/
theorem plan_mapM {p : Project} {e : File} {plans : List Plan}
    (h : plan p e = .ok plans) : e.insts.mapM (planOne p) = .ok plans := by
  have hc := plan_noConstraint h
  unfold plan at h
  rw [hc] at h
  simpa only [List.isEmpty_nil, ↓reduceIte] using h

/-- The flat file: the declarations of the entry, then those of each instance in the order
of the `inst` lines; each `init` of an instance joins the `init` of the entry
(`flatten.rs:40`, `deferred.rs`, `merge_initializers`); the `step` block and the `spec` of
the module of an instance are dropped (`instantiate.rs:213`). -/
def assemble (e : File) (e1 : File) (parts : List File) (refusals : List String) : File :=
  let inits := (e1.init.getD []) ++ parts.flatMap (fun f => f.init.getD [])
  { name := e.name
    consts := e1.consts ++ parts.flatMap (·.consts)
    params := e.params
    states := e1.states ++ parts.flatMap (·.states)
    init := if e1.init.isNone && parts.all (·.init.isNone) then none else some inits
    actions := e1.actions ++ parts.flatMap (·.actions)
    fns := e1.fns ++ parts.flatMap (·.fns)
    deriveds := e1.deriveds ++ parts.flatMap (·.deriveds)
    props := e1.props ++ parts.flatMap (·.props)
    step := e1.step
    fairs := e1.fairs
    allowDeadlock := e.allowDeadlock
    specs := e.specs
    unread := e.unread
    refusals := refusals }

/-- One round of the formulas of the owner: an invariant that reads a framed step invariant
of an instance, or a formula, is a formula (`read_instance_step_invariants`). -/
def formRound (names : List String) (props : List Property) (acc : List (String × Term)) :
    List (String × Term) :=
  props.foldl (fun acc p =>
    if p.kind == .invariant && (acc.lookup p.name).isNone &&
        (freeNames [] p.body).any (fun x => names.contains x || (acc.lookup x).isSome)
    then acc ++ [(p.name, p.body)] else acc) acc

/-- What the walk knows for the owner (`read_instance_step_invariants`), in the names of the
flat module: each framed step invariant of each instance with `unchanged` of that instance,
and the formulas of the owner. -/
def ownerTW (scp : Bool) (sw : TSw) (plans : List Plan) (props : List Property) : TW :=
  let frames : List (String × Term) := plans.flatMap (fun pl =>
    let m1 := if sw.binders then bpFile pl.file else pl.file
    let u := unchOf (m1.states.map (fun d => flatName pl.inst.name d.name))
    (framedNames scp m1).map (fun x => (flatName pl.inst.name x, u)))
  let names := frames.map (·.1)
  { names := names, acts := [], unch := none, frameOf := fun x => frames.lookup x
    formulas := iter (formRound names props) (props.length + 1) [], sw := sw }

/-- The property of the entry after the rename of the owner alone. -/
def renProp (r : Ren) (p : Property) : Property :=
  { name := p.name, kind := p.kind, body := p.body.fl r [], goal := p.goal.fl r [] }

/-- THE ENTRY (`flatten/declarations.rs`, `rewrite_declarations`, then
`read_instance_step_invariants`): the rename of the owner; then, when an instance has a
framed step invariant, a temporal property gets the walk, and an invariant gets the walk of
an invariant, strict as the walk of a temporal property.
The entry keeps its binders (`flatten.rs:26`). -/
def entryFile (scp : Bool) (sw : TSw) (plans : List Plan) (e : File) : File :=
  let r := entryRen (plans.map (fun pl => (pl.inst.name, pl.file.declNames)))
  let W := ownerTW scp sw plans (e.props.map (renProp r))
  { e with
    consts := e.consts.map (fun c => (c.1, c.2.fl r []))
    states := e.states.map (fun d =>
      { d with range := d.range.map (fun rg => (rg.1.fl r [], rg.2.fl r [])) })
    init := e.init.map (flStmts r [])
    actions := e.actions.map (fun act => { act with body := flStmts r act.params act.body })
    fns := e.fns.map (fun g => { g with body := g.body.fl r g.params })
    deriveds := e.deriveds.map (fun d => (d.1, d.2.fl r []))
    props := e.props.map (fun p =>
      if W.names.isEmpty then renProp r p
      else
        match p.kind with
        | .temporal _ => twProp W (renProp r p)
        | .invariant => twInv W (renProp r p)
        | _ => renProp r p)
    step := e.step.map (flStmts r [])
    fairs := e.fairs.map (fun f =>
      match f.path with
      | [⟨a, none⟩] => { path := [], name := flatName a f.name, args := f.args }
      | _ => f) }

/-- The checks on the generated names. The checker refuses a user name with `__`
(`resolution.rs:200`) and a user cannot write `$`. Here the RESULT is checked: the names
of the flat file are distinct, the names of the entry and of each template are distinct, and
no binder (after the binder pass) has a name of the flat file or a `$local_` name of a
declaration. -/
def namesOk (e : File) (plans : List Plan) (flat : File) : Bool :=
  decide flat.allNames.Nodup && decide e.allNames.Nodup &&
    plans.all (fun pl =>
      let ds := pl.file.declNames
      decide pl.file.allNames.Nodup &&
        (pl.file.binders ++ ds).all (fun b => !(ds.map localName).contains b) &&
        pl.file.binders.all (fun b => !flat.allNames.contains (bName ds b))) &&
    e.binders.all (fun b => !(plans.flatMap (fun pl =>
      pl.file.declNames.map (flatName pl.inst.name))).contains b) &&
    decide (plans.map (·.inst.name)).Nodup

/-- The flat file of an entry and its plans. -/
def flatOf (scp : Bool) (sw : TSw) (p : Project) (e : File) (plans : List Plan) : File :=
  assemble e (entryFile scp sw plans e)
    (plans.map (fun pl => instFile scp sw pl.inst.name pl.args pl.file))
    (projectRefusals p)

/-- The flat file has no action constraint (`assemble` keeps none; `plan` refuses an entry with
one). -/
theorem flatOf_constraints (scp : Bool) (sw : TSw) (p : Project) (e : File) (plans : List Plan) :
    (flatOf scp sw p e plans).constraints = [] := rfl

/-- THE REWRITE, with its switches: `scp` (the walk of `step_names` knows the bound names)
and `sw` (the binder pass runs, `sw.binders`; the five switches of the walk of a temporal
property). `flatten` has each of them; a faulty variant of `Bad.lean` or of
`TemporalBad.lean` drops one or two. -/
def flattenWith (scp : Bool) (sw : TSw) (p : Project) : Except Refusal Project :=
  match p.files.filter (·.name == p.entry) with
  | [e] =>
    if !e.uses.all (fun u => (e.insts.map (·.module)).contains u.file) then
      .error (Refusal.mk "the entry loads a file that is no module of an instance (stage S3)")
    else
      match plan p e with
      | .error r => .error r
      | .ok plans =>
        if namesOk e plans (flatOf scp sw p e plans) then
          .ok { files := [flatOf scp sw p e plans], entry := e.name }
        else .error (Refusal.mk "a generated name meets another name")
  | _ => .error (Refusal.mk "the project has no entry file, or two")

/-- THE REWRITE OF THE CHECKER, as ONE function: a project with one file, no `inst` and no
`use`; the temporal properties and the reads of the owner have their walk. -/
def flatten (p : Project) : Except Refusal Project := flattenWith true {} p

/-- The name that a report shows for a flat name: `a.x` for `a__x`
(`flatten/planning.rs:177`). -/
def reportNames (p : Project) : List (String × String) :=
  match p.files.filter (·.name == p.entry) with
  | [e] =>
    e.insts.flatMap (fun i =>
      match p.files.filter (·.name == i.module) with
      | [m] => (m.declNames ++ m.actions.flatMap (fun a => assertNames deepFuel a.body)).map
          (fun x => (flatName i.name x, s!"{i.name}.{x}"))
      | _ => [])
  | _ => []

end Talia.Ref
