import Talia.Ref.Sem

/-!
# The reference: a module alone and a module under an instance

The meaning of an instance is stated directly. No declaration is renamed and no text is
rewritten.

- A TEMPLATE is a module with each file that it loads (`closure`). A file that only the
  module of an instance loads is no part of the entry.
- A CONTEXT (`Ctx`) is a template at an instance path. The entry is the template of the
  entry file at the empty path. The state of the entry holds one copy of the states of the
  template for each instance path (`slotsOf`); a copy under `maps` has no state of its own:
  its states are read as the mapped values over the states of its owner (`curState`).
- THE MEANING OF A MODULE ALONE AND OF ITS COPY IS ONE FUNCTION: `decls`, `reading`, `exec`
  take a context. The module alone is the context of the entry.
- A step formula has the frame of the context that WRITES it (`reading`, the case `whole`);
  a read by name is the reading of the body in the context that DECLARES it (`reading`, the
  case of a name). For the entry the frame is the whole model.
-/

namespace Talia.Ref

/-- The depth bound of one term. -/
def termFuel : Nat := 100000

/-- The depth bound of names, instances and statements. -/
def deepFuel : Nat := 100000

/-! ## Templates -/

/-- The file with a name. -/
def Project.file? (p : Project) (name : String) : Option File :=
  p.files.find? (·.name == name)

/-- The modules of the instances of the project. -/
def Project.targets (p : Project) : List String :=
  p.files.flatMap (fun f => f.insts.map (·.module))

/-- One file of a round of `closure`: each `use` line that names a new file, and no module
of an instance, adds the file to the names and to the work of the next round. Recursion on
the `use` lines, so that the kernel unfolds it. -/
def closeUses (targets : List String) :
    List Use → List String → List String → List String × List String
  | [], names, work => (names, work)
  | u :: us, names, work =>
    if !names.contains u.file && !targets.contains u.file then
      closeUses targets us (names ++ [u.file]) (u.file :: work)
    else closeUses targets us names work

/-- One round of `closure`: the `use` lines of each file of the work list, in its order. -/
def closeRound (p : Project) (targets : List String) :
    List String → List String → List String → List String × List String
  | [], names, work => (names, work)
  | nm :: cur, names, work =>
    match p.file? nm with
    | none => closeRound p targets cur names work
    | some f =>
      let st := closeUses targets f.uses names work
      closeRound p targets cur st.1 st.2

/-- The rounds of `closure`, one more than the count of files. -/
def closeLoop (p : Project) (targets : List String) :
    Nat → List String → List String → List String
  | 0, names, _ => names
  | n + 1, names, work =>
    let st := closeRound p targets work names []
    closeLoop p targets n st.1 st.2

/-- THE TEMPLATE of a module: the module, and each file that it reaches over `use` lines
without passing the module of an instance. For the entry these are the parts of the outer
model. The search is three structural recursions (`closeLoop`, `closeRound`, `closeUses`)
with the order of the names of the loop that it replaces, so the kernel evaluates the
template of a concrete project. -/
def closure (p : Project) (root : String) : List File :=
  (closeLoop p p.targets (p.files.length + 1) [root] [root]).filterMap p.file?

/-- A declaration with a given name. -/
inductive DeclKind where
  | state (d : StateDecl)
  | const (e : Term)
  | param
  | action (a : Action)
  | fn (f : FnDecl)
  | derived (e : Term)
  | prop (p : Property)
  | inst (i : Inst)
  | unread (kind : String)
  | none
  | clash

/-- Each declaration of a name in the files of a template. -/
def declsNamed (files : List File) (x : String) : List DeclKind :=
  files.flatMap (fun f =>
    (f.states.filter (·.name == x)).map DeclKind.state ++
    (f.consts.filter (·.1 == x)).map (fun c => DeclKind.const c.2) ++
    (f.params.filter (· == x)).map (fun _ => DeclKind.param) ++
    (f.actions.filter (·.name == x)).map DeclKind.action ++
    (f.fns.filter (·.name == x)).map DeclKind.fn ++
    (f.deriveds.filter (·.1 == x)).map (fun d => DeclKind.derived d.2) ++
    (f.props.filter (·.name == x)).map DeclKind.prop ++
    (f.insts.filter (·.name == x)).map DeclKind.inst ++
    (f.unread.filter (·.1 == x)).map (fun o => DeclKind.unread o.2))

/-- The declaration of a name in a template. A name with two declarations is refused. -/
def findDecl (files : List File) (x : String) : DeclKind :=
  match declsNamed files x with
  | [] => .none
  | [d] => d
  | _ => .clash

/-- The template of the instance at a path of instance names, read with no index value.
A first name that is a file of the template (`base.go`) is the template itself. -/
def tmplAt (p : Project) (files : List File) : List String → Option (List File)
  | [] => some files
  | nm :: rest =>
    match findDecl files nm with
    | .inst i => tmplAt p (closure p i.module) rest
    | _ => if files.any (·.name == nm) then tmplAt p files rest else none

/-- The declaration that a written name reads, by the templates alone. -/
def lookupStatic (p : Project) (files : List File) (path : Path) (x : String) : DeclKind :=
  match tmplAt p files (path.map (·.name)) with
  | some fs => findDecl fs x
  | none => .none

/-- A term READS A STEP IN ITS OWN TEXT: it reads a primed value or tests an action. `bs`
holds the bound names: a bound name is a value, no action. -/
def primT (p : Project) (files : List File) : List String → Term → Bool
  | bs, .ref path x primed =>
    primed ||
      (if path.isEmpty && bs.contains x then false
       else match lookupStatic p files path x with
         | .action _ => true
         | _ => false)
  | _, .call path x _ =>
    (match lookupStatic p files path x with
     | .action _ => true
     | _ => false)
  | bs, .un _ a => primT p files bs a
  | bs, .bin _ a b => primT p files bs a || primT p files bs b
  | bs, .ite c a b => primT p files bs c || primT p files bs a || primT p files bs b
  | bs, .letE x v b => primT p files bs v || primT p files (x :: bs) b
  | bs, .range lo hi => primT p files bs lo || primT p files bs hi
  | bs, .setCons e r => primT p files bs e || primT p files bs r
  | bs, .quant _ x dom body => primT p files bs dom || primT p files (x :: bs) body
  | _, _ => false

/-- A term READS A STEP INVARIANT BY NAME, directly or through the body of an invariant
that it reads by name. -/
def namedT (p : Project) : Nat → List File → List String → Term → Bool
  | 0, _, _, _ => false
  | n + 1, files, bs, tm =>
    match tm with
    | .ref path x primed =>
      if primed || (path.isEmpty && bs.contains x) then false
      else
        match lookupStatic p files path x with
        | .prop pr =>
          match pr.kind, tmplAt p files (path.map (·.name)) with
          | .invariant, some fs => primT p fs [] pr.body || namedT p n fs [] pr.body
          | _, _ => false
        | _ => false
    | .un _ a => namedT p n files bs a
    | .bin _ a b => namedT p n files bs a || namedT p n files bs b
    | .ite c a b => namedT p n files bs c || namedT p n files bs a || namedT p n files bs b
    | .letE x v b => namedT p n files bs v || namedT p n files (x :: bs) b
    | .range lo hi => namedT p n files bs lo || namedT p n files bs hi
    | .setCons e r => namedT p n files bs e || namedT p n files bs r
    | .quant _ x dom body => namedT p n files bs dom || namedT p n files (x :: bs) body
    | _ => false

/-- The body of an invariant is a step formula: the invariant is a step invariant. -/
def isStep (p : Project) (files : List File) (tm : Term) : Bool :=
  primT p files [] tm || namedT p deepFuel files [] tm

/-- In the scope of a binder of a step value, each read of a step invariant by name is a
read of an invariant of the same template whose body reads no other name: then the read
has the frame of the scope, and "its declaration" has one meaning. Any other read there is refused: the checker does not decide it. -/
def atomOk (p : Project) (files : List File) : List String → Term → Bool
  | bs, .ref path x primed =>
    if primed || (path.isEmpty && bs.contains x) then true
    else
      match lookupStatic p files path x with
      | .prop pr =>
        match pr.kind with
        | .invariant =>
          if isStep p ((tmplAt p files (path.map (·.name))).getD files) pr.body then
            path.isEmpty && !namedT p deepFuel files [] pr.body
          else true
        | _ => true
      | _ => true
  | bs, .un _ a => atomOk p files bs a
  | bs, .bin _ a b => atomOk p files bs a && atomOk p files bs b
  | bs, .ite c a b => atomOk p files bs c && atomOk p files bs a && atomOk p files bs b
  | bs, .letE x v b => atomOk p files bs v && atomOk p files (x :: bs) b
  | bs, .range lo hi => atomOk p files bs lo && atomOk p files bs hi
  | bs, .setCons e r => atomOk p files bs e && atomOk p files bs r
  | bs, .quant _ x dom body => atomOk p files bs dom && atomOk p files (x :: bs) body
  | _, _ => true

/-- A LATER `let` OF A CHAIN BINDS A STEP VALUE: in the chain `let x1 = v1 ... let xk = vk
body` (the term after the first `let`), a value reads a step in its own text and reads no step
invariant by name (`temporal_reads.rs`, `let_reads_step`). -/
def letStep (p : Project) (files : List File) : List String → Term → Bool
  | bs, .letE x v b =>
    (primT p files bs v && !namedT p deepFuel files bs v) || letStep p files (x :: bs) b
  | _, _ => false

/-- A path of instance names passes through an instance: the name that it reads is a
declaration of another copy. A first name that is a file of the template is the template
itself. -/
def instAt (files : List File) : List String → Bool
  | [] => false
  | nm :: rest =>
    match findDecl files nm with
    | .inst _ => true
    | _ => files.any (·.name == nm) && instAt files rest

/-- A term READS A STEP INVARIANT OF AN INSTANCE (`a.P`, by a path through an instance),
directly or through the body of an invariant of its own template that it reads by name
(`invariant r { q }` with `invariant q { a.P }`). A bound name is no read. -/
def ownerT (p : Project) : Nat → List File → List String → Term → Bool
  | 0, _, _, _ => false
  | n + 1, files, bs, tm =>
    match tm with
    | .ref path x primed =>
      if primed || (path.isEmpty && bs.contains x) then false
      else
        match lookupStatic p files path x with
        | .prop pr =>
          match pr.kind, tmplAt p files (path.map (·.name)) with
          | .invariant, some fs =>
            if instAt files (path.map (·.name)) then
              primT p fs [] pr.body || namedT p n fs [] pr.body
            else ownerT p n fs [] pr.body
          | _, _ => false
        | _ => false
    | .un _ a => ownerT p n files bs a
    | .bin _ a b => ownerT p n files bs a || ownerT p n files bs b
    | .ite c a b => ownerT p n files bs c || ownerT p n files bs a || ownerT p n files bs b
    | .letE x v b => ownerT p n files bs v || ownerT p n files (x :: bs) b
    | .range lo hi => ownerT p n files bs lo || ownerT p n files bs hi
    | .setCons e r => ownerT p n files bs e || ownerT p n files bs r
    | .quant _ x dom body => ownerT p n files bs dom || ownerT p n files (x :: bs) body
    | _ => false

/-- The body of an invariant is A FORMULA OVER READS of the owner: it reads a step invariant
by name, and one such read is a read of a step invariant of an instance. -/
def formulaT (p : Project) (files : List File) (tm : Term) : Bool :=
  namedT p deepFuel files [] tm && ownerT p deepFuel files [] tm

/-! ## Contexts -/

/-- A template at an instance path. `owner`, `mapScope` and `maps` are set for a copy: the
context that declares the instance, the value of the index binder, and the mapping of an
instance with `maps`. -/
inductive Ctx where
  | mk (path : IPath) (files : List File) (params : List (String × Int))
      (owner : Option Ctx) (mapScope : Scope) (maps : Option (List (String × Term)))

/-- The instance path. -/
def Ctx.path : Ctx → IPath
  | .mk p _ _ _ _ _ => p

/-- The files of the template. -/
def Ctx.files : Ctx → List File
  | .mk _ f _ _ _ _ => f

/-- The values of the params. -/
def Ctx.params : Ctx → List (String × Int)
  | .mk _ _ ps _ _ _ => ps

/-- The context that declares the instance. -/
def Ctx.owner : Ctx → Option Ctx
  | .mk _ _ _ o _ _ => o

/-- The value of the index binder, for the terms of the `inst` line. -/
def Ctx.mapScope : Ctx → Scope
  | .mk _ _ _ _ sc _ => sc

/-- The mapping of an instance with `maps`. -/
def Ctx.maps : Ctx → Option (List (String × Term))
  | .mk _ _ _ _ _ m => m

/-- The declaration of a name in the template of a context. -/
def Ctx.find (c : Ctx) (x : String) : DeclKind := findDecl c.files x

/-- The states of the template. -/
def Ctx.states (c : Ctx) : List StateDecl := c.files.flatMap (·.states)

/-- The instances that the template declares. -/
def Ctx.insts (c : Ctx) : List Inst := c.files.flatMap (·.insts)

/-- The context of the entry: the module alone. -/
def entryCtx (p : Project) : Ctx := .mk [] (closure p p.entry) [] none [] none

/-- The place of each state variable in the state of the entry. -/
abbrev Layout := List (IPath × String)

/-- A project with the layout of its state. -/
structure World where
  proj : Project
  lay : Layout

/-- An instance path as a report shows it: `os[1].c`. -/
def showPath : IPath → String
  | [] => ""
  | [(nm, none)] => nm
  | [(nm, some i)] => s!"{nm}[{i}]"
  | (nm, none) :: rest => s!"{nm}.{showPath rest}"
  | (nm, some i) :: rest => s!"{nm}[{i}].{showPath rest}"

/-- The name of a property or an assert of an instance, with each index. -/
def fullName (path : IPath) (x : String) : String :=
  if path.isEmpty then x else s!"{showPath path}.{x}"

/-- The writes of one step, one after the other: `t` is the state so far and `done` holds the
places that are written. -/
def applyLoop (lay : Layout) : List (IPath × String × Int) → St → List Nat → Res St
  | [], t, _ => pure t
  | wr :: rest, t, done =>
    match lay.findIdx? (· == (wr.1, wr.2.1)) with
    | some i =>
      if done.contains i then throw s!"fault: two writes to {fullName wr.1 wr.2.1} in one step"
      else if i ≥ t.size then throw "refused: a write where no state exists"
      else applyLoop lay rest (t.set! i wr.2.2) (i :: done)
    | none =>
      throw s!"refused: a step writes {fullName wr.1 wr.2.1}, which has no state of its own (an instance with maps takes no step)"

/-- The states after a list of writes. A second write to one state is a fault. The loop is
a structural recursion (`applyLoop`), so a proof can follow it. -/
def applyWrites (lay : Layout) (s : St) (writes : List (IPath × String × Int)) : Res St :=
  applyLoop lay writes s []

/-- One path through an action or the `step` block: whether each `require` held, the
writes, the names of the actions on the path, and each assert with its truth. An assert
keeps its result when a later `require` fails. -/
structure Part where
  alive : Bool := true
  writes : List (IPath × String × Int) := []
  labels : List Label := []
  events : List (String × Bool) := []

/-- Each mapping of an instance with `maps` is a state of its owner: then the guard of an
action decides `enabled` (Lean `Enabled.lean`, `MapOnto`). -/
def mapsAreStates (c : Ctx) : Bool :=
  match c.maps, c.owner with
  | some entries, some o =>
    entries.all (fun e =>
      match e.2 with
      | .ref [] y false =>
        (c.mapScope.lookup y).isNone &&
          (match o.find y with
           | .state d => d.range.isNone
           | _ => false)
      | _ => false)
  | _, _ => true

mutual

/-- THE DECLARATIONS OF A CONTEXT, for the evaluator. -/
def decls (w : World) : Nat → Ctx → Decls
  | 0, _ =>
    { declared := fun _ => false
      read := fun _ _ _ _ _ => throw "depth: the names are too deep"
      test := fun _ _ _ _ _ => throw "depth: the names are too deep"
      enabled := fun _ _ _ _ => throw "depth: the names are too deep" }
  | n + 1, c =>
    { declared := fun x => !(declsNamed c.files x).isEmpty
      read := fun p x primed s t => readName w n c p x primed s t
      test := fun p x args s t => callName w n c p x args s t
      enabled := fun p x args s => do
        let b ← actionEnabled w n c p x args s
        pure (.bool b) }

/-- THE COPY of a module for one instance, at one index: its template, its params, and for
an instance with `maps` its mapping. -/
def child (w : World) : Nat → Ctx → Inst → Option Int → Res Ctx
  | 0, _, _, _ => throw "depth: the instances are too deep"
  | n + 1, c, i, idx => do
    let sc : Scope ← match i.index, idx with
      | none, none => pure []
      | some (b, dom), some v => do
        let vs ← eval .scopeFirst (decls w n c) termFuel [] #[] #[] dom >>= asSet
        if vs.contains v then pure [(b, Val.int v)]
        else throw s!"fault: the index {v} is outside the index set of {i.name}"
      | none, some _ => throw s!"refused: {i.name} has no index"
      | some _, none => throw s!"refused: {i.name} is read with no index"
    let files := closure w.proj i.module
    if files.isEmpty then throw s!"refused: the module {i.module} is not in the project"
    let declared := files.flatMap (·.params)
    if (i.args.any (fun a => !declared.contains a.1)) then
      throw s!"refused: an argument of {i.name} is no param of its module"
    match w.proj.file? i.module with
    | some f =>
      if declared.any (fun x => !f.params.contains x) then
        throw "refused: a param of a file that the module of an instance loads (not built)"
    | none => pure ()
    let params ← i.args.mapM (fun a => do
      let v ← eval .scopeFirst (decls w n c) termFuel sc #[] #[] a.2 >>= asInt
      pure (a.1, v))
    pure (.mk (c.path ++ [(i.name, idx)]) files params (some c) sc i.maps)

/-- The context of the instance at a path, from a context. -/
def descend (w : World) : Nat → Ctx → IPath → Res Ctx
  | 0, _, _ => throw "depth: the instances are too deep"
  | _ + 1, c, [] => pure c
  | n + 1, c, (nm, idx) :: rest =>
    match c.find nm with
    | .inst i => do
      let c' ← child w n c i idx
      descend w n c' rest
    | _ =>
      if c.files.any (·.name == nm) && idx.isNone then descend w n c rest
      else throw s!"refused: {nm} is not an instance"

/-- THE VALUE OF A STATE of a context in a state of the entry. A plain copy reads its own
place. A copy under `maps` reads the mapped value over the states of its owner. -/
def curState (w : World) : Nat → Ctx → String → St → Res Int
  | 0, _, _, _ => throw "depth: the instances are too deep"
  | n + 1, c, x, s =>
    match c.maps, c.owner with
    | some entries, some o =>
      match entries.lookup x with
      | some e => eval .scopeFirst (decls w n o) termFuel c.mapScope s s e >>= asInt
      | none => throw s!"refused: the state {x} of an instance with maps has no mapping"
    | _, _ =>
      match w.lay.findIdx? (· == (c.path, x)) with
      | some i =>
        match s[i]? with
        | some v => pure v
        | none => throw "refused: a state is read where no state exists"
      | none => throw s!"refused: {fullName c.path x} is no state"

/-- A declared name of a context, read as a value on a step. A step invariant read by name
is its declaration: the framed formula. An action with no
parameter is a test of the action. -/
def readName (w : World) : Nat → Ctx → IPath → String → Bool → St → St → Res Val
  | 0, _, _, _, _, _, _ => throw "depth: the names are too deep"
  | n + 1, c, p, x, primed, s, t =>
    match p with
    | _ :: _ => do
      let c' ← descend w n c p
      readName w n c' [] x primed s t
    | [] =>
      match c.find x with
      | .state d => do
        let v ← curState w n c x (if primed then t else s)
        decodeVal d.kind v
      | .const e =>
        if primed then throw s!"refused: the const {x} is read with a prime"
        else eval .scopeFirst (decls w n c) termFuel [] #[] #[] e
      | .param =>
        match c.params.lookup x with
        | some v => pure (.int v)
        | none => throw s!"refused: the param {x} has no value (a scenario is not read)"
      | .prop pr =>
        if primed then throw s!"refused: the property {x} is read with a prime"
        else
          match pr.kind with
          | .invariant => do
            let b ← (declared w n c pr).rd .framed s t
            pure (.bool b)
          | _ => throw s!"refused: {x} is read by name and is no invariant"
      | .action a =>
        if primed then throw s!"refused: the action {x} is read with a prime"
        else if a.params.isEmpty then do
          let b ← actionTest w n c [] x [] s t
          pure (.bool b)
        else throw s!"refused: a test of the action {x} with no argument (it has parameters)"
      | .derived e =>
        let u := if primed then t else s
        eval .scopeFirst (decls w n c) termFuel [] u u e
      | .fn _ => throw s!"refused: the fn {x} is read as a value"
      | .inst _ => throw s!"refused: the instance {x} is read as a value"
      | .unread k => throw s!"refused: {x} is a {k}, which the reference does not read"
      | .none => throw s!"refused: unknown name {x}"
      | .clash => throw s!"refused: {x} has two declarations in one template"

/-- THE FRAME of a context: the value of each state of the copy, the states of the
instances inside it included; the mapped values for a copy under `maps`; the whole model
for the entry. -/
def frame (w : World) : Nat → Ctx → St → Res Frame
  | 0, _, _ => throw "depth: the instances are too deep"
  | n + 1, c, s =>
    if c.path.isEmpty then pure s.toList
    else do
      let own ← c.states.mapM (fun d => curState w n c d.name s)
      let inner ← c.insts.mapM (fun i => instFrame w n c i s)
      pure (own ++ inner.flatten)

/-- The frame of each copy of one instance. -/
def instFrame (w : World) : Nat → Ctx → Inst → St → Res Frame
  | 0, _, _, _ => throw "depth: the instances are too deep"
  | n + 1, c, i, s =>
    match i.index with
    | none => do
      let c' ← child w n c i none
      frame w n c' s
    | some (_, dom) => do
      let vs ← eval .scopeFirst (decls w n c) termFuel [] #[] #[] dom >>= asSet
      let fs ← vs.mapM (fun v => do
        let c' ← child w n c i (some v)
        frame w n c' s)
      pure fs.flatten

/-- THE READING STRUCTURE of a formula that a context writes. A part that reads no step is
a state formula. A step formula in its own text (a comparison with a primed value, a test
of an action, a binder of a step value with its whole scope) is ONE step formula with the
frame of THIS context: the writer. A `let` chain in which some `let` binds a step value
(`letStep`) is one such binder with its whole scope, the `let`s before it included. A read of an invariant by name is its declaration
(`declared`) in the context that DECLARES it: for a step invariant ONE step formula with
the frame of that context around the whole body. The connectives pass the reading on; `!` and the
left side of `=>` take the other one (`RF.rd`). `A == B`, `A != B` and `A <=> B` with a
side that reads an invariant by name have the reading of both signs (`RF.sides`): each side is
read once at each sign; with no such side the comparison is one step formula. -/
def reading (w : World) : Nat → Ctx → Scope → Term → RF
  | 0, _, _, _ => RF.deep
  | n + 1, c, sc, tm =>
    let bs := sc.map (·.1)
    let D := decls w n c
    let isPrim := primT w.proj c.files bs
    let isNamed := namedT w.proj deepFuel c.files bs
    let whole : RF :=
      .atom (frame w n c) (fun s t => eval .scopeFirst D termFuel sc s t tm >>= asBool)
    let binderAtom : RF :=
      if atomOk w.proj c.files bs tm then whole
      else .refuse "a read by name of a step invariant with another frame, in the scope of a binder of a step value (the reference does not decide it)"
    if !isPrim tm && !isNamed tm then
      .st (fun s => eval .scopeFirst D termFuel sc s s tm >>= asBool)
    else
      match tm with
      | .un .not a => .not (reading w n c sc a)
      | .bin .and a b => .and (reading w n c sc a) (reading w n c sc b)
      | .bin .or a b => .or (reading w n c sc a) (reading w n c sc b)
      | .bin .imp a b => .or (.not (reading w n c sc a)) (reading w n c sc b)
      | .bin .iff a b =>
        if isNamed tm then RF.sides false (reading w n c sc a) (reading w n c sc b) else whole
      | .bin .eq a b =>
        if isNamed tm then RF.sides false (reading w n c sc a) (reading w n c sc b) else whole
      | .bin .ne a b =>
        if isNamed tm then RF.sides true (reading w n c sc a) (reading w n c sc b) else whole
      | .ite cnd a b =>
        if isPrim cnd then binderAtom
        else if isNamed cnd then
          .refuse "a step invariant cannot be read here (the condition of an if)"
        else
          .bind (fun s => eval .scopeFirst D termFuel sc s s cnd)
            (fun v =>
              match v with
              | .bool true => reading w n c sc a
              | .bool false => reading w n c sc b
              | _ => .refuse "fault: a condition is not a Boolean")
      | .letE x v b =>
        if isPrim v || letStep w.proj c.files (x :: bs) b then binderAtom
        else if isNamed v then
          .refuse "a step invariant cannot be read here (the value of a let)"
        else
          .bind (fun s => eval .scopeFirst D termFuel sc s s v)
            (fun val => reading w n c ((x, val) :: sc) b)
      | .quant all x dom body =>
        if isPrim dom then binderAtom
        else if isNamed dom then
          .refuse "a step invariant cannot be read here (the domain of a quantifier)"
        else
          let d := fun (s : St) => eval .scopeFirst D termFuel sc s s dom >>= asSet
          let f := fun (v : Int) => reading w n c ((x, .int v) :: sc) body
          if all then .all d f else .any d f
      | .ref path x false =>
        match lookupStatic w.proj c.files path x with
        | .prop pr =>
          match resolvePath .scopeFirst D sc #[] #[] path with
          | .ok ip =>
            match descend w n c ip with
            | .ok c' => declared w n c' pr
            | .error e => .refuse e
          | .error e => .refuse e
        | _ => whole
      | .call _ _ _ => whole
      | _ =>
        if isNamed tm then .refuse "a step invariant cannot be read here (its sign is not known)"
        else whole

/-- AN INVARIANT AS ITS DECLARATION, read by name or judged as a job. A state invariant is
its body. A step invariant of a context is ONE step formula with the frame of the context
that declares it, around the WHOLE body: framed it is "the copy is unchanged, or P", angle
it is "the copy changed, and P". On a step that leaves the copy unchanged the body is not read: a state part
beside the step part (`n' >= n && n < 5`) is inside the frame. Inside the body the reads are
framed: an invariant is read as under `always`.

An invariant of an OWNER that reads a step invariant of an instance (`formulaT`) is a name
for a formula over reads. Framed, it is its declaration, as above: "the owner is
unchanged, or the body with each read framed". Angle, it is the reading of its body at the
place of the name: each read has the frame of its own instance (`a.P` is "`a` changed, and
`a.P`"). The first part of the `or` is a step formula that is false on each step that
changes the owner: framed it is "the owner is unchanged", angle it is false. -/
def declared (w : World) : Nat → Ctx → Property → RF
  | 0, _, _ => RF.deep
  | n + 1, c, pr =>
    if isStep w.proj c.files pr.body then
      if formulaT w.proj c.files pr.body then
        .or (.atom (frame w n c) (fun _ _ => pure false)) (reading w n c [] pr.body)
      else
      .atom (frame w n c) (fun s t => (reading w n c [] pr.body).rd .framed s t)
    else reading w n c [] pr.body

/-- THE PATHS of a list of statements from a state: an action, or the `step` block. A call
runs the action in the copy that the path names, with its params bound; a `require` that
fails ends the path; an assert is recorded with its truth. -/
def exec (w : World) : Nat → Ctx → Scope → List Stmt → St → Part → Res (List Part)
  | 0, _, _, _, _, _ => throw "depth: the statements are too deep"
  | _ + 1, _, _, [], _, p => pure [p]
  | n + 1, c, sc, stmt :: rest, s, p =>
    if !p.alive then pure [p]
    else
      let D := decls w n c
      match stmt with
      | .require e => do
        let b ← eval .scopeFirst D termFuel sc s s e >>= asBool
        if b then exec w n c sc rest s p else pure [{ p with alive := false }]
      | .assert nm e => do
        let b ← eval .scopeFirst D termFuel sc s s e >>= asBool
        exec w n c sc rest s { p with events := (fullName c.path nm, b) :: p.events }
      | .letS x e => do
        let v ← eval .scopeFirst D termFuel sc s s e
        exec w n c ((x, v) :: sc) rest s p
      | .next ws => do
        let vals ← ws.mapM (fun wr => do
          let k ← match c.find wr.1 with
            | .state d => pure d.kind
            | _ => throw s!"refused: a write to {wr.1}, which is no state of the module"
          let v ← eval .scopeFirst D termFuel sc s s wr.2 >>= encodeVal k
          pure (c.path, wr.1, v))
        exec w n c sc rest s { p with writes := p.writes ++ vals }
      | .call path a args => do
        let ip ← resolvePath .scopeFirst D sc s s path
        let argv ← atomsInt .scopeFirst D sc s s args
        let c' ← descend w n c ip
        match c'.find a with
        | .action act =>
          if act.params.length != argv.length then
            throw s!"refused: a call of {a} with a wrong number of arguments"
          let sc' : Scope := act.params.zip (argv.map Val.int)
          let ps ← exec w n c' sc' act.body s { p with labels := p.labels ++ [(c'.path, a, argv)] }
          let rs ← ps.mapM (fun q => exec w n c sc rest s q)
          pure rs.flatten
        | _ => throw s!"refused: {a} is called and is no action"
      | .choose alts => do
        let pss ← alts.mapM (fun alt => exec w n c sc [alt] s p)
        let rs ← pss.flatten.mapM (fun q => exec w n c sc rest s q)
        pure rs.flatten
      | .chooseIn x dom body => do
        let vs ← eval .scopeFirst D termFuel sc s s dom >>= asSet
        let pss ← vs.mapM (fun v => exec w n c ((x, .int v) :: sc) body s p)
        let rs ← pss.flatten.mapM (fun q => exec w n c sc rest s q)
        pure rs.flatten
      | .refuse r => throw s!"refused: {r}"

/-- A path of an action of a copy gives the step `s -> t`. For a plain copy: `t` is `s`
with the writes, and each other state of the whole model is unchanged. For a copy under `maps`: the relation over the
mapped values of the copy. -/
def stepMatches (w : World) : Nat → Ctx → Part → St → St → Res Bool
  | 0, _, _, _, _ => throw "depth: the instances are too deep"
  | n + 1, c, p, s, t =>
    if c.maps.isSome then
      if p.writes.any (fun wr => wr.1 != c.path) then
        throw "refused: an action of an instance with maps that calls another instance"
      else
        c.states.allM (fun d => do
          let after ← curState w n c d.name t
          match (p.writes.find? (fun wr => wr.2.1 == d.name)) with
          | some wr => pure (after == wr.2.2)
          | none => do
            let before ← curState w n c d.name s
            pure (after == before))
    else do
      let t' ← applyWrites w.lay s p.writes
      pure (t' == t)

/-- A TEST OF AN ACTION on a step: one path of the action gives the step. -/
def actionTest (w : World) : Nat → Ctx → IPath → String → List Int → St → St → Res Bool
  | 0, _, _, _, _, _, _ => throw "depth: the names are too deep"
  | n + 1, c, ip, a, argv, s, t => do
    let c' ← descend w n c ip
    match c'.find a with
    | .action act =>
      if act.params.length != argv.length then
        throw s!"refused: a test of {a} with a wrong number of arguments"
      let sc' : Scope := act.params.zip (argv.map Val.int)
      let ps ← exec w n c' sc' act.body s {}
      (ps.filter (·.alive)).anyM (fun p => stepMatches w n c' p s t)
    | _ => throw s!"refused: {a} is tested and is no action"

/-- A CALL with arguments: the value of a `fn` of the template, the built-in `max` or `min`
when the template declares no such name, else a test of an action. -/
def callName (w : World) : Nat → Ctx → IPath → String → List Int → St → St → Res Val
  | 0, _, _, _, _, _, _ => throw "depth: the names are too deep"
  | n + 1, c, ip, x, argv, s, t => do
    let c' ← descend w n c ip
    match c'.find x with
    | .fn f =>
      if f.params.length != argv.length then
        throw s!"refused: a call of {x} with a wrong number of arguments"
      eval .scopeFirst (decls w n c') termFuel (f.params.zip (argv.map Val.int)) s t f.body
    | .none =>
      match x, argv with
      | "max", [a, b] => pure (.int (max a b))
      | "min", [a, b] => pure (.int (min a b))
      | _, _ => throw s!"refused: unknown name {x} in a call"
    | _ => do
      let b ← actionTest w n c ip x argv s t
      pure (.bool b)

/-- `enabled A`: one path of the action passes each `require`. Under `maps` it is decided only when each mapping is a state of
the owner. -/
def actionEnabled (w : World) : Nat → Ctx → IPath → String → List Int → St → Res Bool
  | 0, _, _, _, _, _ => throw "depth: the names are too deep"
  | n + 1, c, ip, a, argv, s => do
    let c' ← descend w n c ip
    if !mapsAreStates c' then
      throw "refused: enabled of an action of an instance with maps whose mapping is not a state of the owner (the guard does not decide it)"
    match c'.find a with
    | .action act =>
      if act.params.length != argv.length then
        throw s!"refused: enabled of {a} with a wrong number of arguments"
      let sc' : Scope := act.params.zip (argv.map Val.int)
      let ps ← exec w n c' sc' act.body s {}
      pure (ps.any (·.alive))
    | _ => throw s!"refused: enabled of {a}, which is no action"

end

/-! ## The state of the entry, its start and its steps -/

/-- The index values of an instance: one copy with no index, or one per value of its set. -/
def instIndexes (w : World) (c : Ctx) (i : Inst) : Res (List (Option Int)) :=
  match i.index with
  | none => pure [none]
  | some (_, dom) => do
    let vs ← eval .scopeFirst (decls w deepFuel c) termFuel [] #[] #[] dom >>= asSet
    pure (vs.map some)

/-- Each context of the model: the entry, and each copy at each depth. -/
def allCtxs (w : World) : Nat → Ctx → Res (List Ctx)
  | 0, _ => throw "depth: the instances are too deep"
  | n + 1, c => do
    if c.maps.isSome && !c.insts.isEmpty then
      throw "refused: an instance inside a module under maps"
    let inner ← c.insts.mapM (fun i => do
      let idxs ← instIndexes w c i
      let cs ← idxs.mapM (fun ix => child w deepFuel c i ix)
      let ls ← cs.mapM (allCtxs w n)
      pure ls.flatten)
    pure (c :: inner.flatten)

/-- THE LAYOUT: the states of the entry, and one copy of the states of the template for
each plain copy. A copy under `maps` has no place. -/
def layoutOf (p : Project) : Res Layout := do
  let cs ← allCtxs { proj := p, lay := [] } 64 (entryCtx p)
  pure (cs.flatMap (fun c => if c.maps.isSome then [] else c.states.map (fun d => (c.path, d.name))))

/-- The writes of the `init` of a template. An instance keeps the `init` of its module
. -/
def initWrites (c : Ctx) : Res (List (String × Term)) :=
  match c.files.filterMap (·.init) with
  | [] => throw "refused: a template with states and no init"
  | [stmts] =>
    stmts.foldlM (fun acc st =>
      match st with
      | .next ws => pure (acc ++ ws)
      | .refuse r => throw s!"refused: {r}"
      | _ => throw "refused: an init that is not a list of values") []
  | _ => throw "refused: two init blocks in one template"

/-- The kind of the state `x` of a context (`Int` when `x` is no state). -/
def kindIn (c : Ctx) (x : String) : SKind :=
  match c.find x with
  | .state d => d.kind
  | _ => .int

/-- The initial state of the entry. -/
def initState (w : World) : Res St := do
  let cs ← allCtxs w 64 (entryCtx w.proj)
  let vals ← w.lay.mapM (fun slot => do
    match cs.find? (fun c => c.path == slot.1) with
    | none => throw "refused: a state with no context"
    | some c =>
      let ws ← initWrites c
      match ws.lookup slot.2 with
      | some e => eval .scopeFirst (decls w deepFuel c) termFuel [] #[] #[] e >>= encodeVal (kindIn c slot.2)
      | none => throw s!"refused: no initial value for {fullName slot.1 slot.2}")
  pure vals.toArray

/-- The `step` block of the entry. -/
def stepBlock (p : Project) : Res (List Stmt) :=
  match (closure p p.entry).filterMap (·.step) with
  | [] => throw "refused: the entry has no step block"
  | [stmts] => pure stmts
  | _ => throw "refused: two step blocks in the entry"

/-- The action constraints of the entry: the body of each `action constraint` of a file of
its template. -/
def entryConstraints (p : Project) : List Term := (closure p p.entry).flatMap (·.constraints)

/-- THE DECLARATIONS OF A CONTEXT ON A STEP THAT CHANGES NO STATE: those of `decls`, but a read
by name of a step invariant of the context itself (no path) is its body as written on the step.
The checker evaluates such a name as its body (`explore/compiled_eval/calls.rs`, a
`DefinitionKind::Value`); a step invariant of the entry has no frame in its body (the frame of
its job is the rule of the step job). `stutRF` uses it in a binder of a step value, where
`atomOk` lets only such a name stand (its body reads no step invariant by name, so `decls`
reads the body as written). -/
def stutDecls (w : World) (n : Nat) (c : Ctx) : Decls :=
  let D := decls w n c
  { D with
    read := fun p x primed s t =>
      match p, c.find x with
      | [], .prop pr =>
        match pr.kind with
        | .invariant =>
          if !primed && isStep w.proj c.files pr.body then do
            let b ← eval .scopeFirst D termFuel [] s t pr.body >>= asBool
            pure (.bool b)
          else D.read p x primed s t
        | _ => D.read p x primed s t
      | _, _ => D.read p x primed s t }

/-- THE READING OF A FORMULA OF THE ENTRY ON A STEP THAT CHANGES NO STATE (`t = s`), as the
checker evaluates its flat text there (`explore/scenario.rs`, `action_constraint_allows`, on
(s, s)). It is `reading` with two changes. (1) A step part of the entry (a primed name, a test
of an action, a binder of a step value: an atom with the frame of the entry) is its value as
written on the step `(s, s)`: a formula of the one state (`.st`). The framed reading would give
true there (the frame of the entry, the whole state, is unchanged). (2) A read by name of a step
invariant of the entry is the reading of its body here, with no frame of the entry: the checker
evaluates the name as its body, and the name of a formula of the owner as the reading of its
formula. A read of a step invariant of an instance keeps its declaration (`declared`), with the
frame of the instance: on this step the instance is unchanged, so the read is true at its sign
(framed true, angle false), as the sign reading of the checker. The signs, `==`, `!=` and `<=>`
are those of `RF.rd` and `RF.sides`. -/
def stutRF (w : World) : Nat → Ctx → Scope → Term → RF
  | 0, _, _, _ => RF.deep
  | n + 1, c, sc, tm =>
    let bs := sc.map (·.1)
    let D := decls w n c
    let isPrim := primT w.proj c.files bs
    let isNamed := namedT w.proj deepFuel c.files bs
    let whole : RF :=
      .st (fun s => eval .scopeFirst (stutDecls w n c) termFuel sc s s tm >>= asBool)
    let binderAtom : RF :=
      if atomOk w.proj c.files bs tm then whole
      else .refuse "a read by name of a step invariant with another frame, in the scope of a binder of a step value (the reference does not decide it)"
    if !isPrim tm && !isNamed tm then
      .st (fun s => eval .scopeFirst D termFuel sc s s tm >>= asBool)
    else
      match tm with
      | .un .not a => .not (stutRF w n c sc a)
      | .bin .and a b => .and (stutRF w n c sc a) (stutRF w n c sc b)
      | .bin .or a b => .or (stutRF w n c sc a) (stutRF w n c sc b)
      | .bin .imp a b => .or (.not (stutRF w n c sc a)) (stutRF w n c sc b)
      | .bin .iff a b =>
        if isNamed tm then RF.sides false (stutRF w n c sc a) (stutRF w n c sc b) else whole
      | .bin .eq a b =>
        if isNamed tm then RF.sides false (stutRF w n c sc a) (stutRF w n c sc b) else whole
      | .bin .ne a b =>
        if isNamed tm then RF.sides true (stutRF w n c sc a) (stutRF w n c sc b) else whole
      | .ite cnd a b =>
        if isPrim cnd then binderAtom
        else if isNamed cnd then
          .refuse "a step invariant cannot be read here (the condition of an if)"
        else
          .bind (fun s => eval .scopeFirst D termFuel sc s s cnd)
            (fun v =>
              match v with
              | .bool true => stutRF w n c sc a
              | .bool false => stutRF w n c sc b
              | _ => .refuse "fault: a condition is not a Boolean")
      | .letE x v b =>
        if letStep w.proj c.files (x :: bs) b || isPrim v then binderAtom
        else if isNamed v then
          .refuse "a step invariant cannot be read here (the value of a let)"
        else
          .bind (fun s => eval .scopeFirst D termFuel sc s s v)
            (fun val => stutRF w n c ((x, val) :: sc) b)
      | .quant all x dom body =>
        if isPrim dom then binderAtom
        else if isNamed dom then
          .refuse "a step invariant cannot be read here (the domain of a quantifier)"
        else
          let d := fun (s : St) => eval .scopeFirst D termFuel sc s s dom >>= asSet
          let f := fun (v : Int) => stutRF w n c ((x, .int v) :: sc) body
          if all then .all d f else .any d f
      | .ref path x false =>
        match lookupStatic w.proj c.files path x with
        | .prop pr =>
          match resolvePath .scopeFirst D sc #[] #[] path with
          | .ok ip =>
            match descend w n c ip with
            | .ok c' => if c'.path == c.path then stutRF w n c' [] pr.body else declared w n c' pr
            | .error e => .refuse e
          | .error e => .refuse e
        | _ => whole
      | .call _ _ _ => whole
      | _ =>
        if isNamed tm then .refuse "a step invariant cannot be read here (its sign is not known)"
        else whole

/-- ONE ACTION CONSTRAINT ON ONE STEP from `s` to `t` of the entry. The checker
evaluates the flat text on the step (`explore/scenario.rs`, `action_constraint_allows`): a
read `a.P` of an instance is "`a` is unchanged, or `a.P`", and `!a.P` is "`a` is unchanged, or
not `a.P`" (the sign reading); a step part of the entry is read as written.
- A step that changes a state: the reading at the framed place. The frame of the entry is the
  whole state and it changed, so a step part of the entry is read as written.
- A step that changes no state (`t = s`): `stutRF`, the reading on that step (a step part of
  the entry as written on `(s, s)`, a read of an instance at its sign). Before 2026-11-14 (the stutter
  repair), a constraint with a step part of the entry and a read by name was refused there
  (`acStutter`). -/
def acHolds (w : World) (E : Term) (s t : St) : Res Bool :=
  let c := entryCtx w.proj
  if s == t then (stutRF w deepFuel c [] E).rd .framed s t
  else (reading w deepFuel c [] E).rd .framed s t

/-- THE ACTION CONSTRAINTS ON ONE STEP: true when the step fails one of them (in their order;
the checker stops at the first that fails). Then the step is taken and the state that it
reaches is checked and not expanded (the checker: `explore/worker_successor.rs`, `expansion.rs`). -/
def stepStops (w : World) : List Term → St → St → Res Bool
  | [], _, _ => pure false
  | E :: rest, s, t => do
    let b ← acHolds w E s t
    if b then stepStops w rest s t else pure true

/-- THE STEPS of the entry from a state: each path of its `step` block that passes each
`require`; a step that fails an action constraint of the entry has the flag `stop`
(`stepStops`). -/
def succOf (w : World) (stmts : List Stmt) (s : St) : Res Succ := do
  let ps ← exec w deepFuel (entryCtx w.proj) [] stmts s {}
  let outs ← (ps.filter (·.alive)).mapM (fun p => do
    let t ← applyWrites w.lay s p.writes
    let stop ← stepStops w (entryConstraints w.proj) s t
    pure ({ next := t, labels := p.labels, stop := stop } : StepOut))
  pure { outs := outs, events := ps.flatMap (·.events) }

/-! ## The jobs -/

/-- The verdict of a job. -/
inductive Verdict where
  | holds
  | counterexample
  | witness
  | unreachable
  | deadlock
  | refused (reason : String)
  | depth
  deriving Repr, BEq, Inhabited

/-- The word of a verdict in the output. -/
def Verdict.word : Verdict → String
  | .holds => "Holds"
  | .counterexample => "Counterexample"
  | .witness => "Witness"
  | .unreachable => "Unreachable"
  | .deadlock => "Deadlock"
  | .refused r => s!"refused({r})"
  | .depth => "refused(the depth bound of the reference)"

/-- A refusal or a fault as a verdict. A failure for depth (`deepMsgs`) is the verdict
`depth`: no reason that a property kind carries (`PropKind.refused`) gives that verdict. -/
def refusal (e : String) : Verdict :=
  if deepMsgs.contains e then .depth
  else .refused (if e.startsWith "refused: " then (e.drop 9) else e)

/-- A fair clause names a step. An index that is a name stands for each value; a clause
with no argument stands for each argument. A
literal at an index is read only in a clause with arguments, and a free name only in a clause
with none: `projectRefusals` refuses each other form before a clause is matched (`fairErr`,
`fairDeclErr`). -/
def fairMatches (f : Fair) (l : Label) : Bool :=
  f.name == l.2.1 &&
    f.path.length == l.1.length &&
    (f.path.zip l.1).all (fun pr =>
      pr.1.name == pr.2.1 &&
        (match pr.1.index, pr.2.2 with
         | none, none => true
         | some (.int v), some u => v == u
         | some (.name _), some _ => true
         | _, _ => false)) &&
    (match f.args with
     | none => true
     | some as => as.length == l.2.2.length &&
        (as.zip l.2.2).all (fun pr =>
          match pr.1 with
          | .int v => v == pr.2
          | .name _ => true))

/-- The fair actions of the spec: each named step that the graph has, one unit per
instance, index and argument. -/
def fairUnits (p : Project) (g : Graph) : List Label :=
  let fairs := (closure p p.entry).flatMap (·.fairs)
  g.edges.foldl (fun acc e =>
    e.2.2.foldl (fun acc l =>
      if fairs.any (fun f => fairMatches f l) && !acc.contains l then acc ++ [l] else acc) acc) []

/-- What each job reads of the model. -/
structure Model where
  w : World
  g : Graph
  units : List Label
  allowDeadlock : Bool

/-- A deadlock that the spec does not allow turns a result with no finding into the
verdict Deadlock (Lean `Verdict.lean`). -/
def Model.blocked (m : Model) : Bool := !m.allowDeadlock && !m.g.dead.isEmpty

/-- The truth of a reading on each step of the graph and on the stutter step of each
state. -/
def edgeTable (m : Model) (rf : RF) (mode : Mode) : Res (List ((Nat × Nat) × Bool)) := do
  let n := m.g.states.size
  let pairs := (m.g.edges.toList.map (fun e => (e.1, e.2.1))) ++ (List.range n).map (fun i => (i, i))
  let pairs := pairs.eraseDups
  pairs.mapM (fun pr => do
    let b ← rf.rd mode m.g.states[pr.1]! m.g.states[pr.2]!
    pure (pr, b))

/-- The truth of a state formula in each state. -/
def stateTable (m : Model) (rf : RF) : Res (Array Bool) :=
  m.g.states.mapM (fun s => rf.rd .framed s s)

/-- THE VERDICT OF A PROPERTY from its readings: `kind` is its kind, `step` says that its
body reads a step (`goalStep`: the goal of a leads-to), `rf` is the reading of the body (for an
invariant: of its declaration) and `rfGoal` the reading of the goal. The model gives the graph
and the fair actions; no name is read here, so two models with one graph and readings that
agree have one verdict (`Graph.lean`, `verdictOf_agree`).
- A state invariant: the body in each reachable state.
- A step invariant: the framed reading of its declaration (`declared`: "the copy is
  unchanged, or P", the frame around the whole body) on each reachable step that changes a
  state.
- `always { eventually { F } }`: no fair behaviour takes, from some point on, only steps
  where the angle reading of `F` is false. `eventually { always { F } }`: no fair behaviour
  takes infinitely many steps where the framed reading of `F` is false.
- A reach: one reachable state.
A STOPPED NODE (a step that fails an action constraint reached it) is a state of the graph: a
state invariant, a reach, the ranges and `always` of a state formula read it; a step invariant
reads the step into it; it is no dead state; the fair loop leaves it out (`fairLoop`). -/
def verdictOf (m : Model) (kind : PropKind) (step goalStep : Bool) (rf rfGoal : RF) : Verdict :=
  let all := List.range m.g.states.size
  let safe (v : Verdict) : Verdict := if m.blocked then .deadlock else v
  let res : Res Verdict :=
    match kind with
    | .refused r => pure (.refused r)
    | .invariant =>
      if step then do
        let bad ← m.g.edges.toList.anyM (fun e =>
          if m.g.states[e.1]! == m.g.states[e.2.1]! then pure false
          else do
            let b ← rf.rd .framed m.g.states[e.1]! m.g.states[e.2.1]!
            pure (!b))
        pure (if bad then .counterexample else safe .holds)
      else do
        let tb ← stateTable m rf
        pure (if tb.all (fun b => b) then safe .holds else .counterexample)
    | .reach =>
      if step then pure (.refused "a reach that reads a step")
      else do
        let tb ← stateTable m rf
        pure (if tb.any (fun b => b) then .witness else safe .unreachable)
    | .temporal shape =>
      if m.blocked then
        pure (.refused "a temporal property of a model with a deadlock that the spec does not allow")
      else
        match shape with
        | .alwaysEventually => do
          let tb ← edgeTable m rf .angle
          let bad := fairLoop m.g m.units (fun _ => true)
            (fun a b => !((tb.lookup (a, b)).getD true)) none all
          pure (if bad then .counterexample else .holds)
        | .eventuallyAlways => do
          let tb ← edgeTable m rf .framed
          let bad := fairLoop m.g m.units (fun _ => true) (fun _ _ => true)
            (some (fun a b => !((tb.lookup (a, b)).getD true))) all
          pure (if bad then .counterexample else .holds)
        | .always =>
          if step then pure (.refused "a step formula under always alone")
          else do
            let tb ← stateTable m rf
            pure (if tb.all (fun b => b) then .holds else .counterexample)
        | .eventually =>
          if step then pure (.refused "a step formula under eventually alone")
          else do
            let tb ← stateTable m rf
            let bad := fairLoop m.g m.units (fun i => !tb[i]!) (fun _ _ => true) none m.g.inits
            pure (if bad then .counterexample else .holds)
        | .leadsTo =>
          if step || goalStep then
            pure (.refused "a step formula in a leads-to shape")
          else do
            let ta ← stateTable m rf
            let tb ← stateTable m rfGoal
            let starts := all.filter (fun i => ta[i]! && !tb[i]!)
            let bad := fairLoop m.g m.units (fun i => !tb[i]!) (fun _ _ => true) none starts
            pure (if bad then .counterexample else .holds)
  match res with
  | .ok v => v
  | .error e => refusal e

/-- A READ WITH NO SIGN, found in the text of a formula before any state is read. The walk has
the cases of `reading`. The sign of a read is known under `!`, `&&`, `||`, `=>`, in the body of
`all` and `any`, in the body of a `let` and in an arm of an `if` whose bound value reads no
step. A read of a step invariant by name in the condition of an `if`, in the value of a `let`
or in the domain of a quantifier has no sign, also when the value reads a primed name beside
it; so has a read in each other operand (an order comparison, an arithmetic term, a set). The
sides of `==`, `!=` and `<=>` have a sign, the two of them: a comparison that reads a name is
searched side by side. The result is the reason of the first such read, in the order of the text. A name is not opened: the body of the invariant
that it reads is not searched. -/
def signErr (p : Project) (files : List File) : List String → Term → Option String
  | bs, .un .not a => signErr p files bs a
  | bs, .bin .and a b =>
    match signErr p files bs a with
    | some r => some r
    | none => signErr p files bs b
  | bs, .bin .or a b =>
    match signErr p files bs a with
    | some r => some r
    | none => signErr p files bs b
  | bs, .bin .imp a b =>
    match signErr p files bs a with
    | some r => some r
    | none => signErr p files bs b
  | bs, .bin .iff a b =>
    if namedT p deepFuel files bs (.bin .iff a b) then
      match signErr p files bs a with
      | some r => some r
      | none => signErr p files bs b
    else none
  | bs, .bin .eq a b =>
    if namedT p deepFuel files bs (.bin .eq a b) then
      match signErr p files bs a with
      | some r => some r
      | none => signErr p files bs b
    else none
  | bs, .bin .ne a b =>
    if namedT p deepFuel files bs (.bin .ne a b) then
      match signErr p files bs a with
      | some r => some r
      | none => signErr p files bs b
    else none
  | bs, .ite cnd a b =>
    if namedT p deepFuel files bs cnd then
      some "a step invariant cannot be read here (the condition of an if)"
    else if primT p files bs cnd then none
    else
      match signErr p files bs a with
      | some r => some r
      | none => signErr p files bs b
  | bs, .letE x v b =>
    if namedT p deepFuel files bs v then
      some "a step invariant cannot be read here (the value of a let)"
    else if primT p files bs v then none
    else signErr p files (x :: bs) b
  | bs, .quant _ x dom body =>
    if namedT p deepFuel files bs dom then
      some "a step invariant cannot be read here (the domain of a quantifier)"
    else if primT p files bs dom then none
    else signErr p files (x :: bs) body
  | _, .ref _ _ _ => none
  | _, .call _ _ _ => none
  | bs, tm =>
    if namedT p deepFuel files bs tm then
      some "a step invariant cannot be read here (its sign is not known)"
    else none

/-- The free names of a term (`check/scoped.rs`, `free_names`). -/
def freeNames : List String → Term → List String
  | bs, .ref path x _ => if path.isEmpty && !bs.contains x then [x] else []
  | bs, .call path x _ => if path.isEmpty && !bs.contains x then [x] else []
  | bs, .enabled path x _ => if path.isEmpty && !bs.contains x then [x] else []
  | bs, .un _ a => freeNames bs a
  | bs, .bin _ a b => freeNames bs a ++ freeNames bs b
  | bs, .ite c a b => freeNames bs c ++ freeNames bs a ++ freeNames bs b
  | bs, .letE x v b => freeNames bs v ++ freeNames (x :: bs) b
  | bs, .range lo hi => freeNames bs lo ++ freeNames bs hi
  | bs, .setCons e r => freeNames bs e ++ freeNames bs r
  | bs, .quant _ x dom body => freeNames bs dom ++ freeNames (x :: bs) body
  | _, _ => []

/-- A FORMULA OF THE OWNER READ BY ITS NAME WHERE ITS BODY WOULD BE READ IN ITS PLACE, with a
`let` at the head of its body or with a free name that a binder around the place binds
(`temporal_reads.rs`, `expr`: "A binder around this place that binds a name of the formula would
take that name: no reading is given"). The test walks the places with a sign, as the walk of
the checker does: `!` and the left side of `=>` take the other sign, `&&`, `||`, the arms of an
`if`, the body of a `let` and of a quantifier keep it, a side of `==`, `!=`, `<=>` stands at the
two signs. At an ANGLE place (`ev != neg`) the name of an invariant whose body is a formula over
reads (`formulaT`) is opened: such a body refuses, any other is walked in its turn (`inside`
holds the names that the walk is in). A framed place keeps the name. `ev` is true under
`eventually`; an invariant is read as under `always`. -/
def formErr (p : Project) (files : List File) :
    Nat → List String → List String → Bool → Bool → Term → Option String
  | 0, _, _, _, _, _ => none
  | n + 1, inside, bs, ev, neg, tm =>
    match tm with
    | .ref [] x false =>
      if bs.contains x || inside.contains x || ev == neg then none
      else
        match lookupStatic p files [] x with
        | .prop pr =>
          if pr.kind == .invariant && formulaT p files pr.body then
            if (match pr.body with
                | .letE _ _ _ => true
                | _ => false) || (freeNames [] pr.body).any bs.contains then
              some "a step invariant cannot be read here (the name of a formula of the owner whose body has a let, or a name that a binder at the place binds)"
            else formErr p files n (x :: inside) bs ev neg pr.body
          else none
        | _ => none
    | .un .not a => formErr p files n inside bs ev (!neg) a
    | .bin .and a b => (formErr p files n inside bs ev neg a).or (formErr p files n inside bs ev neg b)
    | .bin .or a b => (formErr p files n inside bs ev neg a).or (formErr p files n inside bs ev neg b)
    | .bin .imp a b =>
      (formErr p files n inside bs ev (!neg) a).or (formErr p files n inside bs ev neg b)
    | .bin .iff a b | .bin .eq a b | .bin .ne a b =>
      ((formErr p files n inside bs ev neg a).or (formErr p files n inside bs ev neg b)).or
        ((formErr p files n inside bs ev (!neg) a).or (formErr p files n inside bs ev (!neg) b))
    | .ite _ a b => (formErr p files n inside bs ev neg a).or (formErr p files n inside bs ev neg b)
    | .letE x _ b => formErr p files n inside (x :: bs) ev neg b
    | .quant _ x _ body => formErr p files n inside (x :: bs) ev neg body
    | _ => none

/-- AN OWNER: a template that declares an instance. The
walk of the checker reads the invariants of such a template (`flatten/owner_reads.rs`; for the
template of a module too). -/
def ownerCtx (files : List File) : Bool := files.any (fun f => !f.insts.isEmpty)

/-- The place of the body and of the goal of each shape: the nearest operator, and the sign
(the left side of `=>` in a leads-to is under one `!`). -/
def shapePlace : TShape → (Bool × Bool) × (Bool × Bool)
  | .alwaysEventually => ((true, false), (true, false))
  | .eventuallyAlways => ((false, false), (false, false))
  | .always => ((false, false), (false, false))
  | .eventually => ((true, false), (true, false))
  | .leadsTo => ((false, true), (true, false))

/-- THE STATIC REFUSAL OF A PROPERTY: a temporal property whose body or goal holds a read of a
step invariant by name at a place with no sign (`signErr`) is refused AS A WHOLE, with the
reason of the read. The test reads the text of the property and the templates, and no state.
In an owner, a temporal property has the test `formErr` too, at the place of its shape
(`shapePlace`): the walk of the checker refuses the name of a formula of the owner whose body
is a `let` at an angle place.
An INVARIANT OF AN OWNER (`ownerCtx`) that reads a step invariant of an instance (`ownerT`: a
read `a.P`, or a formula of the owner over such reads) has the same refusal, and one more: the name of a
formula of the owner whose body has a `let` at a place where the body is read (`formErr`). An
invariant that reads no instance (a module alone, a copy that reads its own step invariant)
keeps its lazy refusal inside the reading, as before. A `reach` has no static refusal. -/
def signRefusal (p : Project) (files : List File) (pr : Property) : Option String :=
  match pr.kind with
  | .temporal sh =>
    match signErr p files [] pr.body with
    | some r => some r
    | none =>
      match signErr p files [] pr.goal with
      | some r => some r
      | none =>
        if ownerCtx files then
          (formErr p files deepFuel [] [] (shapePlace sh).1.1 (shapePlace sh).1.2 pr.body).or
            (formErr p files deepFuel [] [] (shapePlace sh).2.1 (shapePlace sh).2.2 pr.goal)
        else none
  | .invariant =>
    if ownerCtx files && ownerT p deepFuel files [] pr.body then
      (signErr p files [] pr.body).or (formErr p files deepFuel [] [] false false pr.body)
    else none
  | _ => none

/-- THE VERDICT OF A PROPERTY FROM ITS READINGS: `verdictOf` with the readings of the property
in the context. An invariant is read as its declaration (`declared`). -/
def propVerdictR (m : Model) (c : Ctx) (pr : Property) : Verdict :=
  let w := m.w
  verdictOf m pr.kind (isStep w.proj c.files pr.body) (isStep w.proj c.files pr.goal)
    (if pr.kind == .invariant then declared w deepFuel c pr else reading w deepFuel c [] pr.body)
    (reading w deepFuel c [] pr.goal)

/-- THE VERDICT OF A PROPERTY of a context. A temporal property that holds a read with no sign
is refused as a whole, before a state is read (`signRefusal`); each other property has the
verdict of its readings (`propVerdictR`). -/
def propVerdict (m : Model) (c : Ctx) (pr : Property) : Verdict :=
  match signRefusal m.w.proj c.files pr with
  | some r => .refused r
  | none => propVerdictR m c pr

/-- The names of the asserts of a list of statements. -/
def assertNames : Nat → List Stmt → List String
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, st :: rest =>
    (match st with
     | .assert nm _ => [nm]
     | .choose alts => assertNames n alts
     | .chooseIn _ _ body => assertNames n body
     | _ => []) ++ assertNames n rest

/-- The name of a job with no index: `cs.small` for `cs[1].small`. -/
def jobName (path : IPath) (x : String) : String :=
  fullName (path.map (fun seg => (seg.1, none))) x

/-- One line of the result: the job, its verdict, and for an indexed instance each index
that fails. -/
structure JobLine where
  job : String
  verdict : Verdict
  indexes : List String := []

/-- The verdict of a job of an indexed instance from the verdict at each index: a finding
at one index is the finding of the job. -/
def combine (parts : List (String × Verdict)) : JobLine :=
  let job := (parts.head?.map (·.1)).getD ""
  let bad := parts.filter (fun p => p.2 == .counterexample || p.2 == .unreachable)
  match bad with
  | b :: _ => { job := job, verdict := b.2, indexes := bad.map (·.1) }
  | [] =>
    match parts.find? (fun p => match p.2 with | .refused _ => true | .depth => true | _ => false) with
    | some r => { job := job, verdict := r.2 }
    | none =>
      match parts.find? (fun p => p.2 == .deadlock) with
      | some d => { job := job, verdict := d.2 }
      | none => { job := job, verdict := (parts.head?.map (·.2)).getD .holds }

/-- The ranges of the states hold in each reachable state: the job "types and ranges". -/
def rangeVerdict (m : Model) (cs : List Ctx) : Verdict :=
  let res : Res Bool :=
    cs.allM (fun c =>
      if c.maps.isSome then pure true
      else
        c.states.allM (fun d =>
          match d.range with
          | none => pure true
          | some (lo, hi) => do
            let D := decls m.w deepFuel c
            let l ← eval .scopeFirst D termFuel [] #[] #[] lo >>= asInt
            let h ← eval .scopeFirst D termFuel [] #[] #[] hi >>= asInt
            m.g.states.toList.allM (fun s => do
              let v ← curState m.w deepFuel c d.name s
              pure (decide (l ≤ v) && decide (v ≤ h)))))
  match res with
  | .ok true => if m.blocked then .deadlock else .holds
  | .ok false => .counterexample
  | .error e => refusal e

/-- One line of the jobs before the lines of one name are joined: the name of the job (with
no index), the name with each index, the verdict. -/
abbrev Line := String × String × Verdict

/-- The lines of the properties of one context, in the order of the files and of the
declarations. -/
def propLines (m : Model) (c : Ctx) : List Line :=
  c.files.flatMap (fun f => f.props.map (fun pr =>
    (jobName c.path pr.name, fullName c.path pr.name, propVerdict m c pr)))

/-- The lines of the asserts of one context: an assert of an action of a copy that takes
steps; the asserts of a copy with `maps` are refused, as a `refines` job is. -/
def assertLines (m : Model) (c : Ctx) : List Line :=
  c.files.flatMap (fun f => f.actions.flatMap (fun a =>
    (assertNames deepFuel a.body).eraseDups.map (fun nm =>
      let full := fullName c.path nm
      let failed := m.g.events.any (fun ev => ev.2.1 == full && !ev.2.2)
      let v : Verdict :=
        if c.maps.isSome then .refused "an assert of an instance with maps is not in the reference"
        else if failed then .counterexample else if m.blocked then .deadlock else .holds
      (jobName c.path nm, full, v))))

/-- EACH LINE of the jobs: for each context, its properties and then its asserts. -/
def jobLines (m : Model) (cs : List Ctx) : List Line :=
  cs.flatMap (fun c => propLines m c ++ assertLines m c)

/-- The jobs from the lines: the lines of one name are one job (`combine`); when a value
leaves its range each job is refused. -/
def finishJobs (structural : Verdict) (lines : List Line) : List JobLine :=
  let names := (lines.map (·.1)).eraseDups
  let out := names.map (fun nm =>
    let parts := (lines.filter (·.1 == nm)).map (fun l => (l.2.1, l.2.2))
    let line := combine parts
    { line with job := nm, indexes := if parts.length > 1 || (parts.any (fun p => p.1 != nm)) then line.indexes else [] })
  let out := if structural == .counterexample then
      out.map (fun l => { l with verdict := .refused "a value is outside its range: what the checker explores after it is not decided", indexes := [] })
    else out
  { job := "<structural>", verdict := structural } :: out

/-- THE JOBS of a project: "types and ranges" (`<structural>`), each property of the entry
and of each copy (`a.P`, `o.c.P`, `cs.P`), and each assert of an action of a copy that
takes steps. -/
def jobs (m : Model) : Res (List JobLine) := do
  let cs ← allCtxs m.w 64 (entryCtx m.w.proj)
  pure (finishJobs (rangeVerdict m cs) (jobLines m cs))

/-- A FAIR LINE THAT THE CHECKER REFUSES (`src/modules/fair_index.rs`). A fair line with no
arguments (`fair cs[i].go`) is the fairness of EACH index: its index is a name that stands for
each index. A value at the index (`fair cs[1].go`) would say "this index only" while the line
is fair for each index, and one name at two indexes (`fair os[i].bs[i].go`) would say "the
pairs with equal indexes": each is a compile error of the checker. A fair line with arguments
(`fair cs[1].go()`, `fair cs[1].bump(0)`) is the fairness of that one instance; a name at an
index or as an argument has no value there (the checker: "unknown name"). This test reads the
text of the line and no declaration; `fairDeclErr` reads the declarations. The words follow the
checker since 2026-11-13: "an index of a fair line with no call must
be a free name", and the error names the call form as the way to write one index. -/
def fairErr (f : Fair) : Option String :=
  let idx := f.path.filterMap (·.index)
  let names := idx.filterMap (fun a => match a with
    | .name x => some x
    | .int _ => none)
  match f.args with
  | none =>
    if names.length != idx.length then
      some "a fair line with a value at an index and no call (an index of a fair line with no call must be a free name; the call form, fair cs[1].go(), is the fairness of one instance)"
    else if names.eraseDups.length != names.length then
      some "a fair line with one name at two indexes (each free name of a fair line with no call means each index on its own)"
    else none
  | some as =>
    if !names.isEmpty || as.any (fun a => match a with
        | .name _ => true
        | .int _ => false) then
      some "a fair line with arguments and a name at an index or as an argument (the name has no value)"
    else none

/-- The namespace of a `use` line: the last part of its path after `/`
(`src/parser/module_items.rs`, `use_declaration`). -/
def useSpace (s : String) : String :=
  String.mk (s.data.foldl (fun acc c => if c == '/' then [] else acc ++ [c]) [])

/-- A NAME THAT HAS A VALUE at a fair line of the file `f` (`src/modules/fair_index.rs`,
`has_value`): a declaration of `f` (an instance and a declaration that the reader does not read
included), a name that a `use` line of `f` imports (`use g *`: each declaration of `g`; `use g {
a, b }`: these names; `use g` alone: none), or the namespace of a `use` line. The binder of an
`inst` line is none of these. -/
def declaredAt (p : Project) (f : File) (x : String) : Bool :=
  !(declsNamed [f] x).isEmpty ||
    f.uses.any (fun u => useSpace u.file == x ||
      match u.sel with
      | .plain => false
      | .star => (p.file? u.file).any (fun g => !(declsNamed [g] x).isEmpty)
      | .names ns => ns.contains x)

/-- A FAIR LINE WITH A DECLARED NAME AT AN INDEX, which the checker refuses
(`src/modules/fair_index.rs`: "an index of a fair line with no call must be a free name (k is a
declared name)"; the text names the call form).
In a fair line with no arguments that names an action of an instance (the place where the
checker tests the index, `rewrite_expr.rs`), an index is a free name that stands for each index.
A name that has a value there (`declaredAt`: a `const k`, a state, an instance, a namespace)
would say "this index only", and the line would still be fair for each index. The binder of the
`inst` line is a free name here, also when a declaration has its name. The test fires only when
the first step of the path is an instance of the file (on a plain instance an index is a
compile error of the checker too: "instance a is not indexed"); a flat file has no `inst` line,
so the test gives nothing there. -/
def fairDeclErr (p : Project) (f : File) (fl : Fair) : Option String :=
  match fl.args, fl.path with
  | none, s :: _ =>
    if f.insts.any (·.name == s.name) &&
        fl.path.any (fun sg => match sg.index with
          | some (.name x) => declaredAt p f x
          | _ => false) then
      some "a fair line with a declared name at an index and no call (an index of a fair line with no call must be a free name; the call form is the fairness of one instance)"
    else none
  | _, _ => none

/-- An action constraint as an invariant, for its static test. -/
def constraintProp (E : Term) : Property :=
  { name := "action constraint", kind := .invariant, body := E }

/-- THE STATIC TEST OF THE ACTION CONSTRAINTS: each action constraint of the entry has the static
refusal of an invariant of the owner (`signRefusal`), and that refusal is a compile error of the
checker, so the whole model is refused. An action constraint of a file outside the template of
the entry (the module of an instance: the checker drops its spec, `instantiate.rs`) is refused,
as before: the reference does not model it. -/
def constraintRefusals (p : Project) (entry : List File) : List String :=
  (entry.flatMap (·.constraints)).filterMap (fun E =>
    (signRefusal p entry (constraintProp E)).map (fun r => s!"an action constraint: {r}")) ++
  (p.files.filter (fun f => !f.constraints.isEmpty && !entry.any (·.name == f.name))).map
    (fun f => s!"an action constraint of {f.name}, which is no file of the template of the entry")

/-- Each form that makes every job refused. -/
def projectRefusals (p : Project) : List String :=
  let entry := closure p p.entry
  let all := p.files
  (all.flatMap (·.refusals)) ++
    (all.flatMap (fun f => (f.uses.filter (fun u => (p.file? u.file).isNone)).map
      (fun u => s!"a use of {u.file}, which is not a file of the project"))) ++
    (if (entry.map (·.specs)).foldl (· + ·) 0 > 1 then ["two specs"] else []) ++
    (if !(entry.flatMap (·.params)).isEmpty then ["a param of the entry (a scenario is not read)"] else []) ++
    (entry.flatMap (·.fairs)).filterMap fairErr ++
    entry.flatMap (fun f => f.fairs.filterMap (fairDeclErr p f)) ++
    constraintRefusals p entry

/-- THE MODEL of a project: its layout, its initial state, the reachable graph of its `step`
block, its fair actions. `budget` bounds the states. -/
def checkModel (p : Project) (budget : Nat) : Res Model := do
  match projectRefusals p with
  | r :: _ => throw s!"refused: {r}"
  | [] => pure ()
  let lay ← layoutOf p
  let w : World := { proj := p, lay := lay }
  let s0 ← initState w
  let stmts ← stepBlock p
  let g ← explore budget [s0] (succOf w stmts)
  pure
    { w := w, g := g, units := fairUnits p g
      allowDeadlock := (closure p p.entry).any (·.allowDeadlock) }

/-- THE REFERENCE: the jobs of a project with their verdicts, and the count of reachable
states (a stopped node is not counted, `Graph.count`). `budget` bounds the states. -/
def check (p : Project) (budget : Nat) : Res (Nat × List JobLine) := do
  let m ← checkModel p budget
  let js ← jobs m
  pure (m.g.count, js)

end Talia.Ref
