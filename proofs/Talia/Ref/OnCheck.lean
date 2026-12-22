import Talia.Ref.Inst

/-!
# The reference on concrete projects, by the kernel

`closure` is a structural recursion (`closeLoop`, `closeRound`, `closeUses`), and so are the
loops of the search for a fair lasso (`reachSet`, `adjacency`, `sccs`). So the kernel
evaluates `check` of a small project: each theorem here is a fact on the VERDICTS of the
reference, not on a reading with the world and the contexts given by hand. They pin what no
general theorem pins: the static test of a formula of the owner (`ownerT`), and the lookup
of a binder named like a declaration.
-/

set_option maxRecDepth 100000

namespace Talia.Ref

/-! ## The result of a run as words -/

/-- The result of `check` as a list of words: the count of states, then each job with the
word of its verdict; a failure as one line. Words are compared by the kernel. -/
def verdicts (r : Res (Nat × List JobLine)) : List (String × String) :=
  match r with
  | .ok (n, js) => ("states", toString n) :: js.map (fun j => (j.job, j.verdict.word))
  | .error e => [("all", e)]

/-- The word of the verdict of one job of a run. -/
def jobWord (r : Res (Nat × List JobLine)) (x : String) : Option String :=
  match r with
  | .ok (_, js) => (js.find? (·.job == x)).map (·.verdict.word)
  | .error _ => none

/-! ## The model of the owner's formula (`r2_owner_formula`, `main.tal`) -/

/-- `cell.tal`: `state n`, `init { n = 0 }`, `action go { next { n' = 1 - n } }`,
`invariant up { n' > n }`. -/
def kCell : File :=
  { name := "cell"
    states := [⟨"n", none, .int⟩]
    init := some [.next [("n", .int 0)]]
    actions := [⟨"go", [], [.next [("n", .bin .sub (.int 1) (.ref [] "n" false))]]⟩]
    props := [{ name := "up", kind := .invariant,
                body := .bin .gt (.ref [] "n" true) (.ref [] "n" false) }] }

/-- `a.up`. -/
def kAUp : Term := .ref [⟨"a", none⟩] "up" false

/-- `always { eventually { body } }`. -/
def kAE (name : String) (body : Term) : Property :=
  { name := name, kind := .temporal .alwaysEventually, body := body }

/-- `main.tal`: `inst a = cell()`, `inst b = cell()`, `step { b.go }`, `fair b.go`,
`invariant q { a.up }`, `invariant r { q }`, and `always { eventually { ... } }` of `q`, of
`r` and of `a.up`. -/
def kMain : File :=
  { name := "main"
    uses := [⟨"cell", .plain⟩]
    insts := [⟨"a", none, "cell", [], none⟩, ⟨"b", none, "cell", [], none⟩]
    step := some [.call [⟨"b", none⟩] "go" []]
    fairs := [⟨[⟨"b", none⟩], "go", none⟩]
    specs := 1
    props := [{ name := "q", kind := .invariant, body := kAUp },
              { name := "r", kind := .invariant, body := .ref [] "q" false },
              kAE "t" (.ref [] "q" false), kAE "tr" (.ref [] "r" false), kAE "ti" kAUp] }

/-- The project of the owner's formula. -/
def kProj : Project := { files := [kMain, kCell], entry := "main" }

/-! ## The template of a concrete project -/

/-- THE KERNEL UNFOLDS `closure`: the template of the entry is the entry file (the cell is
the module of an instance), the template of the cell is the cell, and the path `a` leads
from the entry to the template of the cell (`tmplAt`). -/
theorem closure_concrete :
    (closure kProj "main").map (·.name) = ["main"] ∧
    (closure kProj "cell").map (·.name) = ["cell"] ∧
    (tmplAt kProj (closure kProj "main") ["a"]).map (·.map (·.name)) = some ["cell"] := by
  decide +kernel

/-! ## The static test of a formula of the owner -/

/-- THE STATIC TEST SEES A READ THROUGH AN INSTANCE. `a.up` is a read of a step invariant of
an instance; `q { a.up }` and the chain `r { q }` are formulas of the owner; `up` of the cell
is none. -/
theorem owner_static :
    ownerT kProj deepFuel (closure kProj "main") [] kAUp = true ∧
    formulaT kProj (closure kProj "main") kAUp = true ∧
    formulaT kProj (closure kProj "main") (.ref [] "q" false) = true ∧
    formulaT kProj (closure kProj "cell")
      (.bin .gt (.ref [] "n" true) (.ref [] "n" false)) = false := by
  decide +kernel

/-- THE VERDICTS OF THE REFERENCE ON THE MODEL OF THE OWNER'S FORMULA, by the kernel. `b`
flips and `a` never moves. `t`, `tr` and `ti` are "`a` changed, and `a.up`" infinitely often:
Counterexample, each. With a static test that does not see the read through the instance,
`q` is one step formula with the frame of the owner and `t` holds (the fault of the
reference that `r2_owner_formula` records). -/
theorem owner_check :
    verdicts (check kProj 100) =
      [("states", "2"), ("<structural>", "Holds"), ("q", "Holds"), ("r", "Holds"),
       ("t", "Counterexample"), ("tr", "Counterexample"), ("ti", "Counterexample"),
       ("a.up", "Holds"), ("b.up", "Counterexample")] := by
  decide +kernel

/-! ## A read with no sign -/

/-- `n > 5`, `n' > n` and the name `up`, in the cell. -/
def kGt5 : Term := .bin .gt (.ref [] "n" false) (.int 5)

/-- `n' > n`. -/
def kStep : Term := .bin .gt (.ref [] "n" true) (.ref [] "n" false)

/-- The name `up`. -/
def kUp : Term := .ref [] "up" false

/-- THE STATIC TEST FINDS A READ WITH NO SIGN, in the cell with `invariant up { n' > n }`. A
name in the condition of an `if` is found behind a state part (`n > 5 && (if up ...)`), and
beside a primed name (`if n' > n && up ...`: the checker refuses a read by name in the bound
value before it asks whether the value reads a step); so is a name in the value of a `let`
and in an order comparison. A side of `==`, `!=`, `<=>` has a sign (the fourth repair: the
reading of both signs); a read with no sign inside such a side is still found. A name under
`!`, `&&`, in an arm of an `if` over a state, and in the scope of a binder of a step value has
a sign: no refusal. An invariant of a module that declares no instance has no static refusal
(the read of its own step invariant stays a lazy refusal; `owner_inv_static` is the invariant
of an owner). -/
theorem sign_static :
    signErr kProj (closure kProj "cell") []
        (.bin .and kGt5 (.ite kUp (.bool true) (.bool false))) =
      some "a step invariant cannot be read here (the condition of an if)" ∧
    signErr kProj (closure kProj "cell") []
        (.ite (.bin .and kStep kUp) (.bool true) (.bool false)) =
      some "a step invariant cannot be read here (the condition of an if)" ∧
    signErr kProj (closure kProj "cell") [] (.letE "d" kUp (.ref [] "d" false)) =
      some "a step invariant cannot be read here (the value of a let)" ∧
    signErr kProj (closure kProj "cell") [] (.bin .lt kUp (.int 1)) =
      some "a step invariant cannot be read here (its sign is not known)" ∧
    signErr kProj (closure kProj "cell") [] (.bin .eq kUp (.bool true)) = none ∧
    signErr kProj (closure kProj "cell") [] (.bin .ne (.bool true) kUp) = none ∧
    signErr kProj (closure kProj "cell") [] (.bin .iff kUp (.un .not kUp)) = none ∧
    signErr kProj (closure kProj "cell") []
        (.bin .eq (.ite kUp (.bool true) (.bool false)) (.bool true)) =
      some "a step invariant cannot be read here (the condition of an if)" ∧
    signErr kProj (closure kProj "cell") [] (.bin .eq (.bin .lt kUp (.int 1)) (.bool true)) =
      some "a step invariant cannot be read here (its sign is not known)" ∧
    signErr kProj (closure kProj "cell") []
        (.bin .and (.un .not kUp) (.ite kGt5 kUp (.bool false))) = none ∧
    signErr kProj (closure kProj "cell") [] (.ite kStep kUp (.bool false)) = none ∧
    signRefusal kProj (closure kProj "cell")
        (kAE "h" (.bin .and kGt5 (.ite kUp (.bool true) (.bool false)))) =
      some "a step invariant cannot be read here (the condition of an if)" ∧
    signRefusal kProj (closure kProj "cell")
        { name := "i", kind := .invariant,
          body := .bin .and kGt5 (.ite kUp (.bool true) (.bool false)) } = none := by
  decide +kernel

/-! ## An invariant of the owner -/

/-- `invariant w { let k = 1  a.up && k == 1 }`: a formula of the owner whose body is a `let`. -/
def kW : Property :=
  { name := "w", kind := .invariant,
    body := .letE "k" (.int 1) (.bin .and kAUp (.bin .eq (.ref [] "k" false) (.int 1))) }

/-- `main.tal` of `kProj` with the formula `w`. -/
def kMainW : File := { kMain with props := kMain.props ++ [kW] }

/-- The project of `kProj` with the formula `w`. -/
def kProjW : Project := { files := [kMainW, kCell], entry := "main" }

/-- An invariant `i` with a body. -/
def kInv (body : Term) : Property := { name := "i", kind := .invariant, body := body }

/-- THE STATIC REFUSAL OF AN INVARIANT OF THE OWNER. `q { a.up }` and `w { let k = 1  a.up && k == 1 }` are
formulas of the owner. The name `q` in the condition of an `if` and in the value of a `let` has
no sign: refused. `!w` reads the body of `w` in the place of the name, and that body is a `let`:
refused. `w` at a framed place, `!q`, `q == False` and `!a.up` have a sign: no refusal. -/
theorem owner_inv_static :
    signRefusal kProjW (closure kProjW "main")
        (kInv (.ite (.ref [] "q" false) (.bool false) (.bool true))) =
      some "a step invariant cannot be read here (the condition of an if)" ∧
    signRefusal kProjW (closure kProjW "main")
        (kInv (.letE "x" (.ref [] "q" false) (.un .not (.ref [] "x" false)))) =
      some "a step invariant cannot be read here (the value of a let)" ∧
    signRefusal kProjW (closure kProjW "main") (kInv (.un .not (.ref [] "w" false))) =
      some "a step invariant cannot be read here (the name of a formula of the owner whose body has a let, or a name that a binder at the place binds)" ∧
    signRefusal kProjW (closure kProjW "main") (kInv (.ref [] "w" false)) = none ∧
    signRefusal kProjW (closure kProjW "main") kW = none ∧
    signRefusal kProjW (closure kProjW "main") (kInv (.un .not (.ref [] "q" false))) = none ∧
    signRefusal kProjW (closure kProjW "main")
        (kInv (.bin .eq (.ref [] "q" false) (.bool false))) = none ∧
    signRefusal kProjW (closure kProjW "main") (kInv (.un .not kAUp)) = none := by
  decide +kernel

/-! ## A binder named like a state -/

/-- A module alone with a binder named like its state:
`invariant bn { all n in 5..5 { n == 5 } }`; `n` is 0 or 1. -/
def kBinder : Project :=
  { files := [{ name := "solo"
                states := [⟨"n", none, .int⟩]
                init := some [.next [("n", .int 0)]]
                actions := [⟨"go", [], [.next [("n", .bin .sub (.int 1) (.ref [] "n" false))]]⟩]
                step := some [.call [] "go" []]
                specs := 1
                props := [{ name := "bn", kind := .invariant,
                            body := .quant true "n" (.range (.int 5) (.int 5))
                              (.bin .eq (.ref [] "n" false) (.int 5)) }] }]
    entry := "solo" }

/-- THE BINDER IS READ, NOT THE STATE: `bn` holds. With the lookup "the declaration first"
(the fault) the body reads the state `n`, which is never 5, and `bn` fails. -/
theorem binder_check :
    verdicts (check kBinder 100) =
      [("states", "2"), ("<structural>", "Holds"), ("bn", "Holds")] := by
  decide +kernel

/-! ## A fair line of an indexed instance -/

/-- `cell.tal` of the model: the cell of `kCell` with `temporal live { always { eventually {
n' > n } } }` in the place of `up`. -/
def kCellL : File :=
  { kCell with props := [kAE "live" (.bin .gt (.ref [] "n" true) (.ref [] "n" false))] }

/-- The project of the model: `inst cs[i in 1..2] = cell()`, `step { choose { cs[1].go
cs[2].go } }`, and one fair line. -/
def kFairP (f : Fair) : Project :=
  { files := [{ name := "main"
                uses := [⟨"cell", .plain⟩]
                insts := [⟨"cs", some ("i", .range (.int 1) (.int 2)), "cell", [], none⟩]
                step := some [.choose [.call [⟨"cs", some (.int 1)⟩] "go" [],
                                       .call [⟨"cs", some (.int 2)⟩] "go" []]]
                fairs := [f]
                specs := 1 }, kCellL]
    entry := "main" }

/-- The failing indexes of a job of a run. -/
def jobIndexes (r : Res (Nat × List JobLine)) (x : String) : Option (List String) :=
  match r with
  | .ok (_, js) => (js.find? (·.job == x)).map (·.indexes)
  | .error _ => none

/-- THE FORMS OF A FAIR LINE THAT THE REFERENCE REFUSES (`fairErr`, the fix `fair_index.rs` of
the checker). Refused: a value at an index and no arguments (`fair cs[1].go`), one name at two
indexes (`fair os[i].bs[i].go`), a name in a call form, at an index (`fair cs[i].go()`) or as an
argument (`fair b.put(k)`). Accepted: a name at each index and no arguments (`fair
os[i].bs[j].go`), values in a call form (`fair cs[1].bump(0)`), a plain instance (`fair b.go`).
The statement is small, so that a false variant of `fairErr` is rejected here by the kernel
and not by a timeout in the report of `fair_index`. -/
theorem fairErr_forms :
    (fairErr ⟨[⟨"cs", some (.int 1)⟩], "go", none⟩).isSome = true ∧
    (fairErr ⟨[⟨"os", some (.name "i")⟩, ⟨"bs", some (.name "i")⟩], "go", none⟩).isSome = true ∧
    fairErr ⟨[⟨"os", some (.name "i")⟩, ⟨"bs", some (.name "j")⟩], "go", none⟩ = none ∧
    (fairErr ⟨[⟨"cs", some (.name "i")⟩], "go", some []⟩).isSome = true ∧
    (fairErr ⟨[⟨"b", none⟩], "put", some [.name "k"]⟩).isSome = true ∧
    fairErr ⟨[⟨"cs", some (.int 1)⟩], "bump", some [.int 0]⟩ = none ∧
    fairErr ⟨[⟨"b", none⟩], "go", none⟩ = none := by
  decide +kernel

/-- A FAIR LINE OF AN INDEXED INSTANCE (the fix `fair_index.rs` of the checker, followed by the
reference). `fair cs[1].go`, a value at the index and no arguments, is refused: each job of
the model is refused (the checker: a compile error; before its fix the checker read the line
as the fairness of EACH index, and the reference read it as the fairness of index 1). `fair
cs[1].go()`, the call form, is the fairness of the instance 1 alone: `live` fails at index 2
and only there (a behaviour where only `cs[1]` moves is fair). `fair cs[i].go` is the fairness
of each index: `live` holds. The other forms of the line: `fairErr_forms`. -/
theorem fair_index :
    (verdicts (check (kFairP ⟨[⟨"cs", some (.int 1)⟩], "go", none⟩) 100)).map (·.1) = ["all"] ∧
    jobWord (check (kFairP ⟨[⟨"cs", some (.int 1)⟩], "go", some []⟩) 100) "cs.live" =
      some "Counterexample" ∧
    jobIndexes (check (kFairP ⟨[⟨"cs", some (.int 1)⟩], "go", some []⟩) 100) "cs.live" =
      some ["cs[2].live"] ∧
    jobWord (check (kFairP ⟨[⟨"cs", some (.name "i")⟩], "go", none⟩) 100) "cs.live" =
      some "Holds" := by
  decide +kernel

/-! ## A declared name at the index of a fair line -/

/-- The entry of the forms: `use cell`, `use lib *`, `use sel { y }`, `use dir/qual`, `const k`,
`state m`, `inst a = cell()`, `inst cs[i in 1..2] = cell()`. -/
def kDecl : File :=
  { name := "main"
    uses := [⟨"cell", .plain⟩, ⟨"lib", .star⟩, ⟨"sel", .names ["y"]⟩, ⟨"dir/qual", .plain⟩]
    consts := [("k", .int 1)]
    states := [⟨"m", none, .int⟩]
    insts := [⟨"a", none, "cell", [], none⟩,
              ⟨"cs", some ("i", .range (.int 1) (.int 2)), "cell", [], none⟩] }

/-- The project of the forms: the entry, the cell, `lib.tal` (`const z`), `dir/qual.tal`
(`const w`). -/
def kDeclP : Project :=
  { files := [kDecl, kCellL, { name := "lib", consts := [("z", .int 1)] },
              { name := "dir/qual", consts := [("w", .int 2)] }]
    entry := "main" }

/-- The fair line `fair cs[x].go` of the forms. -/
def kAt (x : String) : Fair := ⟨[⟨"cs", some (.name x)⟩], "go", none⟩

/-- THE FORMS OF A FAIR LINE WITH A DECLARED NAME AT AN INDEX (`fairDeclErr`, the checker's
`fair_index.rs`, "is a declared name"). Refused, in `fair cs[x].go`: a const, a state, an
instance, the namespace of `use cell` and of `use dir/qual`, a name of `use lib *` and of `use
sel { y }`; also in `fair a[k].go` (a plain instance) and at the second index of `fair
cs[j].bs[k].go`. Not refused by this test: the binder `i` of the `inst` line, a free name `j`, a
name of `use dir/qual` alone (`w`), a call form (`fairErr` decides it), a path that does not
start at an instance. -/
theorem fairDeclErr_forms :
    (fairDeclErr kDeclP kDecl (kAt "k")).isSome = true ∧
    (fairDeclErr kDeclP kDecl (kAt "m")).isSome = true ∧
    (fairDeclErr kDeclP kDecl (kAt "a")).isSome = true ∧
    (fairDeclErr kDeclP kDecl (kAt "cell")).isSome = true ∧
    (fairDeclErr kDeclP kDecl (kAt "qual")).isSome = true ∧
    (fairDeclErr kDeclP kDecl (kAt "z")).isSome = true ∧
    (fairDeclErr kDeclP kDecl (kAt "y")).isSome = true ∧
    (fairDeclErr kDeclP kDecl ⟨[⟨"a", some (.name "k")⟩], "go", none⟩).isSome = true ∧
    (fairDeclErr kDeclP kDecl
      ⟨[⟨"cs", some (.name "j")⟩, ⟨"bs", some (.name "k")⟩], "go", none⟩).isSome = true ∧
    fairDeclErr kDeclP kDecl (kAt "i") = none ∧
    fairDeclErr kDeclP kDecl (kAt "j") = none ∧
    fairDeclErr kDeclP kDecl (kAt "w") = none ∧
    fairDeclErr kDeclP kDecl ⟨[⟨"cs", some (.name "k")⟩], "go", some []⟩ = none ∧
    fairDeclErr kDeclP kDecl ⟨[⟨"zs", some (.name "k")⟩], "go", none⟩ = none := by
  decide +kernel

/-- The project of the model `r7_fair_declared`: the project of `fair_index` with the
constants `ds` in the entry. -/
def kFairD (ds : List (String × Term)) (f : Fair) : Project :=
  { files := [{ name := "main"
                uses := [⟨"cell", .plain⟩]
                consts := ds
                insts := [⟨"cs", some ("i", .range (.int 1) (.int 2)), "cell", [], none⟩]
                step := some [.choose [.call [⟨"cs", some (.int 1)⟩] "go" [],
                                       .call [⟨"cs", some (.int 2)⟩] "go" []]]
                fairs := [f]
                specs := 1 }, kCellL]
    entry := "main" }

/-- The refusals of the projects of `fair_declared`: one for `const k` with `fair cs[k].go` and
for `const i = 5` with `fair cs[i].go`, none for `fair cs[j].go`. The statement is small, so
that a false variant of `projectRefusals` is rejected here by the kernel and not by a timeout
in the report of `fair_declared`. -/
theorem fairDecl_refusals :
    (projectRefusals (kFairD [("k", .int 1)] (kAt "k"))).length = 1 ∧
    (projectRefusals (kFairD [("i", .int 5)] (kAt "i"))).length = 1 ∧
    (projectRefusals (kFairD [("k", .int 1)] (kAt "j"))).length = 0 := by
  decide +kernel

/-- A DECLARED NAME AT THE INDEX OF A FAIR LINE (the checker's `fair_index.rs`, followed by the
reference). With `const k = 1`, `fair cs[k].go` is refused: each job of the model is refused
(the checker: "an index of a fair line with no call must be a free name (k is a declared name)").
With `const i =
5`, `fair cs[i].go` is refused too, though `i` is the binder of the `inst` line (the checker
gives the same error). With `const k = 1` and `fair cs[j].go`, `j` is free: `live` holds. The
other forms: `fairDeclErr_forms`. -/
theorem fair_declared :
    (verdicts (check (kFairD [("k", .int 1)] (kAt "k")) 100)).map (·.1) = ["all"] ∧
    (verdicts (check (kFairD [("i", .int 5)] (kAt "i")) 100)).map (·.1) = ["all"] ∧
    jobWord (check (kFairD [("k", .int 1)] (kAt "j")) 100) "cs.live" = some "Holds" := by
  decide +kernel

end Talia.Ref
