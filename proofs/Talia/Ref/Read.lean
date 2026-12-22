import Talia.Ref.ReadRules
import Talia.Ref.Select
import Talia.Ref.Values
import Talia.Ref.Maps

/-!
# The reference: the reader of project files

The reader is the front end of the
syntax of `Syntax.lean`: it reads the files of a project as the user wrote them
(`grammar/talia.pest` gives the levels of the operators) and builds a `Project`. It is own
code: it shares nothing with the parser of the checker. A form outside the syntax of the
reference is never guessed: the declaration that holds it becomes a refusal with a reason
(`Term.refuse`, `Stmt.refuse`, `PropKind.refused`, `File.unread`, `File.refusals`).

This file is a program, not a part of the proofs: `scripts/lean/check_lean_talia.py` does not
list it, and `Talia.lean` does not import it.
-/

namespace Talia.Ref

/-- A token. A line end is a token: the grammar reads it. -/
inductive Tok where
  | word (s : String)
  | num (n : Nat)
  | sym (s : String)
  | nl
  | str (s : String)
  deriving Repr, BEq, Inhabited

/-- The symbols of three and of two characters. -/
def longSyms : List String :=
  ["<=>", "|->", "==", "!=", "<=", ">=", "=>", "&&", "||", "..", "//", "->", "??"]

/-- The tokens of a text. -/
partial def tokens (cs : List Char) (acc : Array Tok) : Array Tok :=
  match cs with
  | [] => acc
  | c :: rest =>
    if c == ' ' || c == '\t' || c == '\r' then tokens rest acc
    else if c == '#' then tokens (rest.dropWhile (· != '\n')) acc
    else if c == '\n' then
      tokens rest (if acc.back? == some Tok.nl then acc else acc.push .nl)
    else if c.isAlpha || c == '_' then
      let w := cs.takeWhile (fun d => d.isAlphanum || d == '_')
      tokens (cs.drop w.length) (acc.push (.word (String.mk w)))
    else if c.isDigit then
      let w := cs.takeWhile Char.isDigit
      tokens (cs.drop w.length) (acc.push (.num (String.mk w).toNat!))
    else if c == '"' then
      let body := rest.takeWhile (· != '"')
      tokens (rest.drop (body.length + 1)) (acc.push (.str (String.mk body)))
    else
      let s3 := String.mk (cs.take 3)
      let s2 := String.mk (cs.take 2)
      if longSyms.contains s3 then tokens (cs.drop 3) (acc.push (.sym s3))
      else if longSyms.contains s2 then tokens (cs.drop 2) (acc.push (.sym s2))
      else tokens rest (acc.push (.sym (String.singleton c)))

/-- The reader: the tokens that are left, or the reason why a form is not read. -/
abbrev P := StateT (List Tok) (Except String)

/-- The next token, not taken. -/
def peek : P (Option Tok) := do
  return (← get).head?

/-- The token after the next one, not taken. -/
def peek2 : P (Option Tok) := do
  return (← get).tail.head?

/-- Takes one token. -/
def advance : P Unit := modify List.tail

/-- Skips line ends. -/
partial def skipNl : P Unit := do
  if (← peek) == some .nl then
    advance
    skipNl

/-- Takes a symbol, or fails. -/
def expectSym (s : String) : P Unit := do
  match ← peek with
  | some (.sym t) => if t == s then advance else throw s!"the reader wants {s} and finds {t}"
  | _ => throw s!"the reader wants {s}"

/-- Takes a word, or fails. -/
def expectWord : P String := do
  match ← peek with
  | some (.word w) =>
    advance
    pure w
  | _ => throw "the reader wants a name"

/-- Takes a given word, or fails. -/
def expectKw (k : String) : P Unit := do
  match ← peek with
  | some (.word w) => if w == k then advance else throw s!"the reader wants {k} and finds {w}"
  | _ => throw s!"the reader wants {k}"

/-- Runs a reader; on a failure nothing is taken. -/
def attempt {α : Type} (p : P α) : P (Option α) := fun s =>
  match p s with
  | .ok (a, s') => .ok (some a, s')
  | .error _ => .ok (none, s)

/-- A binary operator after optional line ends, if one of `ops` is next. -/
def binop (ops : List String) : P (Option String) := fun s =>
  let s' := s.dropWhile (· == Tok.nl)
  match s' with
  | .sym t :: rest => if ops.contains t then .ok (some t, rest) else .ok (none, s)
  | .word t :: rest => if ops.contains t then .ok (some t, rest) else .ok (none, s)
  | _ => .ok (none, s)

/-- The words that start no value. -/
def reserved : List String :=
  ["always", "eventually", "case", "fn", "choose", "pick", "let", "require", "next", "else",
   "in", "notin", "for", "when", "assert"]

/-- A term as an index or an argument. -/
def toAtom : Term → P Atom
  | .int v => pure (.int v)
  | .un .neg (.int v) => pure (.int (-v))
  | .ref [] x false => pure (.name x)
  | _ => throw "an index or an argument that is no name and no literal"

/-- The operator of a comparison. -/
def cmpOp : String → Op2
  | "==" => .eq
  | "!=" => .ne
  | "<" => .lt
  | "<=" => .le
  | ">" => .gt
  | ">=" => .ge
  | "in" => .mem
  | _ => .nmem

mutual

/-- An expression (`expression` of the grammar). -/
partial def pExpr : P Term := do
  skipNl
  let a ← pImpl
  foldOps ["<=>"] (fun _ x y => Term.bin Op2.iff x y) pImpl a

/-- A left fold over one level of operators. -/
partial def foldOps (ops : List String) (mk : String → Term → Term → Term) (next : P Term)
    (a : Term) : P Term := do
  match ← binop ops with
  | some op =>
    let b ← next
    foldOps ops mk next (mk op a b)
  | none => pure a

partial def pImpl : P Term := do
  let a ← pOr
  foldOps ["=>"] (fun _ x y => Term.bin Op2.imp x y) pOr a

partial def pOr : P Term := do
  let a ← pAnd
  foldOps ["||"] (fun _ x y => Term.bin Op2.or x y) pAnd a

partial def pAnd : P Term := do
  let a ← pCmp
  foldOps ["&&"] (fun _ x y => Term.bin Op2.and x y) pCmp a

partial def pCmp : P Term := do
  let a ← pRange
  match ← binop ["subseteq", "??"] with
  | some op => throw s!"the operator {op}"
  | none =>
    let mk := fun (op : String) (x y : Term) => Term.bin (cmpOp op) x y
    foldOps ["==", "!=", "<=", ">=", "<", ">", "in", "notin"] mk pRange a

partial def pRange : P Term := do
  let a ← pSum
  foldOps [".."] (fun _ x y => Term.range x y) pSum a

partial def pSum : P Term := do
  let a ← pProd
  match ← binop ["union"] with
  | some op => throw s!"the operator {op}"
  | none =>
    let mk := fun (op : String) (x y : Term) => Term.bin (if op == "+" then Op2.add else Op2.sub) x y
    foldOps ["+", "-"] mk pProd a

partial def pProd : P Term := do
  let a ← pPrefix
  match ← binop ["intersect", "^"] with
  | some op => throw s!"the operator {op}"
  | none =>
    let mk := fun (op : String) (x y : Term) =>
      Term.bin (if op == "*" then Op2.mul else if op == "//" then Op2.div else Op2.mod) x y
    foldOps ["*", "//", "%"] mk pPrefix a

partial def pPrefix : P Term := do
  skipNl
  match ← peek, ← peek2 with
  | some (.sym "!"), _ =>
    advance
    let a ← pPrefix
    pure (.un .not a)
  | some (.sym "-"), _ =>
    advance
    let a ← pPrefix
    pure (match a with
      | .int v => .int (-v)
      | _ => .un .neg a)
  | some (.word "enabled"), some (.word _) =>
    advance
    match ← pPostfix with
    | .ref path x false => pure (.enabled path x [])
    | .call path x args => pure (.enabled path x args)
    | _ => throw "the operand of enabled"
  | some (.word "all"), _ =>
    advance
    pQuant true
  | some (.word "any"), _ =>
    advance
    pQuant false
  | _, _ => pPostfix

/-- `x in D { body }`, `x in D, y in E { body }`. -/
partial def pQuant (all : Bool) : P Term := do
  match ← peek, ← peek2 with
  | some (.word x), some (.word "in") =>
    advance
    advance
    let dom ← pExpr
    match ← peek with
    | some (.sym ",") =>
      advance
      let inner ← pQuant all
      pure (.quant all x dom inner)
    | _ =>
      let body ← pBlock
      pure (.quant all x dom body)
  | _, _ => throw "all or any with no binder of one name"

/-- `{ let x = e ... body }`. -/
partial def pBlock : P Term := do
  expectSym "{"
  pBlockBody

/-- The inside of a block, and its `}`. -/
partial def pBlockBody : P Term := do
  skipNl
  match ← peek with
  | some (.word "let") =>
    advance
    let x ← expectWord
    expectSym "="
    let v ← pExpr
    let body ← pBlockBody
    pure (.letE x v body)
  | some (.word "derived") => throw "a derived in a block"
  | _ =>
    let e ← pExpr
    skipNl
    expectSym "}"
    pure e

/-- A value with its suffixes: a name, a path, a prime, a call. -/
partial def pPostfix : P Term := do
  match ← peek with
  | some (.num n) =>
    advance
    pure (.int (Int.ofNat n))
  | some (.sym "(") =>
    advance
    let e ← pExpr
    skipNl
    match ← peek with
    | some (.sym ")") =>
      advance
      match ← peek with
      | some (.sym "'") => throw "a prime after a parenthesis"
      | some (.sym ".") => throw "a member of a parenthesis"
      | some (.sym "[") => throw "an index of a parenthesis"
      | _ => pure e
    | _ => throw "a tuple"
  | some (.sym "{") =>
    advance
    skipNl
    match ← peek with
    | some (.sym "}") =>
      advance
      pure .setNil
    | _ => pSetItems
  | some (.word "True") =>
    advance
    pure (.bool true)
  | some (.word "False") =>
    advance
    pure (.bool false)
  | some (.word "if") =>
    advance
    pIf
  | some (.word "unreachable") =>
    advance
    match ← peek, ← peek2 with
    | some (.sym "("), some (.str msg) =>
      advance
      advance
      expectSym ")"
      pure (.unreachable msg)
    | _, _ => throw "unreachable with no text (the form is unreachable(\"text\"))"
  | some (.word w) =>
    if reserved.contains w then throw s!"{w} in a term"
    else
      advance
      pSuffix [] w none
  | some (.str _) => throw "a string"
  | _ => throw "a term that the reader does not read"

/-- The items of a set literal, and its `}`. -/
partial def pSetItems : P Term := do
  let e ← pExpr
  skipNl
  match ← peek with
  | some (.sym ",") =>
    advance
    skipNl
    match ← peek with
    | some (.sym "}") =>
      advance
      pure (.setCons e .setNil)
    | _ =>
      let rest ← pSetItems
      pure (.setCons e rest)
  | some (.sym "}") =>
    advance
    pure (.setCons e .setNil)
  | _ => throw "a collection that is no set of values"

/-- `if c { a } else { b }`. -/
partial def pIf : P Term := do
  let c ← pExpr
  let a ← pBlock
  expectKw "else"
  match ← peek with
  | some (.word "if") =>
    advance
    let b ← pIf
    pure (.ite c a b)
  | _ =>
    let b ← pBlock
    pure (.ite c a b)

/-- The suffixes of a name: `.name`, `[index]`, `'`, `(arguments)`. `done` holds the path
before the last name `x`; `idx` is the index of `x`. -/
partial def pSuffix (done : Path) (x : String) (idx : Option Atom) : P Term := do
  match ← peek, ← peek2 with
  | some (.sym "."), some (.word y) =>
    advance
    advance
    pSuffix (done ++ [{ name := x, index := idx }]) y none
  | some (.sym "."), _ => throw "a position or a member that is no name"
  | some (.sym "["), _ =>
    if idx.isSome then throw "two indexes"
    advance
    let e ← pExpr
    match ← peek with
    | some (.sym "]") =>
      advance
      let a ← toAtom e
      pSuffix done x (some a)
    | _ => throw "a slice"
  | some (.sym "'"), _ =>
    if idx.isSome then throw "a prime after an index"
    advance
    match ← peek with
    | some (.sym "[") => throw "an index after a prime"
    | some (.sym ".") => throw "a member after a prime"
    | some (.sym "(") => throw "a call after a prime"
    | _ => pure (.ref done x true)
  | some (.sym "("), _ =>
    if idx.isSome then throw "a call of an indexed value"
    advance
    let args ← pArgs
    match ← peek with
    | some (.sym "'") => throw "a prime after a call"
    | some (.sym ".") => throw "a member of a call"
    | some (.sym "[") => throw "an index of a call"
    | _ => pure (.call done x args)
  | _, _ =>
    match idx with
    | some a =>
      -- `x[k]` with no path: the read of a state map, kept as the call of the fn `x[]` on the key
      -- (`Maps.lean`, M2). A name that is no map leaves a call of an unknown fn: refused.
      if done.isEmpty then pure (.call [] (x ++ "[]") [a])
      else throw "a value with an index (a map or an instance)"
    | none => pure (.ref done x false)

/-- The arguments of a call, and its `)`. -/
partial def pArgs : P (List Atom) := do
  skipNl
  match ← peek with
  | some (.sym ")") =>
    advance
    pure []
  | _ =>
    match ← peek, ← peek2 with
    | some (.word _), some (.sym ":") => throw "a record"
    | _, _ => pure ()
    let e ← pExpr
    let a ← toAtom e
    skipNl
    match ← peek with
    | some (.sym ",") =>
      advance
      let rest ← pArgs
      pure (a :: rest)
    | some (.sym ")") =>
      advance
      pure [a]
    | _ => throw "the arguments of a call"

end

/-- A path with an optional call, for a statement and a fair clause. -/
def pCallLike : P (Path × String × Option (List Atom)) := do
  match ← pPostfix with
  | .ref path x false => pure (path, x, none)
  | .call path x args => pure (path, x, some args)
  | _ => throw "a statement that is no call"

mutual

/-- `{ statements }` of an action or of the `step` block. -/
partial def pStmts : P (List Stmt) := do
  expectSym "{"
  pStmtList

/-- The statements up to `}`. -/
partial def pStmtList : P (List Stmt) := do
  skipNl
  match ← peek with
  | some (.sym "}") =>
    advance
    pure []
  | _ =>
    let st ← pStmt
    match ← peek with
    | some .nl | some (.sym "}") =>
      let rest ← pStmtList
      pure (st :: rest)
    | _ => throw "two statements on one line"

/-- One statement. -/
partial def pStmt : P Stmt := do
  match ← peek with
  | some (.word "require") =>
    advance
    let e ← pExpr
    pure (.require e)
  | some (.word "assert") =>
    advance
    let nm ← expectWord
    let e ← pBlock
    pure (.assert nm e)
  | some (.word "let") =>
    advance
    let x ← expectWord
    expectSym "="
    let e ← pExpr
    pure (.letS x e)
  | some (.word "next") =>
    advance
    expectSym "{"
    let ws ← pWrites true
    pure (.next ws)
  | some (.word "choose") =>
    advance
    match ← peek with
    | some (.sym "{") =>
      let alts ← pStmts
      pure (.choose alts)
    | _ => pChooseIn
  | some (.word w) =>
    if ["when", "action", "derived", "if", "else"].contains w then throw s!"{w} in an action"
    else
      let (path, x, args) ← pCallLike
      match ← peek with
      | some (.sym "=") => throw "a write outside next"
      | _ => pure (.call path x (args.getD []))
  | _ => throw "a statement that the reader does not read"

/-- `x in D { body }` after `choose`. -/
partial def pChooseIn : P Stmt := do
  match ← peek, ← peek2 with
  | some (.word x), some (.word "in") =>
    advance
    advance
    let dom ← pExpr
    match ← peek with
    | some (.sym ",") =>
      advance
      let inner ← pChooseIn
      pure (.chooseIn x dom [inner])
    | _ =>
      let body ← pStmts
      pure (.chooseIn x dom body)
  | _, _ => throw "choose with a pattern"

/-- The writes of `next { }` (`primed`) or of `init { }`, and the `}`. A call in a block of
writes is the call of an `update`, which the reference does not read: it is refused by its
name (an update evaluates each argument at the call, as a `fn`; the reference does not model that yet, `tests/generated/reference/r10_update_args`). -/
partial def pWrites (primed : Bool) : P (List (String × Term)) := do
  skipNl
  match ← peek with
  | some (.sym "}") =>
    advance
    pure []
  | some (.word w) =>
    if ["if", "next", "derived", "choose"].contains w then throw s!"{w} in a block of writes"
    else
      advance
      if (← peek) == some (.sym "(") then
        throw s!"the call of the update {w}, which the reference does not read"
      if primed then expectSym "'"
      match ← peek with
      | some (.sym "=") =>
        advance
        let e ← pExpr
        let rest ← pWrites primed
        pure ((w, e) :: rest)
      | some (.sym "[") =>
        -- `x'[k] = e` of a state map: the write of the fn name `x[]` with the key as the binder
        -- `let "" = k in e` (`Maps.lean`, `keyedOf`). A keyed write in `init` is refused.
        if !primed then throw "a keyed write in init"
        advance
        let k ← pExpr
        expectSym "]"
        let a ← toAtom k
        expectSym "="
        let e ← pExpr
        let rest ← pWrites primed
        let kt : Term := match a with
          | .int v => .int v
          | .name n => .ref [] n false
        pure ((w ++ "[]", .letE "" kt e) :: rest)
      | some (.sym "|->") =>
        -- `x |-> e` in `init`: the fill of a state map, the write of `x[]` (`Maps.lean`, `fillOf`).
        if primed then throw "a fill in next"
        advance
        let e ← pExpr
        let rest ← pWrites primed
        pure ((w ++ "[]", e) :: rest)
      | _ => throw "a write that is no plain state"
  | _ => throw "a write that the reader does not read"

end

/-- The body of a temporal property: one of the five shapes. -/
def pTemporal : P (TShape × Term × Term) := do
  expectSym "{"
  skipNl
  let w ← expectWord
  expectSym "{"
  skipNl
  let closeOuter : P Unit := do
    skipNl
    expectSym "}"
  if w == "always" then
    match ← peek, ← peek2 with
    | some (.word "eventually"), some (.sym "{") =>
      advance
      let f ← pBlock
      closeOuter
      closeOuter
      pure (.alwaysEventually, f, .bool true)
    | _, _ =>
      match ← attempt (do
          let q ← pBlockBody
          closeOuter
          pure q) with
      | some q => pure (.always, q, .bool true)
      | none =>
        let a ← pOr
        expectSym "=>"
        skipNl
        expectKw "eventually"
        let b ← pBlock
        closeOuter
        closeOuter
        pure (.leadsTo, a, b)
  else if w == "eventually" then
    match ← peek, ← peek2 with
    | some (.word "always"), some (.sym "{") =>
      advance
      let f ← pBlock
      closeOuter
      closeOuter
      pure (.eventuallyAlways, f, .bool true)
    | _, _ =>
      let q ← pBlockBody
      closeOuter
      pure (.eventually, q, .bool true)
  else throw "a temporal shape that the reference does not read"

/-- The declarations of a file: the tokens between two line ends outside each bracket. -/
def splitDecls (ts : List Tok) : List (List Tok) := Id.run do
  let mut out : List (List Tok) := []
  let mut cur : List Tok := []
  let mut depth : Nat := 0
  for t in ts do
    match t with
    | .nl =>
      if depth == 0 then
        if !cur.isEmpty then out := out ++ [cur.reverse]
        cur := []
      else cur := t :: cur
    | .sym s =>
      if s == "{" || s == "(" || s == "[" then depth := depth + 1
      if s == "}" || s == ")" || s == "]" then depth := depth - 1
      cur := t :: cur
    | _ => cur := t :: cur
  if !cur.isEmpty then out := out ++ [cur.reverse]
  return out

/-- Runs a reader on the tokens of one declaration; each token must be read. -/
def runP {α : Type} (p : P α) (ts : List Tok) : Except String α :=
  match p ts with
  | .ok (a, rest) =>
    if (rest.filter (· != Tok.nl)).isEmpty then .ok a else .error "more text than the reader reads"
  | .error e => .error e

/-- The names of the parameters of an action; a type is skipped. -/
def paramNames (ts : List Tok) : List String × List Tok := Id.run do
  match ts with
  | .sym "(" :: rest =>
    let mut names : List String := []
    let mut depth : Nat := 1
    let mut fresh := true
    let mut left := rest
    for t in rest do
      if depth == 0 then break
      left := left.tail
      match t with
      | .sym "(" => depth := depth + 1
      | .sym "[" => depth := depth + 1
      | .sym ")" => depth := depth - 1
      | .sym "]" => depth := depth - 1
      | .sym "," => if depth == 1 then fresh := true
      | .word w =>
        if fresh && depth == 1 then
          names := names ++ [w]
          fresh := false
      | _ => pure ()
    return (names, left)
  | _ => return ([], ts)

/-- The names of a `run` clause: `run a`, `run a, b`. -/
def runNames (ts : List Tok) : Except String (List String) :=
  let names := ts.filterMap (fun t => match t with
    | .word w => some w
    | _ => none)
  if ts.all (fun t => match t with
      | .word _ => true
      | .sym "," => true
      | _ => false) && !names.isEmpty then .ok names
  else .error "a run clause that is no list of scenario names"

/-- The clauses of the spec `name`: one `SpecDecl`, kept apart from the other specs of the file
(`Select.lean`). A clause that the reference does not read refuses the jobs of this spec only. -/
def readSpec (f : File) (name : String) (ts : List Tok) : File := Id.run do
  let inner := (ts.drop 1).dropLast
  let mut sp : SpecDecl := { name := name }
  let mut f := f
  for cl in splitDecls inner do
    match cl with
    | .word "fair" :: rest =>
      match runP pCallLike rest with
      | .ok (path, x, args) => sp := { sp with fairs := sp.fairs ++ [{ path := path, name := x, args := args }] }
      | .error e => sp := { sp with refusals := sp.refusals ++ [s!"a fair clause: {e}"] }
    | .word "allow" :: .word "Deadlock" :: _ => sp := { sp with allowDeadlock := true }
    | .word "action" :: .word "constraint" :: rest =>
      match runP pExpr rest with
      | .ok e => sp := { sp with constraints := sp.constraints ++ [e] }
      | .error e => sp := { sp with refusals := sp.refusals ++ [s!"an action constraint: {e}"] }
    | .word "run" :: rest =>
      match runNames rest with
      | .ok ns => sp := { sp with runs := sp.runs ++ ns }
      | .error e => sp := { sp with refusals := sp.refusals ++ [e] }
    | .word "check" :: _ => pure ()
    | .word "expect" :: _ => pure ()
    | .word "refines" :: .word x :: _ =>
      let no : PropKind := .refused "a refines job is not in the reference"
      f := { f with props := f.props ++ [{ name := x, kind := no, body := .bool true },
        { name := x ++ ".fairness", kind := no, body := .bool true }] }
    | .word w :: _ => sp := { sp with refusals := sp.refusals ++ [s!"a spec clause {w}"] }
    | _ => sp := { sp with refusals := sp.refusals ++ ["a spec clause that the reader does not read"] }
  return { f with specDecls := f.specDecls ++ [sp] }

/-- `scenario name { param = value ... }`: the value of each param, as written. -/
def readScenario (f : File) (name : String) (ts : List Tok) : File :=
  match ts with
  | .sym "{" :: more =>
    match runP (pWrites false) more with
    | .ok ws => { f with scenarios := f.scenarios ++ [{ name := name, values := ws }] }
    | .error e => { f with refusals := f.refusals ++ [s!"the scenario {name}: {e}"] }
  | _ => { f with refusals := f.refusals ++ [s!"the scenario {name}: no block"] }

/-- A type is `Int`, or a range of two terms. -/
def readType (ts : List Tok) : Except String (Option (Term × Term)) :=
  match ts with
  | [] => .ok none
  | [.sym ":", .word "Int"] => .ok none
  | .sym ":" :: rest =>
    match runP pExpr rest with
    | .ok (.range lo hi) => .ok (some (lo, hi))
    | _ => .error "a type that is no Int and no range"
  | _ => .error "a type that is no Int and no range"

/-- The tokens of a key set `state x[K]`: those before the `]` that closes it, and those after.
`d` is the depth of brackets inside the key set, `acc` the tokens so far, reversed. -/
def splitBracket : Nat → List Tok → List Tok → Option (List Tok × List Tok)
  | _, _, [] => none
  | d, acc, t :: rest =>
    if t == .sym "]" then
      (match d with
       | 0 => some (acc.reverse, rest)
       | d' + 1 => splitBracket d' (t :: acc) rest)
    else if t == .sym "[" then splitBracket (d + 1) (t :: acc) rest
    else splitBracket d (t :: acc) rest

/-- The type of a state or a param: `Int`, a range, `Bool`, or the name of a type (an enum type:
`finishProject` refuses another type). No type: `Int`, and `inferKinds` reads the `init` value. -/
def readKindType (ts : List Tok) : Except String (Option (Term × Term) × SKind) :=
  match ts with
  | [.sym ":", .word "Bool"] => .ok (none, .bool)
  | [.sym ":", .word "Int"] => .ok (none, .int)
  | [.sym ":", .word t] =>
    if t.front.isUpper then .ok (none, .enum t) else (readType ts).map (·, .int)
  | _ => (readType ts).map (·, .int)

/-- The cases of `type T { A B ... }`: names, one per line or with commas. Another form (a record,
a constructor with fields, a type with parameters) is none. -/
def enumCases (ts : List Tok) : Option (List String) :=
  match ts with
  | .sym "{" :: rest =>
    match rest.reverse with
    | .sym "}" :: body =>
      let body := body.reverse
      if body.all (fun t => match t with
          | .word _ => true
          | .nl => true
          | .sym "," => true
          | _ => false) then
        let cs := body.filterMap (fun t => match t with
          | .word w => some w
          | _ => none)
        if cs.isEmpty then none else some cs
      else none
    | _ => none
  | _ => none

/-- The arguments of an `inst` line, and its `)`. -/
partial def pInstArgs : P (List (String × Term)) := do
  skipNl
  match ← peek with
  | some (.sym ")") =>
    advance
    pure []
  | _ =>
    let x ← expectWord
    expectSym "="
    let e ← pExpr
    skipNl
    match ← peek with
    | some (.sym ",") =>
      advance
      let rest ← pInstArgs
      pure ((x, e) :: rest)
    | _ =>
      expectSym ")"
      pure [(x, e)]

/-- One `inst` line. -/
def pInst : P Inst := do
  let nm ← expectWord
  let index ← (do
    match ← peek with
    | some (.sym "[") =>
      advance
      let b ← expectWord
      expectKw "in"
      let dom ← pExpr
      expectSym "]"
      pure (some (b, dom))
    | _ => pure none)
  expectSym "="
  let module ← expectWord
  expectSym "("
  let as ← pInstArgs
  match ← peek with
  | some (.word "maps") =>
    advance
    expectSym "{"
    let ws ← pWrites false
    pure { name := nm, index := index, module := module, args := as, maps := some ws }
  | _ => pure { name := nm, index := index, module := module, args := as, maps := none }

/-- A declaration with its first word `w` taken away, when it starts with `w`. -/
def stripWord (w : String) : List Tok → List Tok
  | .word v :: rest => if v == w then rest else .word v :: rest
  | ts => ts

/-- One declaration of a file, after `pub` and `env`. -/
def readBare (f : File) (ts : List Tok) : File :=
  let nameOf (rest : List Tok) : String :=
    match rest with
    | .word w :: _ => w
    | _ => "?"
  match ts with
  | .word "use" :: rest =>
    let pathToks := rest.takeWhile (fun t => t != .word "as" && t != .sym "*" && t != .sym "{")
    let after := rest.drop pathToks.length
    let name := String.join (pathToks.map (fun t =>
      match t with
      | .word w => w
      | .num n => toString n
      | .sym s => s
      | _ => "?"))
    if name.contains ':' then { f with refusals := f.refusals ++ [s!"a use of the built-in library {name}"] }
    else
      match after with
      | [] => { f with uses := f.uses ++ [{ file := name, sel := .plain }] }
      | [.sym "*"] => { f with uses := f.uses ++ [{ file := name, sel := .star }] }
      | .sym "{" :: more =>
        let ns := more.filterMap (fun t =>
          match t with
          | .word w => some w
          | _ => none)
        if more.contains (.sym "*") then { f with uses := f.uses ++ [{ file := name, sel := .star }] }
        else { f with uses := f.uses ++ [{ file := name, sel := .names ns }] }
      | _ => { f with refusals := f.refusals ++ ["a use line with as"] }
  | .word "inst" :: rest =>
    match runP pInst rest with
    | .ok i => { f with insts := f.insts ++ [i] }
    | .error e => { f with refusals := f.refusals ++ [s!"an inst line: {e}"] }
  | .word "state" :: .word x :: .sym "[" :: rest =>
    match splitBracket 0 [] rest with
    | none => { f with refusals := f.refusals ++ [s!"the state {x}: a key set with no ]"] }
    | some (kts, after) =>
      match runP pExpr kts with
      | .error e => { f with refusals := f.refusals ++ [s!"the state {x}: a key set that the reader does not read ({e})"] }
      | .ok kset =>
        match readKindType after with
        | .ok (r, k) =>
          { f with states := f.states ++ [{ name := x, range := r, kind := k }]
                   maps := f.maps ++ [(x, kset)] }
        | .error e => { f with refusals := f.refusals ++ [s!"the state {x}: {e}"] }
  | .word "state" :: .word x :: rest =>
    match readKindType rest with
    | .ok (r, k) => { f with states := f.states ++ [{ name := x, range := r, kind := k }] }
    | .error e => { f with refusals := f.refusals ++ [s!"the state {x}: {e}"] }
  | .word "param" :: .word x :: rest =>
    match readKindType rest with
    | .ok (none, _) => { f with params := f.params ++ [x] }
    | _ => { f with unread := f.unread ++ [(x, "param with a range or a type that is no Int, no Bool and no enum")] }
  | .word "type" :: .word x :: rest =>
    match enumCases rest with
    | some cs => { f with enums := f.enums ++ [(x, cs)] }
    | none => { f with unread := f.unread ++ [(x, "type")] }
  | .word "const" :: .word x :: rest =>
    -- The checker checks the range of a const before the search (since
    -- 2026-11-13 "k is outside its declared range" stops each job). The reference does not
    -- model the check: a const with a range, or with a type that is no `Int` and no `Bool`
    -- (a range can stand inside it), makes every job refused.
    let ty := rest.takeWhile (· != .sym "=")
    let value := (rest.dropWhile (· != .sym "=")).drop 1
    if !(ty.isEmpty || ty == [.sym ":", .word "Int"] || ty == [.sym ":", .word "Bool"]) then
      { f with refusals := f.refusals ++
          [s!"the const {x} has a range or a type that is no Int and no Bool (the check of its value is not modelled)"] }
    else
    match runP pExpr value with
    | .ok e => { f with consts := f.consts ++ [(x, e)] }
    | .error e => { f with unread := f.unread ++ [(x, s!"const that the reader does not read ({e})")] }
  | .word "init" :: rest =>
    match rest with
    | .sym "{" :: more =>
      match runP (pWrites false) more with
      | .ok ws => { f with init := some [.next ws] }
      | .error e => { f with init := some [.refuse s!"an init: {e}"] }
    | _ => { f with init := some [.refuse "an init that is no block"] }
  | .word "action" :: .word x :: rest =>
    let (ps, body) := paramNames rest
    match runP pStmts body with
    | .ok stmts => { f with actions := f.actions ++ [{ name := x, params := ps, body := stmts }] }
    | .error e => { f with actions := f.actions ++ [{ name := x, params := ps, body := [.refuse s!"the action {x}: {e}"] }] }
  | .word "fn" :: .word x :: rest =>
    let (ps, more) := paramNames rest
    match runP pBlock (more.dropWhile (· != .sym "{")) with
    | .ok e => { f with fns := f.fns ++ [{ name := x, params := ps, body := e }] }
    | .error e => { f with unread := f.unread ++ [(x, s!"fn that the reader does not read ({e})")] }
  | .word "derived" :: .word x :: .sym "=" :: rest =>
    match runP pExpr rest with
    | .ok e => { f with deriveds := f.deriveds ++ [(x, e)] }
    | .error e => { f with unread := f.unread ++ [(x, s!"derived that the reader does not read ({e})")] }
  | .word "step" :: rest =>
    match runP pStmts rest with
    | .ok stmts => { f with step := some stmts }
    | .error e => { f with step := some [.refuse s!"the step block: {e}"] }
  | .word "invariant" :: .word x :: rest =>
    match runP pBlock rest with
    | .ok e => { f with props := f.props ++ [{ name := x, kind := .invariant, body := e }] }
    | .error e => { f with props := f.props ++ [{ name := x, kind := .refused e, body := .bool true }] }
  | .word "reach" :: .word x :: rest =>
    match runP pBlock rest with
    | .ok e => { f with props := f.props ++ [{ name := x, kind := .reach, body := e }] }
    | .error e => { f with props := f.props ++ [{ name := x, kind := .refused e, body := .bool true }] }
  | .word "temporal" :: .word x :: rest =>
    match runP pTemporal rest with
    | .ok (shape, a, b) =>
      { f with props := f.props ++ [{ name := x, kind := .temporal shape, body := a, goal := b }] }
    | .error e =>
      let why := s!"a temporal property outside the five shapes of the reference ({e})"
      { f with props := f.props ++ [{ name := x, kind := .refused why, body := .bool true }] }
  | .word "spec" :: .word x :: rest => readSpec f x rest
  | .word "scenario" :: .word x :: rest => readScenario f x rest
  | .word w :: rest =>
    if ["type", "fn", "derived", "update", "process"].contains w then
      { f with unread := f.unread ++ [(nameOf rest, w)] }
    else { f with refusals := f.refusals ++ [s!"a declaration that starts with {w}"] }
  | _ => { f with refusals := f.refusals ++ ["a declaration that the reader does not read"] }

/-- ONE DECLARATION OF A FILE. `pub` changes no meaning. `env` changes no transition relation
(language reference, "Environment actions"; the checker reads the flag only for warnings and the
liveness diagnosis, `src/trace/warnings.rs`, `src/trace/liveness.rs`), so `env action a` is read as
`action a` (`readDecl_env`). Exact while `process` is not read: in the checker an `env` member stays
out of a process group (`src/parser/process/members.rs`); a project with a `process` and an `env`
action is refused (`envProcessRefusal`). -/
def readDecl (f : File) (ts : List Tok) : File :=
  readBare f (stripWord "env" (stripWord "pub" ts))

/-- `stripWord` leaves a declaration that does not start with `w` as it is. -/
theorem stripWord_other (w : String) (ts : List Tok) (h : ∀ rest, ts ≠ .word w :: rest) :
    stripWord w ts = ts := by
  match ts with
  | [] => rfl
  | .word v :: rest =>
    by_cases hv : v = w
    · subst hv
      exact absurd rfl (h rest)
    · simp [stripWord, hv]
  | .num _ :: _ => rfl
  | .sym _ :: _ => rfl
  | .nl :: _ => rfl
  | .str _ :: _ => rfl

/-- THE RULE OF `env` IN THE READER: `env` before a declaration changes nothing that the reader
builds. (Before 2026-11-17 the reader put `env action a` in `unread` under the name `action`, and a
call of `a` was refused: this statement was false.) -/
theorem readDecl_env (f : File) (ts : List Tok) (hp : ∀ rest, ts ≠ .word "pub" :: rest)
    (he : ∀ rest, ts ≠ .word "env" :: rest) :
    readDecl f (.word "env" :: ts) = readDecl f ts := by
  have h1 : stripWord "pub" (.word "env" :: ts) = .word "env" :: ts := by simp [stripWord]
  have h2 : stripWord "env" (.word "env" :: ts) = ts := by simp [stripWord]
  simp only [readDecl, h1, h2, stripWord_other "pub" ts hp, stripWord_other "env" ts he]

/-- A name at an index or as an argument of a fair line WITH a call is read as the value of a
`const` of the same file whose value is an integer literal: the checker reads the value of the
declaration (`fair cs[k].go()` with `const k: Int = 1` is the fairness of `cs[1]`). Another name
stays a name, and `fairErr` refuses it., item
4. -/
def fairValue (f : File) : Atom → Atom
  | .name x =>
    match f.consts.lookup x with
    | some (.int v) => .int v
    | _ => .name x
  | .int v => .int v

/-- Each fair line with a call of a file, with `fairValue` at each index and argument. A fair
line with no call keeps its names (an index there must be a free name, `fairDeclErr`). -/
def fairValues (f : File) : File :=
  let one := fun (fl : Fair) =>
    match fl.args with
    | none => fl
    | some as =>
      { fl with path := fl.path.map (fun sg => { sg with index := sg.index.map (fairValue f) })
                args := some (as.map (fairValue f)) }
  { f with fairs := f.fairs.map one
           specDecls := f.specDecls.map (fun sp => { sp with fairs := sp.fairs.map one }) }

/-- The name of each declaration of a text that starts with `env` (after `pub`). -/
def envNames (text : String) : List String :=
  (splitDecls (tokens text.toList #[]).toList).filterMap (fun d =>
    match stripWord "pub" d with
    | .word "env" :: .word _ :: .word x :: _ => some x
    | .word "env" :: _ => some "?"
    | _ => none)

/-- One file from its text. The names of its `env` declarations are kept apart (`File.envs`), for
`envProcessRefusal` only. -/
def readFile (name : String) (text : String) : File :=
  { fairValues ((splitDecls (tokens text.toList #[]).toList).foldl readDecl { name := name }) with
    envs := envNames text }

/-- THE LIMIT OF THE RULE OF `env`: in the checker an `env` member of a process stays out of the
process group (`src/parser/process/members.rs`), the one place where `env` changes the transition
relation. The reference does not read `process`, so a project with a `process` and an `env`
declaration is refused. -/
def envProcessMsg : String :=
  "an env action in a project with a process (env leaves a member out of a process group, which the reference does not read)"

def envProcessRefusal (p : Project) : Project :=
  if p.files.any (fun f => !f.envs.isEmpty) && p.files.any (fun f => f.unread.any (·.2 == "process")) then
    { p with files := p.files.map (fun f =>
        if f.name == p.entry then
          { f with refusals := f.refusals ++ [envProcessMsg] }
        else f) }
  else p

/-- AN ENV ACTION AND A PROCESS ARE REFUSED: when a file of the project declares an `env` action,
a file has a `process`, and a file is the entry, the entry carries the refusal. -/
theorem envProcessRefusal_refuses {p : Project} {f : File}
    (he : p.files.any (fun f => !f.envs.isEmpty) = true)
    (hp : p.files.any (fun f => f.unread.any (·.2 == "process")) = true)
    (hf : f ∈ p.files) (hn : f.name = p.entry) :
    envProcessMsg ∈ (envProcessRefusal p).files.flatMap (·.refusals) := by
  unfold envProcessRefusal
  rw [if_pos (by rw [he, hp]; rfl)]
  refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨f, hf, rfl⟩, ?_⟩
  simp [hn]

/-- The value of `x` in an `init` block of a file, as written. -/
def initValue (f : File) (x : String) : Option Term :=
  match f.init with
  | some [.next ws] => ws.lookup x
  | _ => none

/-- THE KIND OF A STATE WITH NO TYPE (not proved): from its `init` value, as the checker infers it
(`src/check/declaration_inference.rs`): a Boolean literal gives `Bool`, the name of a case gives
its enum type; else `Int`. A wrong kind gives a fault or a rejection, never an acceptance: a read
or a write of a value of another kind is a fault (`encode_kind_fault`). A state of an enum kind
whose type is no enum type of the project refuses the model. -/
def inferKinds (p : Project) : Project :=
  let tbl := enumTable p
  let caseType := fun (c : String) =>
    match tbl.filter (fun e => e.2.contains c) with
    | [e] => some e.1
    | _ => none
  { p with files := p.files.map (fun f =>
      let states := f.states.map (fun d =>
        if d.kind == .int && d.range.isNone then
          -- A state map takes its kind from its fill `x |-> v` (the write of `x[]`): C5.
          match initValue f (if f.maps.any (·.1 == d.name) then d.name ++ "[]" else d.name) with
          | some (.bool _) => { d with kind := .bool }
          | some (.ref [] c false) =>
            match caseType c with
            | some t => { d with kind := .enum t }
            | none => d
          | _ => d
        else d)
      let bad := states.filter (fun d => match d.kind with
        | .enum t => !tbl.any (·.1 == t)
        | _ => false)
      { f with
        states := states
        refusals := f.refusals ++ bad.map (fun d =>
          s!"the state {d.name}: a type that is no Int, no Bool, no range and no enum") }) }

/-- Two enum types of one name in two files (each module may declare its own `Phase`): the
reference names a type by its name only (`Values.lean`, `EnumTable`), so such a project is refused. -/
def enumNameRefusal (p : Project) : Project :=
  let names := (p.files.flatMap (·.enums)).map (·.1)
  match names.find? (fun T => names.count T > 1) with
  | some T =>
    { p with files := p.files.map (fun f =>
        if f.name == p.entry then
          { f with refusals := f.refusals ++ [s!"two enum types named {T} in two files"] }
        else f) }
  | none => p

/-- The rules that the reader applies to a project after it reads its files (`ReadRules.lean`):
a primed read in a `next` value, a fair clause of a plain wrapper; then the limit of `env`. -/
def finishProject (p : Project) : Project :=
  enumNameRefusal (envProcessRefusal (resolveFairs (resolvePrimes (inferKinds (withCases p)))))

/-- The files of a project from the entry: the entry and each file that a `use` line
reaches, under the folder of the entry. -/
partial def loadFiles (root : System.FilePath) (todo : List String) (done : List File) :
    IO (List File) := do
  match todo with
  | [] => pure done
  | nm :: rest =>
    if done.any (·.name == nm) then loadFiles root rest done
    else
      let path := root / (nm ++ ".tal")
      if ← path.pathExists then
        let text ← IO.FS.readFile path
        let f := readFile nm text
        loadFiles root (rest ++ f.uses.map (·.file)) (done ++ [f])
      else loadFiles root rest done

/-- The project of an entry file. -/
def loadProject (entry : System.FilePath) : IO Project := do
  let root : System.FilePath := match entry.parent with
    | some d => if d.toString.isEmpty then "." else d
    | none => "."
  let name := entry.fileStem.getD "main"
  let files ← loadFiles root [name] []
  -- The two rules of the language that the reader applies (`ReadRules.lean`): a primed read in
  -- a `next` value, and a fair clause of a plain wrapper.
  pure (finishProject { files := files, entry := name })

/-- The lines of the result of one project: the count of states, then one line per job with a
tab between the name, the verdict and the indexes that fail. -/
def renderOne (p : Project) (budget : Nat) : List String :=
  match check p budget with
  | .error e => [s!"all\t{(refusal e).word}"]
  | .ok (n, js) =>
    s!"states\t{n}" :: js.map (fun j =>
      s!"job\t{j.job}\t{j.verdict.word}\t{", ".intercalate j.indexes}")

/-- THE LINES OF THE RESULT: those of the project of each pair (spec, scenario) of the model
(`Select.lean`, `pairsOf`). A model with one pair gives the lines of that pair alone; a model with
more pairs gives a line `pair`, the spec and the scenario, before the lines of each pair. -/
def render (p : Project) (budget : Nat) : List String :=
  let one := fun (pr : String × String) =>
    match selectProject p pr.1 pr.2 with
    | .ok q =>
      match expandMaps q with
      | .ok (_, q') => renderOne q' budget
      | .error e => [s!"all\t{(refusal e).word}"]
    | .error e => [s!"all\t{(refusal e).word}"]
  match pairsOf p with
  | [pr] => one pr
  | prs => prs.flatMap (fun pr => s!"pair\t{pr.1}\t{pr.2}" :: one pr)

end Talia.Ref
