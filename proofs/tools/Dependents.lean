import Lean

/-!
# The constants that each declaration of `proofs/Talia` uses, read from Lean

`scripts/lean/lean_dependents.py` runs this program:

    lean --run tools/Dependents.lean BUILD MODULE...

`BUILD` holds the `.olean` files of the modules. The program imports the modules and
prints one JSON object per line for each constant that a module of `Talia` declares: its
name, its kind, its module, whether Lean made it (an auxiliary constant), the constants of
`Talia` that its type and its value use (`ConstantInfo.getUsedConstantsAsSet`: the proof
term itself, not its text), the inductive type of a constructor or a projection, and its
doc comment. It is not part of the library `Talia`.
-/

open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- A constant that Lean made, not one written in a file. -/
def isAux (env : Environment) (n : Name) : Bool :=
  n.isInternal || Meta.isMatcherCore env n || isAuxRecursor env n || isNoConfusion env n ||
    (match n with
     | .str _ s => s ∈ ["injEq", "inj", "sizeOf_spec", "ext_iff", "ext", "eq_def"] ||
         s.startsWith "proof_" || s.startsWith "match_" || s.startsWith "eq_"
     | _ => false)

/-- The inductive type of a constructor, a recursor or a projection. -/
def parentOf (env : Environment) (n : Name) : Option Name :=
  match env.find? n with
  | some (.ctorInfo c) => some c.induct
  | some (.recInfo r) => r.all.head?
  | _ => (env.getProjectionFnInfo? n).bind fun p =>
      match env.find? p.ctorName with
      | some (.ctorInfo c) => some c.induct
      | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.eprintln "usage: lean --run tools/Dependents.lean BUILD MODULE..."
    return 2
  | build :: mods =>
    initSearchPath (← findSysroot) [build]
    let env ← importModules (mods.map fun m => ({ module := m.toName } : Import)).toArray {}
    let names := env.header.moduleNames
    let inTalia (n : Name) : Bool :=
      match env.getModuleIdxFor? n with
      | some idx => (names[idx.toNat]?.map (·.getRoot == `Talia)).getD false
      | none => false
    for (n, info) in env.constants.map₁.toList do
      if !inTalia n then continue
      let used := info.getUsedConstantsAsSet.toList.filter fun u => inTalia u && u != n
      let doc ← findDocString? env n
      let modName := match env.getModuleIdxFor? n with
        | some idx => (names[idx.toNat]?.map toString).getD ""
        | none => ""
      let json := Json.mkObj [
        ("name", toJson n.toString),
        ("kind", toJson (kindOf info)),
        ("module", toJson modName),
        ("aux", toJson (isAux env n)),
        ("parent", toJson ((parentOf env n).map (·.toString))),
        ("uses", toJson (used.map (·.toString))),
        ("doc", toJson doc)]
      IO.println json.compress
    return 0
