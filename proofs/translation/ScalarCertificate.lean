import ScalarNext

namespace Talia.ScalarNext
open Lean

-- Matching Serde's externally tagged constructors lets Lean's standard deriving
-- machinery decode the actual IR. No Python translation into Lean text is used.
structure Packet where
  format : Nat
  state_names : List String
  initial : List Scalar
  input : List (Slot Scalar)
  output : Formula Scalar
  deriving FromJson, ToJson, Repr

def asciiLetter (char : Char) : Bool :=
  ('a' ≤ char && char ≤ 'z') || ('A' ≤ char && char ≤ 'Z')

def identifier (name : String) : Bool :=
  match name.toList with
  | [] => false
  | first :: rest => (asciiLetter first || first == '_') &&
      rest.all (fun char => asciiLetter char || char.isDigit || char == '_')

def wellFormed (packet : Packet) : Bool :=
  packet.format == 1 && !packet.state_names.isEmpty &&
  packet.state_names.all identifier &&
  packet.state_names.eraseDups.length == packet.state_names.length &&
  packet.initial.length == packet.state_names.length &&
  packet.input.map Slot.key == List.range packet.state_names.length &&
  packet.input.all (fun slot => match slot.rhs with
    | none => true
    | some (.literal _) => true
    | some (.read key) => key < packet.state_names.length)

-- Quote constructs typed Lean syntax from already decoded data. It does not
-- evaluate target meaning or reconstruct the expected output of translation.
private def quoteInt : Int → Lean.Term
  | .ofNat value => Syntax.mkCApp ``Int.ofNat #[quote value]
  | .negSucc value => Syntax.mkCApp ``Int.negSucc #[quote value]

instance : Quote Scalar where
  quote
    | .boolean value => Syntax.mkCApp ``Scalar.boolean #[quote value]
    | .integer value => Syntax.mkCApp ``Scalar.integer #[quoteInt value]
instance : Quote (Rhs Scalar) where
  quote
    | .literal value => Syntax.mkCApp ``Rhs.literal #[quote value]
    | .read key => Syntax.mkCApp ``Rhs.read #[quote key]
instance : Quote (Slot Scalar) where
  quote slot := Syntax.mkCApp ``Slot.mk #[quote slot.key, quote slot.rhs]
instance : Quote (Term Scalar) where
  quote
    | .literal value => Syntax.mkCApp ``Term.literal #[quote value]
    | .before key => Syntax.mkCApp ``Term.before #[quote key]
    | .after key => Syntax.mkCApp ``Term.after #[quote key]
instance : Quote (Clause Scalar) where
  quote
    | .equal left right => Syntax.mkCApp ``Clause.equal #[quote left, quote right]
    | .unchanged key => Syntax.mkCApp ``Clause.unchanged #[quote key]
private def quoteFormula : Formula Scalar → Lean.Term
  | .truth => mkCIdent ``Formula.truth
  | .atom clause => Syntax.mkCApp ``Formula.atom #[quote clause]
  | .both left right => Syntax.mkCApp ``Formula.both #[quoteFormula left, quoteFormula right]
instance : Quote (Formula Scalar) := ⟨quoteFormula⟩
instance : Quote Packet where
  quote packet := Syntax.mkCApp ``Packet.mk #[quote packet.format, quote packet.state_names,
    quote packet.initial, quote packet.input, quote packet.output]

open Elab Command in
elab "certify_scalar_from_env" : command => do
  let some path ← IO.getEnv "TALIA_SCALAR_IR" | throwError "TALIA_SCALAR_IR must name a scalar IR JSON file"
  let text ← IO.FS.readFile path
  let json ← match Json.parse text with
    | .ok value => pure value
    | .error message => throwError "invalid scalar IR JSON: {message}"
  let packet : Packet ← match (fromJson? json : Except String Packet) with
    | .ok value => pure value
    | .error message => throwError "invalid scalar IR data: {message}"
  let value := quote packet
  let packetId := mkIdent `certifiedPacket
  let wellFormedId := mkIdent `packetWellFormed
  let acceptedId := mkIdent `accepted
  let preservationId := mkIdent `preserves_all_states
  elabCommand (← `(def $packetId : Packet := $value))
  elabCommand (← `(theorem $wellFormedId : wellFormed $packetId = true := by decide))
  elabCommand (← `(theorem $acceptedId : validates ($packetId).input ($packetId).output = true := by decide))
  elabCommand (← `(theorem $preservationId (before after : State Scalar) :
    targetMeaning ($packetId).output before after ↔ sourceMeaning ($packetId).input before after :=
      validation_sound ($packetId).input ($packetId).output $acceptedId before after))
  elabCommand (← `(#print axioms $preservationId))

end Talia.ScalarNext
