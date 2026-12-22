/-!
# The reference: a reader of JSON text

`talia-ref --trace` reads the report of `talia check --json`
with this reader and with no module of `Lean`: the module `Lean.Data.Json` links the Lean
compiler library into the program (174 MB, where the program without it is about 12 MB).

LIMITS. This file is a program, NOT a part of the proofs, as `Read.lean` and `TraceRead.lean`
are: no theorem says that it reads JSON as RFC 8259 defines it. Its rules are strict, so that a
text it does not understand is never read as a claim:
- the whole input is one JSON value, with only white space after it;
- a key that is twice in one object rejects the text (no "the last one wins");
- a string is UTF-8, with no control character and no lone surrogate escape;
- a number is an integer (`.int`) or, with a fraction or an exponent, a number whose value is
  not read (`.real`): a claim that needs an integer rejects it;
- the text nests at most `maxDepth` arrays and objects, so a deep text gives an error, not a
  stack overflow.
-/

namespace Talia.Ref.JsonText

/-- A JSON value. An object keeps its fields in the order of the text. -/
inductive J where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | real
  | str (s : String)
  | arr (xs : Array J)
  | obj (kvs : Array (String × J))
  deriving Inhabited

/-- The most arrays and objects inside one another. A report of `talia check --json` nests
about 20 (a value in a map in a change of a step of a trace of a job). -/
def maxDepth : Nat := 256

/-- The byte of a character of the ASCII range. -/
def ch (c : Char) : UInt8 := c.toNat.toUInt8

/-- The byte at `i`, if the text has one. -/
def at? (b : ByteArray) (i : Nat) : Option UInt8 :=
  if i < b.size then some b[i]! else none

def isDigit (c : UInt8) : Bool := ch '0' ≤ c && c ≤ ch '9'

/-- The first byte at or after `i` that is no white space. -/
partial def skipWs (b : ByteArray) (i : Nat) : Nat :=
  match at? b i with
  | some c => if c == ch ' ' || c == ch '\t' || c == ch '\n' || c == ch '\r' then skipWs b (i + 1) else i
  | none => i

/-- The digits at `i`: their value and the place after them. -/
partial def digits (b : ByteArray) (i : Nat) (acc : Nat) (count : Nat) : Nat × Nat × Nat :=
  match at? b i with
  | some c => if isDigit c then digits b (i + 1) (acc * 10 + (c - ch '0').toNat) (count + 1) else (acc, i, count)
  | none => (acc, i, count)

/-- A number at `i` (RFC 8259, section 6). -/
def number (b : ByteArray) (i : Nat) : Except String (J × Nat) := do
  let neg := at? b i == some (ch '-')
  let j := if neg then i + 1 else i
  let (n, k) ← match at? b j with
    | some c =>
      if c == ch '0' then pure (0, j + 1)
      else if isDigit c then
        let (n, k, _) := digits b j 0 0
        pure (n, k)
      else throw s!"a number with no digit at byte {j}"
    | none => throw "the text ends inside a number"
  let (frac, k) ← if at? b k == some (ch '.') then
      let (_, k', count) := digits b (k + 1) 0 0
      if count == 0 then throw s!"a fraction with no digit at byte {k + 1}" else pure (true, k')
    else pure (false, k)
  let (exp, k) ← if at? b k == some (ch 'e') || at? b k == some (ch 'E') then
      let s := if at? b (k + 1) == some (ch '+') || at? b (k + 1) == some (ch '-') then k + 2 else k + 1
      let (_, k', count) := digits b s 0 0
      if count == 0 then throw s!"an exponent with no digit at byte {s}" else pure (true, k')
    else pure (false, k)
  if frac || exp then pure (.real, k)
  else pure (.int (if neg then -(n : Int) else (n : Int)), k)

/-- The value of a hexadecimal digit. -/
def hexVal (c : UInt8) : Option Nat :=
  if isDigit c then some (c - ch '0').toNat
  else if ch 'a' ≤ c && c ≤ ch 'f' then some ((c - ch 'a').toNat + 10)
  else if ch 'A' ≤ c && c ≤ ch 'F' then some ((c - ch 'A').toNat + 10)
  else none

/-- The four hexadecimal digits at `i` (`\uXXXX`). -/
def hex4 (b : ByteArray) (i : Nat) : Except String Nat := do
  let mut v := 0
  for k in [0:4] do
    match (at? b (i + k)).bind hexVal with
    | some d => v := v * 16 + d
    | none => throw s!"a \\u escape with no four hexadecimal digits at byte {i}"
  pure v

/-- The UTF-8 bytes of a code point, after `acc`. -/
def pushCode (acc : ByteArray) (u : Nat) : ByteArray :=
  if u < 0x80 then acc.push u.toUInt8
  else if u < 0x800 then (acc.push (0xC0 + u / 64).toUInt8).push (0x80 + u % 64).toUInt8
  else if u < 0x10000 then
    ((acc.push (0xE0 + u / 4096).toUInt8).push (0x80 + (u / 64) % 64).toUInt8).push
      (0x80 + u % 64).toUInt8
  else
    (((acc.push (0xF0 + u / 262144).toUInt8).push (0x80 + (u / 4096) % 64).toUInt8).push
      (0x80 + (u / 64) % 64).toUInt8).push (0x80 + u % 64).toUInt8

/-- The rest of a string from `i` (after its opening quote): the string and the place after its
closing quote. -/
partial def strBody (b : ByteArray) (i : Nat) (acc : ByteArray) : Except String (String × Nat) :=
  match at? b i with
  | none => .error "the text ends inside a string"
  | some c =>
    if c == ch '"' then
      match String.fromUTF8? acc with
      | some s => .ok (s, i + 1)
      | none => .error s!"a string that is not UTF-8 before byte {i}"
    else if c < 0x20 then .error s!"a control character in a string at byte {i}"
    else if c == ch '\\' then
      match at? b (i + 1) with
      | none => .error "the text ends inside a string"
      | some e =>
        if e == ch '"' then strBody b (i + 2) (acc.push (ch '"'))
        else if e == ch '\\' then strBody b (i + 2) (acc.push (ch '\\'))
        else if e == ch '/' then strBody b (i + 2) (acc.push (ch '/'))
        else if e == ch 'b' then strBody b (i + 2) (acc.push 8)
        else if e == ch 'f' then strBody b (i + 2) (acc.push 12)
        else if e == ch 'n' then strBody b (i + 2) (acc.push 10)
        else if e == ch 'r' then strBody b (i + 2) (acc.push 13)
        else if e == ch 't' then strBody b (i + 2) (acc.push 9)
        else if e == ch 'u' then
          match hex4 b (i + 2) with
          | .error x => .error x
          | .ok u =>
            if 0xDC00 ≤ u && u ≤ 0xDFFF then .error s!"a lone low surrogate escape at byte {i}"
            else if 0xD800 ≤ u && u ≤ 0xDBFF then
              if at? b (i + 6) == some (ch '\\') && at? b (i + 7) == some (ch 'u') then
                match hex4 b (i + 8) with
                | .error x => .error x
                | .ok l =>
                  if 0xDC00 ≤ l && l ≤ 0xDFFF then
                    strBody b (i + 12) (pushCode acc (0x10000 + (u - 0xD800) * 1024 + (l - 0xDC00)))
                  else .error s!"a high surrogate escape with no low one at byte {i}"
              else .error s!"a high surrogate escape with no low one at byte {i}"
            else strBody b (i + 6) (pushCode acc u)
        else .error s!"an unknown escape in a string at byte {i}"
    else strBody b (i + 1) (acc.push c)

/-- The word `w` at `i` (`true`, `false`, `null`). -/
def word (b : ByteArray) (i : Nat) (w : String) (v : J) : Except String (J × Nat) :=
  let bytes := w.toUTF8
  if (List.range bytes.size).all (fun k => at? b (i + k) == some bytes[k]!) then .ok (v, i + bytes.size)
  else if b.size < i + bytes.size then .error "the text ends inside a value"
  else .error s!"no value at byte {i}"

/-- Two equal keys in a list of keys. -/
def twice (keys : Array String) : Option String :=
  let sorted := keys.qsort (fun a y => decide (a < y))
  (List.range (sorted.size - 1)).findSome? (fun k =>
    if sorted[k]! == sorted[k + 1]! then some sorted[k]! else none)

mutual

/-- A value at `i`, at depth `d`: the value and the place after it. -/
partial def value (b : ByteArray) (d : Nat) (i : Nat) : Except String (J × Nat) :=
  let i := skipWs b i
  match at? b i with
  | none => .error "the text ends where a value is wanted"
  | some c =>
    if c == ch '{' || c == ch '[' then
      if d ≥ maxDepth then .error s!"the text nests deeper than {maxDepth} levels at byte {i}"
      else if c == ch '{' then objectStart b (d + 1) (i + 1)
      else arrayStart b (d + 1) (i + 1)
    else if c == ch '"' then
      match strBody b (i + 1) .empty with
      | .ok (s, j) => .ok (.str s, j)
      | .error e => .error e
    else if c == ch 't' then word b i "true" (.bool true)
    else if c == ch 'f' then word b i "false" (.bool false)
    else if c == ch 'n' then word b i "null" .null
    else if c == ch '-' || isDigit c then number b i
    else .error s!"no value at byte {i}"

partial def arrayStart (b : ByteArray) (d : Nat) (i : Nat) : Except String (J × Nat) :=
  let i := skipWs b i
  if at? b i == some (ch ']') then .ok (.arr #[], i + 1) else arrayRest b d i #[]

/-- The elements of an array from `i`, after the elements `acc`. -/
partial def arrayRest (b : ByteArray) (d : Nat) (i : Nat) (acc : Array J) :
    Except String (J × Nat) :=
  match value b d i with
  | .error e => .error e
  | .ok (v, j) =>
    let j := skipWs b j
    match at? b j with
    | some c =>
      if c == ch ',' then arrayRest b d (j + 1) (acc.push v)
      else if c == ch ']' then .ok (.arr (acc.push v), j + 1)
      else .error s!"no , or ] after an element of an array at byte {j}"
    | none => .error "the text ends inside an array"

partial def objectStart (b : ByteArray) (d : Nat) (i : Nat) : Except String (J × Nat) :=
  let i := skipWs b i
  if at? b i == some (ch '}') then .ok (.obj #[], i + 1) else objectRest b d i #[]

/-- The fields of an object from `i`, after the fields `acc`. -/
partial def objectRest (b : ByteArray) (d : Nat) (i : Nat) (acc : Array (String × J)) :
    Except String (J × Nat) :=
  let i := skipWs b i
  if i ≥ b.size then .error "the text ends inside an object"
  else if at? b i != some (ch '"') then .error s!"no key at byte {i}"
  else
    match strBody b (i + 1) .empty with
    | .error e => .error e
    | .ok (k, j) =>
      let j := skipWs b j
      if j ≥ b.size then .error "the text ends inside an object"
      else if at? b j != some (ch ':') then .error s!"no : after a key at byte {j}"
      else
        match value b d (j + 1) with
        | .error e => .error e
        | .ok (v, m) =>
          let m := skipWs b m
          let acc := acc.push (k, v)
          match at? b m with
          | some c =>
            if c == ch ',' then objectRest b d (m + 1) acc
            else if c == ch '}' then
              match twice (acc.map (·.1)) with
              | some key => .error s!"the key \"{key}\" twice in one object before byte {m}"
              | none => .ok (.obj acc, m + 1)
            else .error s!"no , or } after a field of an object at byte {m}"
          | none => .error "the text ends inside an object"

end

/-- THE READER: the one value of a text, with only white space after it. -/
def parse (b : ByteArray) : Except String J :=
  match value b 0 0 with
  | .error e => .error e
  | .ok (v, i) =>
    let i := skipWs b i
    if i < b.size then .error s!"text after the value at byte {i}" else .ok v

end Talia.Ref.JsonText
