/-!
# A model of TLC evaluation for the emitter rules

This file transcribes how TLC 1.7.4 evaluates the TLA+ forms that the emitter rules use. A clause that follows TLC cites the Java file and line in
`tlatools/org.lamport.tlatools/src` of TLC v1.7.4.

`eval env e` gives a value or a failure. It keeps the order of evaluation of TLC: `/\`, `\/`
and `=>` go from the left and stop early, `IF` and `CASE` test in order, a strict operator
evaluates its operands from the left before it looks at them, and a `LET` value or an operator
argument is evaluated only where it is read.

## Limits

These are the simplifications of TLC in this model. A theorem in `Rules/` is about this
model, so it holds for TLC as far as these limits allow.

1. A failure keeps its kind and the message of `Assert`. It does not keep the rest of the TLC
   text or the position in the spec. `check_tla_rules.py` also removes the position.
2. A set is a list. TLC sorts a set before it compares it in some places
   (`SetEnumValue.normalize`, `ValueVec.search` with `sorted`). The model compares element by
   element in list order. A set of 2 kinds of values can fail in TLC where the model does
   not, and the reverse. Talia gives each set one element type. The model keeps 2 equal
   elements that a set literal writes twice; TLC removes one when it normalizes.
3. Equality (`veq`) compares an enumerated set or an interval with another one. A record
   set, a function set, `SUBSET`, a lazy union or difference, `Int` and `STRING` fail with
   `notEnumerable` there; TLC converts a finite one to an enumerated set. The same holds for
   the enumeration of such a set as a binder domain (`enumOf`), except `SUBSET`, a union and a
   difference, which the model enumerates.
4. The enumeration order of a union, a difference and `SUBSET` is not TLC's order. This
   changes only which failure comes first, and the value of `CHOOSE`, which the model has not.
5. Record fields: TLC sorts the fields of a record and of a record set by the order in which
   it first read each name (`UniqueString.compareTo`, UniqueString.java:222-226, a token
   number, not the text). The model takes this order as `Env.ord` and sorts by it in
   `member` of a record set, as `SetOfRcdsValue.member` (SetOfRcdsValue.java:89-114) does.
   Two names must have 2 numbers; a theorem that needs this says so.
6. A lazy value: TLC caches a `LET` value after its first use in some contexts
   (Tool.java:1526-1600). The cached value keeps the laziness of that first use. The model
   evaluates each use again with the control of that use. The value is the same; a map can be
   lazy in TLC where the model makes it eager, and the reverse.
7. `KeepLazy`: TLC keeps a function constructor lazy (`FcnLambdaValue`) when a domain is not an
   enumerated set or an interval, or when it is evaluated in the function position of an
   application (Tool.java:1902, 1925-1952). The model keeps the flag `Env.keepLazy` and its
   rule. A lazy function computes each entry in the model at once, but the entry fails only
   where TLC would evaluate it: at an application, a comparison, `@@`, a range member test,
   and `Len`. A function over a domain that the model cannot enumerate (point 3) fails.
8. Integers have no bound, except that `+`, `-` and `\div` fail outside the 32-bit range
   (Naturals.java:53-75, Integers.java:153-171). `*`, `%` and unary minus are not modelled.
9. `Len` and `SubSeq` of a string (Sequences.java:60, 289) are not modelled: the model fails
   there. Talia never applies them to a string.
10. `ENABLED`, `CHOOSE`, `UNCHANGED`, temporal forms, recursive operators and recursive
   functions are not modelled. An operator takes one or two arguments. Model values are not
   modelled. TLC's search for the value of `x'` in an action is read as a test with the next
   state given (`Spec`, `Reach`); this agrees with TLC for Talia's write form
   `x' = e /\ Assert(range(x'))`, where the assignment comes first.
-/

set_option autoImplicit false

namespace Emitter

/-- A failure of TLC: its kind, and the message of an `Assert`. -/
inductive Failure where
  /-- TLC.java:126-133: the first argument of `Assert` is not `TRUE`. -/
  | assert (msg : String)
  /-- A non-Boolean where TLC needs one: Tool.java:1780, 1797, 1819, 1846, 1861, 1956, 2124. -/
  | notBool
  /-- Tool.java:1827: a `CASE` with no true guard and no `OTHER`. -/
  | caseNone
  /-- FcnRcdValue.java:262-270: an argument out of the domain. -/
  | notInDomain
  /-- Tool.java:1978-1997: a field that the record does not have, or a field of a non-record. -/
  | noField (f : String)
  /-- IntValue.java:87-97, StringValue.java:64-74, BoolValue.java:57-67: 2 kinds compared. -/
  | compare
  /-- Integers.java:74-90: an integer operator on a non-integer. -/
  | notInt
  /-- Integers.java:155-158. -/
  | divZero
  /-- Naturals.java:58-61, 70-73; Integers.java:159-162. -/
  | overflow
  /-- A set operator on a value that is not a set. -/
  | notSet
  /-- A set that TLC enumerates and the model does not (Limits, point 3). -/
  | notEnumerable
  /-- Tool.java:1918, 2143; TLC.java:308-315: a function operator on a non-function. -/
  | notFn
  /-- Sequences.java:65-71, 294-300: `Len` or `SubSeq` of a non-sequence. -/
  | notSeq
  /-- Sequences.java:326-335: `SubSeq` out of range. -/
  | subseqIndex
  /-- A member test that TLC cannot decide: IntervalValue.java:79-84,
  SetOfRcdsValue.java:92-97, SetOfFcnsValue.java:73-78, SubsetValue.java:89-92. -/
  | member
  /-- A name with no value. -/
  | unbound (x : String)
  deriving Repr, DecidableEq, Inhabited

/-- A TLC value. A record and a tuple are functions, as in TLC (`toRcd`, `toFcnRcd`). The entry
of a function holds a result: a lazy function (`FcnLambdaValue`) fails only where an entry is
read (Limits, point 7). -/
inductive Value where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  /-- `SetEnumValue`. -/
  | set (xs : List Value)
  /-- `IntervalValue`, `a..b`. -/
  | interval (lo hi : Int)
  /-- `Int`. -/
  | intSet
  /-- `STRING`. -/
  | strSet
  /-- `SetOfRcdsValue`, `[a: A, b: B]`, with the fields in TLC's order (Limits, point 5). -/
  | recSet (fs : List (String × Value))
  /-- `SetOfFcnsValue`, `[S -> T]`. -/
  | fnSet (dom rng : Value)
  /-- `SetCupValue`, a lazy union. -/
  | cup (a b : Value)
  /-- `SetDiffValue`, a lazy difference. -/
  | diff (a b : Value)
  /-- `SubsetValue`, `SUBSET S`. -/
  | powerset (a : Value)
  /-- A function: `FcnRcdValue`, `FcnLambdaValue`, `RecordValue` or `TupleValue`. -/
  | fn (es : List (Value × Except Failure Value))
  deriving Inhabited

abbrev Result := Except Failure Value

/-- Evaluation in order: the second part runs only when the first gives a value. -/
def andThen {α β : Type} (r : Except Failure α) (k : α → Except Failure β) : Except Failure β :=
  match r with
  | .error f => .error f
  | .ok a => k a

@[simp] theorem andThen_ok {α β : Type} (a : α) (k : α → Except Failure β) :
    andThen (.ok a) k = k a := rfl

@[simp] theorem andThen_error {α β : Type} (f : Failure) (k : α → Except Failure β) :
    andThen (.error f) k = .error f := rfl

/-! ## Lists -/

/-- The first `true`; a failure stops the search. -/
def anyF {α : Type} (f : α → Except Failure Bool) : List α → Except Failure Bool
  | [] => .ok false
  | x :: xs => andThen (f x) fun b => if b then .ok true else anyF f xs

/-- The first `false`; a failure stops the search. -/
def allF {α : Type} (f : α → Except Failure Bool) : List α → Except Failure Bool
  | [] => .ok true
  | x :: xs => andThen (f x) fun b => if b then allF f xs else .ok false

/-- The elements for which `f` holds, in order; a failure stops. -/
def filterF {α : Type} (f : α → Except Failure Bool) : List α → Except Failure (List α)
  | [] => .ok []
  | x :: xs => andThen (f x) fun b => andThen (filterF f xs) fun ys => .ok (if b then x :: ys else ys)

/-- The value at the first key for which `p` holds. -/
def findBy {α : Type} (p : Value → Except Failure Bool) :
    List (Value × α) → Except Failure (Option α)
  | [] => .ok none
  | (k, a) :: es => andThen (p k) fun b => if b then .ok (some a) else findBy p es

/-- The position, key and entry of the first key for which `p` holds. -/
def findIdx {α : Type} (p : Value → Except Failure Bool) :
    List (Value × α) → Except Failure (Option (Nat × Value × α))
  | [] => .ok none
  | (k, a) :: es => andThen (p k) fun b =>
      if b then .ok (some (0, k, a))
      else andThen (findIdx p es) fun o => .ok (o.map fun q => (q.1 + 1, q.2))

/-- Every entry of a function, in domain order: `toFcnRcd` evaluates each one, and the first
failure stops it (FcnLambdaValue.java:663-700). -/
def forceAll : List (Value × Except Failure Value) → Except Failure (List (Value × Value))
  | [] => .ok []
  | (k, r) :: es => andThen r fun v => andThen (forceAll es) fun rest => .ok ((k, v) :: rest)

/-- The integers `lo, lo + 1, ...`, `n` of them. -/
def intsFrom (lo : Int) : Nat → List Value
  | 0 => []
  | n + 1 => .int lo :: intsFrom (lo + 1) n

/-- The elements of `lo..hi`. -/
def intervalElems (lo hi : Int) : List Value := intsFrom lo (hi - lo + 1).toNat

/-- All sublists, as `SUBSET` enumerates them (Limits, point 4: not in TLC's order). -/
def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => sublists xs ++ (sublists xs).map (x :: ·)

/-! ## Equality (`equals`) -/

/-- An integer and a value (IntValue.java:87-97). -/
def veqInt (n : Int) : Value → Except Failure Bool
  | .int m => .ok (decide (n = m))
  | _ => .error .compare

/-- The elements of a set for a comparison (Limits, point 3). -/
def cmpElems : Value → Except Failure (List Value)
  | .set ys => .ok ys
  | .interval lo hi => .ok (intervalElems lo hi)
  | .intSet | .strSet | .recSet _ | .fnSet _ _ | .cup _ _ | .diff _ _ | .powerset _ =>
      .error .notEnumerable
  | _ => .error .compare

/-- Equality of 2 lists of integers as sets. -/
def setEqInts (xs ys : List Value) : Except Failure Bool :=
  let eqi : Value → Value → Except Failure Bool := fun x y =>
    match x with
    | .int n => veqInt n y
    | _ => .error .compare
  andThen (allF (fun x => anyF (fun y => eqi x y) ys) xs) fun i =>
    if i then allF (fun y => anyF (fun x => eqi x y) xs) ys else .ok false

mutual
/-- TLC `equals`. Two kinds fail; a function forces its entries (FcnLambdaValue.java:113-116);
2 sets compare as sets. -/
def veq : Value → Value → Except Failure Bool
  | .int n, b => veqInt n b
  | .bool x, .bool y => .ok (x == y)
  | .bool _, _ => .error .compare
  | .str x, .str y => .ok (decide (x = y))
  | .str _, _ => .error .compare
  | .set xs, b => andThen (cmpElems b) fun ys =>
      andThen (inclAll xs ys) fun i => if i then allF (fun y => anyX xs y) ys else .ok false
  | .interval lo hi, b => andThen (cmpElems b) fun ys => setEqInts (intervalElems lo hi) ys
  | .fn es, .fn fs => andThen (forceAll es) fun _ => andThen (forceAll fs) fun gs =>
      if es.length = gs.length then fnEqL es gs else .ok false
  | .fn _, _ => .error .compare
  | .intSet, _ | .strSet, _ | .recSet _, _ | .fnSet _ _, _ | .cup _ _, _ | .diff _ _, _
  | .powerset _, _ => .error .notEnumerable

/-- Each element of the first list equals some element of the second. -/
def inclAll : List Value → List Value → Except Failure Bool
  | [], _ => .ok true
  | x :: xs, ys => andThen (anyF (fun y => veq x y) ys) fun b =>
      if b then inclAll xs ys else .ok false

/-- Some element of the list equals `y`. -/
def anyX : List Value → Value → Except Failure Bool
  | [], _ => .ok false
  | x :: xs, y => andThen (veq x y) fun b => if b then .ok true else anyX xs y

/-- Each entry of the first function has an equal key and an equal value in the second. -/
def fnEqL : List (Value × Except Failure Value) → List (Value × Value) → Except Failure Bool
  | [], _ => .ok true
  | (k, .ok v) :: es, gs => andThen (findBy (fun k' => veq k k') gs) fun o =>
      match o with
      | none => .ok false
      | some w => andThen (veq v w) fun b => if b then fnEqL es gs else .ok false
  | (_, .error f) :: _, _ => .error f
end

/-! ## Member tests (`member`) -/

/-- Insert a field by TLC's order of names (Limits, point 5). -/
def insertByOrd {α : Type} (ord : String → Nat) (p : String × α) :
    List (String × α) → List (String × α)
  | [] => [p]
  | q :: qs => if ord p.1 ≤ ord q.1 then p :: q :: qs else q :: insertByOrd ord p qs

/-- `RecordValue.normalize` (RecordValue.java:332-370): the fields in TLC's order. -/
def sortByOrd {α : Type} (ord : String → Nat) : List (String × α) → List (String × α)
  | [] => []
  | p :: ps => insertByOrd ord p (sortByOrd ord ps)

/-- `toRcd`: a function whose keys are all strings. -/
def asFields : List (Value × Value) → Option (List (String × Value))
  | [] => some []
  | (.str s, v) :: es => (asFields es).map ((s, v) :: ·)
  | _ => none

/-- The elements of a value that `SubsetValue.member` enumerates (SubsetValue.java:78-99). -/
def enumShallow : Value → Except Failure (List Value)
  | .set xs => .ok xs
  | .interval lo hi => .ok (intervalElems lo hi)
  | .intSet | .strSet | .recSet _ | .fnSet _ _ | .cup _ _ | .diff _ _ | .powerset _ =>
      .error .notEnumerable
  | _ => .error .member

mutual
/-- TLC `S.member(x)`, written `member ord x S`. -/
def member (ord : String → Nat) (x : Value) : Value → Except Failure Bool
  /- SetEnumValue.java:142-150 and ValueVec.java:166-172: each element `equals` x. -/
  | .set ys => anyF (fun y => veq y x) ys
  /- IntervalValue.java:73-91: a non-integer fails, unless the interval is empty. -/
  | .interval lo hi =>
      match x with
      | .int n => .ok (decide (lo ≤ n ∧ n ≤ hi))
      | _ => if lo ≤ hi then .error .member else .ok false
  | .intSet =>
      match x with
      | .int _ => .ok true
      | _ => .error .member
  | .strSet =>
      match x with
      | .str _ => .ok true
      | _ => .error .member
  /- SetOfRcdsValue.java:89-114: a non-record fails; the lengths, then each name and member
     test in TLC's order of names, stopping at the first that differs. -/
  | .recSet fs =>
      match x with
      | .fn es => andThen (forceAll es) fun gs =>
          match asFields gs with
          | none => .error .member
          | some xs =>
              if fs.length = (sortByOrd ord xs).length then recFields ord fs (sortByOrd ord xs)
              else .ok false
      | _ => .error .member
  /- SetOfFcnsValue.java:70-105: a non-function fails; the domain must equal; then each value is
     tested in the range, stopping at the first that is not in it. -/
  | .fnSet d r =>
      match x with
      | .fn es => andThen (forceAll es) fun gs =>
          andThen (veq d (.set (gs.map Prod.fst))) fun same =>
            if same then allF (fun v => member ord v r) (gs.map Prod.snd) else .ok false
      | _ => .error .member
  /- SetCupValue.java:64-72. -/
  | .cup a b => andThen (member ord x a) fun t => if t then .ok true else member ord x b
  /- SetDiffValue.java:58-66. -/
  | .diff a b => andThen (member ord x a) fun t =>
      if t then andThen (member ord x b) fun u => .ok (!u) else .ok false
  /- SubsetValue.java:78-99. -/
  | .powerset a => andThen (enumShallow x) fun xs => allF (fun y => member ord y a) xs
  | .int _ | .bool _ | .str _ | .fn _ => .error .notSet

/-- The fields of a record set against the sorted fields of a record. -/
def recFields (ord : String → Nat) :
    List (String × Value) → List (String × Value) → Except Failure Bool
  | [], _ => .ok true
  | (n, s) :: fs, (m, v) :: xs =>
      if n = m then andThen (member ord v s) fun b => if b then recFields ord fs xs else .ok false
      else .ok false
  | _ :: _, [] => .ok false
end

/-- An enumerated set or an interval: TLC's `Reducible` (IntervalValue.java, SetEnumValue.java). -/
def reducible : Value → Bool
  | .set _ | .interval _ _ => true
  | _ => false

/-- The elements of a binder domain (Tool.java `contexts`; Limits, points 3 and 4). -/
def enumOf (ord : String → Nat) : Value → Except Failure (List Value)
  | .set xs => .ok xs
  | .interval lo hi => .ok (intervalElems lo hi)
  | .cup a b => andThen (enumOf ord a) fun xs => andThen (enumOf ord b) fun ys =>
      andThen (filterF (fun y => andThen (member ord y (.set xs)) fun m => .ok (!m)) ys) fun zs =>
        .ok (xs ++ zs)
  | .diff a b => andThen (enumOf ord a) fun xs =>
      filterF (fun x => andThen (member ord x b) fun m => .ok (!m)) xs
  | .powerset a => andThen (enumOf ord a) fun xs => .ok ((sublists xs).map .set)
  | .intSet | .strSet | .recSet _ | .fnSet _ _ => .error .notEnumerable
  | .int _ | .bool _ | .str _ | .fn _ => .error .notSet

/-- `s \cup t` with `s` reducible: SetEnumValue.java:194-213, IntervalValue.java:182-200. -/
def reducibleCup (ord : String → Nat) (s t : Value) : Result :=
  andThen (enumOf ord s) fun xs =>
    if xs.isEmpty then .ok t
    else if reducible t then
      andThen (enumOf ord t) fun ys =>
        andThen (filterF (fun y => andThen (member ord y s) fun m => .ok (!m)) ys) fun zs =>
          .ok (.set (xs ++ zs))
    else .ok (.cup s t)

/-- `\cup`: Tool.java:2279-2290. -/
def cupV (ord : String → Nat) (a b : Value) : Result :=
  if reducible a then reducibleCup ord a b
  else if reducible b then reducibleCup ord b a
  else .ok (.cup a b)

/-- `\`: Tool.java:2253-2261, SetEnumValue.java:156-172, IntervalValue.java:148-161. -/
def diffV (ord : String → Nat) (a b : Value) : Result :=
  if reducible a then
    andThen (enumOf ord a) fun xs =>
      andThen (filterF (fun x => andThen (member ord x b) fun m => .ok (!m)) xs) fun ys =>
        .ok (.set ys)
  else .ok (.diff a b)

/-! ## Functions -/

/-- `f[k]` (FcnRcdValue.java:262-276, FcnLambdaValue.java:152-269): the entry is evaluated. -/
def applyV (f k : Value) : Result :=
  match f with
  | .fn es => andThen (findBy (fun k' => veq k' k) es) fun o =>
      match o with
      | none => .error .notInDomain
      | some r => r
  | _ => .error .notFn

/-- `r.f` (Tool.java:1978-1997). -/
def fieldV (r : Value) (f : String) : Result :=
  match r with
  | .fn es => andThen (findBy (fun k => veq k (.str f)) es) fun o =>
      match o with
      | none => .error (.noField f)
      | some x => x
  | _ => .error (.noField f)

/-- `f @@ g` (TLC.java:304-335): both functions are forced, then the entries of `f` come first,
then the entries of `g` whose key is not in `f`. -/
def overrideV (f g : Value) : Result :=
  match f, g with
  | .fn es, .fn fs => andThen (forceAll es) fun xs => andThen (forceAll fs) fun ys =>
      andThen (filterF (fun p => andThen (anyF (fun q => veq q.1 p.1) xs) fun m => .ok (!m)) ys)
        fun zs => .ok (.fn ((xs ++ zs).map fun p => (p.1, .ok p.2)))
  | _, _ => .error .notFn

/-- The entry has the integer key `n`. -/
def keyIs (n : Nat) (p : Value × Value) : Bool :=
  match p.1 with
  | .int k => k == (n : Int)
  | _ => false

/-- The values of a sequence `<<v1, ..., vn>>`, keys `1..n` (`toTuple`, Sequences.java:58-72). -/
def seqValues (es : List (Value × Value)) : Nat → Option (List Value)
  | 0 => some []
  | n + 1 => match seqValues es n with
    | none => none
    | some vs =>
        match es.find? (keyIs (n + 1)) with
        | some p => some (vs ++ [p.2])
        | none => none

/-- `toTuple`: a function whose keys are exactly `1..n`. -/
def asSeq : Value → Except Failure (List Value)
  | .fn es => andThen (forceAll es) fun xs =>
      match seqValues xs xs.length with
      | some vs => .ok vs
      | none => .error .notSeq
  | _ => .error .notSeq

/-- `<<v1, ..., vn>>`. -/
def seqOf (vs : List Value) : Value :=
  .fn ((List.range vs.length).zip vs |>.map fun p => (.int (p.1 + 1 : Nat), .ok p.2))

/-- The key of a tuple entry, one place later. -/
def shiftKey : Value × Except Failure Value → Value × Except Failure Value
  | (.int k, r) => (.int (k + 1), r)
  | p => p

/-- The 32-bit check of `IntValue` arithmetic. -/
def checked32 (n : Int) : Result :=
  if -2147483648 ≤ n ∧ n ≤ 2147483647 then .ok (.int n) else .error .overflow

/-! ## Expressions -/

/-- The fragment of the TLA+ target IR (`src/backend/tla.rs`) that the rules use. A `CASE` is a
chain of arms that ends with `other` or `caseEnd`. A set, a record, a record set and a tuple are
chains that end with their `nil`. -/
inductive Expr where
  | lit (v : Value)
  | var (x : String)
  | prime (x : String)
  | after (e : Expr)
  | not (e : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | implies (a b : Expr)
  | ite (c a b : Expr)
  | case (g v rest : Expr)
  | other (v : Expr)
  | caseEnd
  | assert (c : Expr) (msg : String)
  | eq (a b : Expr)
  | ne (a b : Expr)
  | lt (a b : Expr)
  | le (a b : Expr)
  | gt (a b : Expr)
  | ge (a b : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | div (a b : Expr)
  | mem (x s : Expr)
  | notMem (x s : Expr)
  | subseteq (a b : Expr)
  | setNil
  | setCons (e rest : Expr)
  | interval (a b : Expr)
  | cup (a b : Expr)
  | diff (a b : Expr)
  | powerset (a : Expr)
  | intSet
  | strSet
  | boolSet
  | recSetNil
  | recSetCons (f : String) (s rest : Expr)
  | fnSet (d r : Expr)
  | filter (x : String) (s p : Expr)
  | all (x : String) (s p : Expr)
  | ex (x : String) (s p : Expr)
  | fnCons (x : String) (s e : Expr)
  | recNil
  | recCons (f : String) (e rest : Expr)
  | tupNil
  | tupCons (e rest : Expr)
  | apply (f k : Expr)
  | field (r : Expr) (f : String)
  | domain (f : Expr)
  | except (f k v : Expr)
  | single (k v : Expr)
  | override (f g : Expr)
  | len (s : Expr)
  | subseq (s m n : Expr)
  | letIn (x : String) (e b : Expr)
  | call (f : String) (a : Expr)
  | call2 (f : String) (a b : Expr)
  deriving Inhabited

/-- A state: a value for each variable. -/
structure State where
  vals : List (String × Value)

/-- The current state and, in an action, the next state. -/
structure Ctx where
  cur : State
  nxt : Option State

/-- A name has a value (a binder, a constant), or it is lazy: a `LET` value, an operator
argument or a definition, evaluated at each read with the state and control of that read
(Tool.java:1526-1600, Limits, point 6). -/
inductive Binding where
  | val (v : Value)
  | lazy (th : Ctx → Bool → Result)

/-- An operator: its arguments are lazy (Tool.java:1606-1612, `getOpContext`). -/
abbrev Op := List Binding → Ctx → Bool → Result

structure Env where
  /-- Binders, `LET` names and parameters, the innermost first. -/
  locals : List (String × Binding) := []
  /-- Constants and definitions with no parameter. -/
  globals : List (String × Binding) := []
  /-- Definitions with parameters. -/
  ops : List (String × Op) := []
  /-- TLC's order of names (Limits, point 5). -/
  ord : String → Nat := fun _ => 0
  ctx : Ctx
  /-- TLC's `KeepLazy` control bit (EvalControl.java:10, Limits, point 7). -/
  keepLazy : Bool := false

def find? {α : Type} (x : String) : List (String × α) → Option α
  | [] => none
  | (y, a) :: rest => if x = y then some a else find? x rest

def Env.push (env : Env) (x : String) (b : Binding) : Env :=
  { env with locals := (x, b) :: env.locals }

/-- The environment of a lazy value read with another state and control. -/
def Env.at (env : Env) (c : Ctx) (k : Bool) : Env := { env with ctx := c, keepLazy := k }

def Binding.force (b : Binding) (c : Ctx) (k : Bool) : Result :=
  match b with
  | .val v => .ok v
  | .lazy th => th c k

/-- A name: a local, then a global, then a variable of the current state. -/
def lookupVar (env : Env) (x : String) : Result :=
  match find? x env.locals with
  | some b => b.force env.ctx env.keepLazy
  | none =>
    match find? x env.globals with
    | some b => b.force env.ctx env.keepLazy
    | none =>
      match find? x env.ctx.cur.vals with
      | some v => .ok v
      | none => .error (.unbound x)

/-- A value that must be Boolean. -/
def asBool (r : Result) : Except Failure Bool :=
  andThen r fun v =>
    match v with
    | .bool b => .ok b
    | _ => .error .notBool

/-- An integer operator: both operands, from the left, then their kinds (MethodValue). -/
def intOp (a b : Result) (k : Int → Int → Result) : Result :=
  andThen a fun x => andThen b fun y =>
    match x, y with
    | .int m, .int n => k m n
    | _, _ => .error .notInt

def boolV (r : Except Failure Bool) : Result := andThen r fun b => .ok (.bool b)

def eval (env : Env) : Expr → Result
  | .lit v => .ok v
  | .var x => lookupVar env x
  | .prime x =>
      match env.ctx.nxt with
      | some s =>
        match find? x s.vals with
        | some v => .ok v
        | none => .error (.unbound x)
      | none => .error (.unbound x)
  /- Tool.java:2291-2310: `e'` evaluates `e` in the next state, with no state after it. -/
  | .after e =>
      match env.ctx.nxt with
      | some s => eval { env with ctx := ⟨s, none⟩ } e
      | none => .error (.unbound "'")
  /- Tool.java:2121-2128. -/
  | .not e => boolV (andThen (asBool (eval env e)) fun b => .ok (!b))
  /- Tool.java:1841-1854, 2162-2177. -/
  | .and a b => boolV (andThen (asBool (eval env a)) fun x =>
      if x then asBool (eval env b) else .ok false)
  /- Tool.java:1856-1869, 2179-2194. -/
  | .or a b => boolV (andThen (asBool (eval env a)) fun x =>
      if x then .ok true else asBool (eval env b))
  /- Tool.java:2196-2211. -/
  | .implies a b => boolV (andThen (asBool (eval env a)) fun x =>
      if x then asBool (eval env b) else .ok true)
  /- Tool.java:1953-1963. -/
  | .ite c a b => andThen (asBool (eval env c)) fun x => if x then eval env a else eval env b
  /- Tool.java:1805-1830: the guards in order; `OTHER` last. -/
  | .case g v rest => andThen (asBool (eval env g)) fun x => if x then eval env v else eval env rest
  | .other v => eval env v
  | .caseEnd => .error .caseNone
  /- TLC.java:126-133. The message is a literal, so its evaluation cannot fail. -/
  | .assert c m => andThen (eval env c) fun v =>
      match v with
      | .bool true => .ok (.bool true)
      | _ => .error (.assert m)
  /- Tool.java:2156-2160, 2225-2229. -/
  | .eq a b => andThen (eval env a) fun x => andThen (eval env b) fun y => boolV (veq x y)
  | .ne a b => andThen (eval env a) fun x => andThen (eval env b) fun y =>
      boolV (andThen (veq x y) fun t => .ok (!t))
  /- Integers.java:74-150. -/
  | .lt a b => intOp (eval env a) (eval env b) fun m n => .ok (.bool (decide (m < n)))
  | .le a b => intOp (eval env a) (eval env b) fun m n => .ok (.bool (decide (m ≤ n)))
  | .gt a b => intOp (eval env a) (eval env b) fun m n => .ok (.bool (decide (m > n)))
  | .ge a b => intOp (eval env a) (eval env b) fun m n => .ok (.bool (decide (m ≥ n)))
  /- Naturals.java:53-75. -/
  | .add a b => intOp (eval env a) (eval env b) fun m n => checked32 (m + n)
  | .sub a b => intOp (eval env a) (eval env b) fun m n => checked32 (m - n)
  /- Integers.java:153-171: floor division. -/
  | .div a b => intOp (eval env a) (eval env b) fun m n =>
      if n = 0 then .error .divZero else checked32 (Int.fdiv m n)
  /- Tool.java:2241-2252. -/
  | .mem x s => andThen (eval env x) fun v => andThen (eval env s) fun t =>
      boolV (member env.ord v t)
  | .notMem x s => andThen (eval env x) fun v => andThen (eval env s) fun t =>
      boolV (andThen (member env.ord v t) fun m => .ok (!m))
  /- Tool.java:2231-2240: `S` must be enumerable; each element is tested in `T`. -/
  | .subseteq a b => andThen (eval env a) fun s => andThen (eval env b) fun t =>
      boolV (andThen (enumOf env.ord s) fun xs => allF (fun x => member env.ord x t) xs)
  /- Tool.java:1999-2006: elements in order. -/
  | .setNil => .ok (.set [])
  | .setCons e rest => andThen (eval env e) fun v => andThen (eval env rest) fun r =>
      match r with
      | .set ys => .ok (.set (v :: ys))
      | _ => .error .notSet
  | .interval a b => intOp (eval env a) (eval env b) fun m n => .ok (.interval m n)
  | .cup a b => andThen (eval env a) fun x => andThen (eval env b) fun y => cupV env.ord x y
  | .diff a b => andThen (eval env a) fun x => andThen (eval env b) fun y => diffV env.ord x y
  /- Tool.java:2130-2134. -/
  | .powerset a => andThen (eval env a) fun x => .ok (.powerset x)
  | .intSet => .ok .intSet
  | .strSet => .ok .strSet
  | .boolSet => .ok (.set [.bool false, .bool true])
  /- Tool.java:2021-2033: the sets in text order; SetOfRcdsValue sorts the names. -/
  | .recSetNil => .ok (.recSet [])
  | .recSetCons f s rest => andThen (eval env s) fun v => andThen (eval env rest) fun r =>
      match r with
      | .recSet fs => .ok (.recSet (insertByOrd env.ord (f, v) fs))
      | _ => .error .notSet
  /- Tool.java:2034-2039. -/
  | .fnSet d r => andThen (eval env d) fun x => andThen (eval env r) fun y => .ok (.fnSet x y)
  /- Tool.java:2040-2089: an enumerated filter (Limits, point 3: TLC keeps a filter of a set
     that is not reducible lazy; the model does not). -/
  | .filter x s p => andThen (eval env s) fun t => andThen (enumOf env.ord t) fun xs =>
      andThen (filterF (fun v => asBool (eval (env.push x (.val v)) p)) xs) fun ys => .ok (.set ys)
  /- Tool.java:1773-1804. -/
  | .all x s p => andThen (eval env s) fun t => andThen (enumOf env.ord t) fun xs =>
      boolV (allF (fun v => asBool (eval (env.push x (.val v)) p)) xs)
  | .ex x s p => andThen (eval env s) fun t => andThen (enumOf env.ord t) fun xs =>
      boolV (anyF (fun v => asBool (eval (env.push x (.val v)) p)) xs)
  /- Tool.java:1925-1952: a function over a reducible domain, outside `KeepLazy`, is made a
     table at once (`toFcnRcd`), and a failing entry fails here. Otherwise it stays lazy. -/
  | .fnCons x s e => andThen (eval env s) fun t => andThen (enumOf env.ord t) fun xs =>
      if reducible t && !env.keepLazy then
        andThen (forceAll (xs.map fun v => (v, eval (env.push x (.val v)) e))) fun gs =>
          .ok (.fn (gs.map fun p => (p.1, .ok p.2)))
      else .ok (.fn (xs.map fun v => (v, eval (env.push x (.val v)) e)))
  /- Tool.java:1965-1976: each field in text order. -/
  | .recNil => .ok (.fn [])
  | .recCons f e rest => andThen (eval env e) fun v => andThen (eval env rest) fun r =>
      match r with
      | .fn es => .ok (.fn ((.str f, .ok v) :: es))
      | _ => .error .notFn
  /- Tool.java:2091-2099. -/
  | .tupNil => .ok (.fn [])
  | .tupCons e rest => andThen (eval env e) fun v => andThen (eval env rest) fun r =>
      match r with
      | .fn es => .ok (.fn ((.int 1, .ok v) :: es.map shiftKey))
      | _ => .error .notFn
  /- Tool.java:1899-1924: the function with `KeepLazy`, then the argument. -/
  | .apply f k => andThen (eval { env with keepLazy := true } f) fun g =>
      andThen (eval env k) fun v => applyV g v
  | .field r f => andThen (eval env r) fun v => fieldV v f
  /- Tool.java:2140-2148: the domain; a lazy function is not forced. -/
  | .domain f => andThen (eval env f) fun v =>
      match v with
      | .fn es => .ok (.set (es.map Prod.fst))
      | _ => .error .notFn
  /- Tool.java:1871-1897: the function, the key, then `select`. An absent key changes nothing
     and the new value is not evaluated. A present key reads its entry (FcnLambdaValue.java:284),
     and the domain stays (`takeExcept`). -/
  | .except f k v => andThen (eval env f) fun g => andThen (eval env k) fun key =>
      match g with
      | .fn es => andThen (findIdx (fun k' => veq k' key) es) fun o =>
          match o with
          | none => .ok (.fn es)
          | some (_, _, .error e) => .error e
          | some (i, k', .ok _) => andThen (eval env v) fun w => .ok (.fn (es.set i (k', .ok w)))
      | _ => .error .notFn
  /- TLC.java:291-298: both arguments, from the left (OpValue.java:17-25). -/
  | .single k v => andThen (eval env k) fun a => andThen (eval env v) fun b =>
      .ok (.fn [(a, .ok b)])
  | .override f g => andThen (eval env f) fun a => andThen (eval env g) fun b => overrideV a b
  /- Sequences.java:58-72. -/
  | .len s => andThen (eval env s) fun v => andThen (asSeq v) fun vs => .ok (.int vs.length)
  /- Sequences.java:283-345: the sequence, then the kinds of the bounds, then an empty result,
     then the bounds. -/
  | .subseq s m n => andThen (eval env s) fun v => andThen (eval env m) fun a =>
      andThen (eval env n) fun b => andThen (asSeq v) fun vs =>
        match a, b with
        | .int i, .int j =>
            if i > j then .ok (.fn [])
            else if i < 1 ∨ i > vs.length then .error .subseqIndex
            else if j < 1 ∨ j > vs.length then .error .subseqIndex
            else .ok (seqOf ((vs.drop (i.toNat - 1)).take (j - i + 1).toNat))
        | _, _ => .error .notInt
  /- Tool.java:55-70 of `evalImplLetInKind`: a `LET` value is a lazy value. -/
  | .letIn x e b => eval (env.push x (.lazy fun c k => eval (env.at c k) e)) b
  /- Tool.java:1606-1612: the body of the operator with lazy arguments. -/
  | .call f a =>
      match find? f env.ops with
      | some op => op [.lazy fun c k => eval (env.at c k) a] env.ctx env.keepLazy
      | none => .error (.unbound f)
  | .call2 f a b =>
      match find? f env.ops with
      | some op => op [.lazy (fun c k => eval (env.at c k) a), .lazy (fun c k => eval (env.at c k) b)]
          env.ctx env.keepLazy
      | none => .error (.unbound f)

/-- A definition `f(p, ...) == body` of the module `G`: the body sees its parameters and the
global names of `G`, not the binders of the caller. -/
def defOp (G : Env) (ps : List String) (body : Expr) : Op :=
  fun args c k => eval { G with locals := ps.zip args, ctx := c, keepLazy := k } body

/-- A definition with no parameter, as a lazy global. -/
def defGlobal (G : Env) (body : Expr) : Binding :=
  .lazy fun c k => eval (G.at c k) body

end Emitter
