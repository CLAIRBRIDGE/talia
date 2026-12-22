import Membership

set_option linter.unusedSimpArgs false
set_option autoImplicit false

/-!
# The side conditions are needed: one example per rule

Each example evaluates the left and the right side of a rule in the model where its side
condition is false, and shows 2 different results. Where a value comes from a `refused` or
`failing` case of `tests/tla-rules/*.json`, the comment names the case. An example with no such
case is marked "no fixture": that rule is not shown non-vacuous by a fixture.

The proofs are `rfl`: the kernel evaluates `eval`.
-/

namespace Emitter.Examples

open Emitter

def st : Ctx := ⟨⟨[]⟩, none⟩

/-- `v` bound to a value, with a few definitions of the fixtures. -/
def envV (v : Value) (ord : String → Nat := fun _ => 0) : Env :=
  { locals := [("v", .val v)], ctx := st, ord := ord,
    globals := [("w", defGlobal { ctx := st } (.fnCons "i" (.interval (.lit (.int 1)) (.lit (.int 2)))
      (.var "i")))] }

def int (n : Int) : Expr := .lit (.int n)
def str (s : String) : Expr := .lit (.str s)
def tt : Expr := .lit (.bool true)
def ff : Expr := .lit (.bool false)
def v : Expr := .var "v"

def recV (fs : List (String × Value)) : Value := .fn (fs.map fun p => (.str p.1, .ok p.2))
def setE : List Expr → Expr
  | [] => .setNil
  | e :: es => .setCons e (setE es)
def tupE : List Expr → Expr
  | [] => .tupNil
  | e :: es => .tupCons e (tupE es)

/-- R7, simplify.json "a guard that is not a test is refused", value `3`. -/
example : eval (envV (.int 3)) (.case v tt (.other ff)) = .error .notBool ∧
    eval (envV (.int 3)) v = .ok (.int 3) := ⟨rfl, rfl⟩

/-- R8, simplify.json "a known tag needs the proof", value `{[tag |-> "B", g |-> 2]}`: with no
fact on the tag, the arm is not the `CASE`. -/
example :
    eval (envV (.set [recV [("tag", .str "B"), ("g", .int 2)]]))
        (.all "x" v (.case (.eq (.field (.var "x") "tag") (str "A"))
          (.gt (.field (.var "x") "f") (int 0)) .caseEnd)) = .error .caseNone ∧
      eval (envV (.set [recV [("tag", .str "B"), ("g", .int 2)]]))
        (.all "x" v (.gt (.field (.var "x") "f") (int 0))) = .error (.noField "f") := ⟨rfl, rfl⟩

/-- R10, simplify.json "a disjunction gives no fact", value `3`: an `Assert` whose condition no
path proved is not `TRUE`. -/
example :
    eval (envV (.int 3)) (.assert (.mem v (.domain (.var "w"))) "Talia b") =
        .error (.assert "Talia b") ∧
      eval (envV (.int 3)) tt = .ok (.bool true) := ⟨rfl, rfl⟩

/-- R11, simplify.json "an update with no proof of the key is refused", value `3`. -/
example :
    eval (envV (.int 3)) (.override (.single v (int 7)) (.var "w")) =
        .ok (.fn [(.int 3, .ok (.int 7)), (.int 1, .ok (.int 1)), (.int 2, .ok (.int 2))]) ∧
      eval (envV (.int 3)) (.except (.var "w") v (int 7)) =
        .ok (.fn [(.int 1, .ok (.int 1)), (.int 2, .ok (.int 2))]) := ⟨rfl, rfl⟩

/-- R11, no fixture: the key is in the domain, but an other entry of a lazy map fails (a map over
`SUBSET`, which TLC keeps lazy). `@@` forces it; `EXCEPT` does not. This is the `Forced`
hypothesis, which the Rust does not check. -/
def lazyMap : Expr :=
  .fnCons "i" (.powerset (setE [int 1]))
    (.ite (.eq (.var "i") .setNil) (.div (int 1) (int 0)) (int 1))

example :
    eval (envV (.set [.int 1])) (.mem v (.domain lazyMap)) = .ok (.bool true) ∧
      eval (envV (.set [.int 1])) (.override (.single v (int 5)) lazyMap) = .error .divZero ∧
      eval (envV (.set [.int 1])) (.except lazyMap v (int 5)) =
        .ok (.fn [(.set [], .error .divZero), (.set [.int 1], .ok (.int 5))]) := ⟨rfl, rfl, rfl⟩

/-- R12, range-proof.json "a value in the range needs no check", value `4`. -/
example :
    eval (envV (.int 4)) (checked (.and (.le (int 0) v) (.le v (int 3))) v (int 0) "Talia r") =
        .error (.assert "Talia r") ∧
      eval (envV (.int 4)) v = .ok (.int 4) := ⟨rfl, rfl⟩

/-- R13, range-proof.json "the same write when an earlier entry did not pass is refused", value
`[old |-> <<9, 2>>, k |-> 2, e |-> 3]`: the written entry passes, the old entry does not. -/
def written : Expr := .except (.field v "old") (.field v "k") (.field v "e")

def r13Value : Value :=
  recV [("old", .fn [(.int 1, .ok (.int 9)), (.int 2, .ok (.int 2))]), ("k", .int 2), ("e", .int 3)]

example :
    eval (envV r13Value)
        (.letIn "w" written (.assert (.all "i" (.domain (.var "w"))
          (.mem (.apply (.var "w") (.var "i")) (.interval (int 0) (int 3)))) "Talia r")) =
        .error (.assert "Talia r") ∧
      eval (envV r13Value)
        (.letIn "w" written (.assert (.mem (.apply (.var "w") (.field v "k"))
          (.interval (int 0) (int 3))) "Talia r")) = .ok (.bool true) := ⟨rfl, rfl⟩

/-- `TaliaTypeOK`, no fixture: a range conjunct that does not hold cannot go. -/
example :
    eval (envV (.int 4)) (.and tt (.mem v (.interval (int 0) (int 3)))) = .ok (.bool false) ∧
      eval (envV (.int 4)) tt = .ok (.bool true) := ⟨rfl, rfl⟩

/-- R14 and R9, let-share.json "a value that reads the binder must not move", value `{-5}`: a
value that reads the binder `i`, moved above it, reads no `i`. -/
example :
    eval (envV (.set [.int (-5)])) (substE "y" (.add (.var "i") (int 1))
        (.all "i" v (.gt (.var "y") (int 0)))) = .ok (.bool false) ∧
      eval (envV (.set [.int (-5)])) (.letIn "y" (.add (.var "i") (int 1))
        (.all "i" v (.gt (.var "y") (int 0)))) = .error (.unbound "i") := ⟨rfl, rfl⟩

/-- R15, simplify.json "a bound above the length is refused", value
`[s |-> <<1, 2>>, n |-> 5]`. -/
def r15Value : Value :=
  recV [("s", .fn [(.int 1, .ok (.int 1)), (.int 2, .ok (.int 2))]), ("n", .int 5)]

example :
    eval (envV r15Value) (.gt (.len (.subseq (.field v "s") (int 1) (.field v "n"))) (int 0)) =
        .error .subseqIndex ∧
      eval (envV r15Value) (.gt (.field v "n") (int 0)) = .ok (.bool true) := ⟨rfl, rfl⟩

/-- R6, no fixture: a map that TLC keeps lazy (over `SUBSET`) fails only when a comparison forces
it. force-once.json "a map forces only with the comparison" uses a map over `1..2`, which TLC
makes a table at once outside `KeepLazy`, so both forces fail there. -/
example :
    eval (envV (.int 0)) (.ite (.ne (.setCons lazyMap .setNil) .setNil) (int 7) (int 7)) =
        .ok (.int 7) ∧
      eval (envV (.int 0)) (.ite (.eq lazyMap lazyMap) (int 7) (int 7)) = .error .divZero :=
  ⟨rfl, rfl⟩

/-- R1, no fixture: a body that reads a global `w`, put in a caller that binds `w`, reads the
binder of the caller. The Rust names are unique symbols, so this cannot occur there. -/
def r1Env : Env :=
  { envV (.int 0) with
    locals := [("w", .val (.int 100)), ("v", .val (.int 0))],
    ops := [("G", defOp (envV (.int 0)) ["p"] (.add (.var "p") (.apply (.var "w") (int 1))))] }

example :
    eval r1Env (.call "G" v) = .ok (.int 1) ∧
      eval r1Env (substE "p" v (.add (.var "p") (.apply (.var "w") (int 1)))) = .error .notFn :=
  ⟨rfl, rfl⟩

/-- R3a, no fixture: the 2 member tests in another order, when the first fails. -/
def r3aOrd (s : String) : Nat := if s = "g" then 0 else 1

example :
    eval (envV (recV [("f", .str "s"), ("g", .int 5)]) r3aOrd)
        (.and (.mem (.field v "f") (.interval (int 1) (int 2)))
          (.mem (.field v "g") (setE [int 1]))) = .error .member ∧
      eval (envV (recV [("f", .str "s"), ("g", .int 5)]) r3aOrd)
        (.mem v (.recSetCons "f" (.interval (int 1) (int 2))
          (.recSetCons "g" (setE [int 1]) .recSetNil))) = .ok (.bool false) := ⟨rfl, rfl⟩

/-- R3b, membership.json "a field before tag with 2 types needs the dispatch", value
`[a |-> "x", tag |-> "B"]`, with `a` before `tag` in TLC's order. -/
def r3bOrd (s : String) : Nat := if s = "a" then 0 else if s = "tag" then 1 else 2

def r3bLeft : Expr :=
  .case (.eq (.field v "tag") (str "A")) (.mem (.field v "a") (.interval (int 1) (int 2)))
    (.case (.eq (.field v "tag") (str "B")) (.mem (.field v "a") (setE [str "x"])) .caseEnd)

def r3bRight : Expr :=
  .mem v (.cup (.recSetCons "a" (.interval (int 1) (int 2)) (.recSetCons "tag" (setE [str "A"]) .recSetNil))
    (.recSetCons "a" (setE [str "x"]) (.recSetCons "tag" (setE [str "B"]) .recSetNil)))

example :
    eval (envV (recV [("a", .str "x"), ("tag", .str "B")]) r3bOrd) r3bLeft = .ok (.bool true) ∧
      eval (envV (recV [("a", .str "x"), ("tag", .str "B")]) r3bOrd) r3bRight = .error .member :=
  ⟨rfl, rfl⟩

/-- R3b, no fixture: the same fault for a field `w` that sorts after `tag` by its text, when TLC
read `w` first. The Rust test `name > "tag"` (membership/sets.rs:114) does not check `w`. -/
def r3bOrdW (s : String) : Nat := if s = "w" then 0 else if s = "tag" then 1 else 2

def r3bRightW : Expr :=
  .mem v (.cup (.recSetCons "tag" (setE [str "A"]) (.recSetCons "w" (.interval (int 1) (int 2)) .recSetNil))
    (.recSetCons "tag" (setE [str "B"]) (.recSetCons "w" (setE [str "x"]) .recSetNil)))

def r3bLeftW : Expr :=
  .case (.eq (.field v "tag") (str "A")) (.mem (.field v "w") (.interval (int 1) (int 2)))
    (.case (.eq (.field v "tag") (str "B")) (.mem (.field v "w") (setE [str "x"])) .caseEnd)

example :
    eval (envV (recV [("tag", .str "B"), ("w", .str "x")]) r3bOrdW) r3bLeftW = .ok (.bool true) ∧
      eval (envV (recV [("tag", .str "B"), ("w", .str "x")]) r3bOrdW) r3bRightW =
        .error .member := ⟨rfl, rfl⟩

/-- R3c, membership.json "a failing range needs a total set", value `<<>>`. -/
example :
    eval (envV (.fn [])) (.and (.eq (.domain v) (.domain v))
        (.all "k" (.domain v) (.mem (.apply v (.var "k")) (.interval (.div (int 1) (int 0)) (int 2))))) =
        .ok (.bool true) ∧
      eval (envV (.fn [])) (.mem v (.fnSet (.domain v) (.interval (.div (int 1) (int 0)) (int 2)))) =
        .error .divZero := ⟨rfl, rfl⟩

/-- R3d, membership.json "a failing set needs a total set", value `{}`. -/
example :
    eval (envV (.set [])) (.all "x" v (.mem (.var "x") (.interval (.div (int 1) (int 0)) (int 3)))) =
        .ok (.bool true) ∧
      eval (envV (.set [])) (.subseteq v (.interval (.div (int 1) (int 0)) (int 3))) =
        .error .divZero := ⟨rfl, rfl⟩

/-- R3e, no fixture: a second set that fails is not read when the first test holds. -/
example :
    eval (envV (.int 1)) (.or (.mem v .intSet) (.mem v (.fnSet (.div (int 1) (int 0)) .intSet))) =
        .ok (.bool true) ∧
      eval (envV (.int 1)) (.mem v (.cup .intSet (.fnSet (.div (int 1) (int 0)) .intSet))) =
        .error .divZero := ⟨rfl, rfl⟩

/-- R3g, membership.json "a value outside the type is refused", value `[f |-> "z"]`. -/
example :
    eval (envV (recV [("f", .str "z")])) (.ne (.field v "f") (str "c")) = .ok (.bool true) ∧
      eval (envV (recV [("f", .str "z")]))
        (.mem (.field v "f") (.diff (setE [str "a", str "b", str "c"]) (setE [str "c"]))) =
        .ok (.bool false) := ⟨rfl, rfl⟩

end Emitter.Examples
