---- MODULE OptInt ----
(* A type invariant tests Option values against Int, Nat and UNION {...}  *)
(* The import follows TLC: an untyped model value is not in Int or Nat.     *)
EXTENDS Integers
CONSTANT NULL
VARIABLE slot
Init == slot = [i \in 0..1 |-> NULL]
Next == \E i \in 0..1, v \in {-1, 1} : slot[i] = NULL /\ slot' = [slot EXCEPT ![i] = v]
IntOK == slot \in [0..1 -> Int \cup {NULL}]
UnionOK == slot \in UNION {[0..1 -> Int \cup {NULL}]}
NullFirst == slot \in [0..1 -> {NULL} \cup Int]
NatOK == slot \in [0..1 -> Nat \cup {NULL}]
AllInt == \A i \in 0..1 : slot[i] \in Int
UnionTwo == slot \in UNION {[0..1 -> Int \cup {NULL}], [0..1 -> Nat \cup {NULL}]}
====
