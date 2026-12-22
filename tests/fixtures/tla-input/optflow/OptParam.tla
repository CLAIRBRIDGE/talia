---- MODULE OptParam ----
(* An operator writes its parameter into a function of Option values: the  *)
(* parameter's kind is known only at the call.                             *)
EXTENDS Integers
CONSTANT NULL
VARIABLE slot
Write(i, v) == slot' = [slot EXCEPT ![i] = v]
Init == slot = [i \in 0..1 |-> NULL]
Next == \E i \in 0..1, v \in 1..2 : slot[i] = NULL /\ Write(i, v)
Filled == \A i \in 0..1 : slot[i] = NULL \/ slot[i] \in 1..2
NoTwo == \A i \in 0..1 : slot[i] # 2
====
