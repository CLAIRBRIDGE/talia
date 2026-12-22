---- MODULE OptMixed ----
(* One call passes an integer, another an Option value: refused. *)
EXTENDS Integers
CONSTANT NULL
VARIABLE slot
Write(i, v) == slot' = [slot EXCEPT ![i] = v]
Init == slot = [i \in 0..1 |-> NULL]
Next == \E i \in 0..1 : \/ slot[i] = NULL /\ Write(i, 1)
                        \/ Write(i, slot[1 - i])
Filled == \A i \in 0..1 : slot[i] = NULL \/ slot[i] = 1
====
