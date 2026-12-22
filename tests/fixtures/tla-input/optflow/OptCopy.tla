---- MODULE OptCopy ----
(* Every call passes an Option value: the parameter is an Option. *)
EXTENDS Integers
CONSTANT NULL
VARIABLE slot
Write(i, v) == slot' = [slot EXCEPT ![i] = v]
Init == slot \in {[i \in 0..1 |-> NULL], [i \in 0..1 |-> IF i = 0 THEN 5 ELSE NULL]}
Next == \E i \in 0..1 : Write(i, slot[1 - i])
Same == slot[0] = slot[1]
Known == \A i \in 0..1 : slot[i] = NULL \/ slot[i] = 5
====
