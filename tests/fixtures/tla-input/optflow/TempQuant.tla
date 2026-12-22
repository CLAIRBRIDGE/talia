---- MODULE TempQuant ----
(* \A and \E over strings with a temporal body: each element *)
(* is its own temporal formula, and TLC and native read the atoms of every *)
(* element on every state, so no element order decides the result.        *)
EXTENDS Integers
VARIABLE x
f == [s \in {"a"} |-> 1]
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
EachOften == \A s \in {"b", "a"} : []<>(x = 1 \/ s = "a")
EachStays == \A s \in {"b", "a"} : <>[](x = 0 \/ s = "a")
SomeStop == \E s \in {"b", "a"} : <>[](f[s] = x + 1)
EachStop == \A s \in {"b", "a"} : []<>(f[s] = x + 1)
TabStop == \E s \in {"a", "b"} : (x = 5) ~> (f[s] = x)
StateLevel == [](\E s \in {"b", "a"} : f[s] = x + 1)
====
