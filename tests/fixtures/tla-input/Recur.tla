-------------------------------- MODULE Recur ---------------------------------
(* A RECURSIVE operator that calls itself on a smaller set, with the CHOOSE   *)
(* idiom LET x == CHOOSE x \in S : TRUE (the binder has the name of the LET). *)
EXTENDS Naturals, FiniteSets
RECURSIVE Sum(_, _)
Sum(f, S) == IF S = {} THEN 0
                       ELSE LET x == CHOOSE x \in S : TRUE
                            IN  f[x] + Sum(f, S \ {x})
VARIABLE v
Init == v = [i \in 1..3 |-> 0]
Next == \E i \in 1..3 : v[i] < 1 /\ v' = [v EXCEPT ![i] = 1]
Total == Sum(v, 1..3) = Cardinality({i \in 1..3 : v[i] = 1})
Small == Sum(v, 1..3) < 3
================================================================================
