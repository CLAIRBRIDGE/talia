---- MODULE PrimeCall ----
(* Primed call rule: `kind(n)'` is a primed call, a read in TLC (getPrimedVar *)
(* follows only operators of arity 0), so the domain of val stays known   *)
(* and the CHOOSE condition val[n] cannot stop.                            *)
EXTENDS Integers
Nodes == 1 .. 3
VARIABLE val
kind(n) == IF val[n] = 0 THEN "zero" ELSE "pos"
Init == val = [n \in Nodes |-> 0]
Next == \E n \in Nodes : val[n] < 2 /\ val' = [val EXCEPT ![n] = @ + 1]
Some0 == (CHOOSE n \in Nodes : val[n] = 0 \/ n = 3) \in Nodes
Grow == [][\A n \in Nodes : kind(n)' = "zero" => kind(n) = "zero"]_val
Stay == [][\A n \in Nodes : kind(n)' = "pos" => kind(n) = "pos"]_val
====
