---- MODULE RefuseMutShapeClosed ----
\* A shape of a variable that the domain proof must not give (rule g; the
\* mutation test of the importer's proof rules). In a state where Inv reads f[k]
\* outside DOMAIN f, TLC visits "zeta" first, where the \A is FALSE; native
\* visits "alpha" first and reads it. Refused at the \A.
\* Closed: 0..Top reads the variable x through Top; at x = 1, f[1] is outside.
EXTENDS Naturals
VARIABLES x, f
Top == x
Init == x = 0 /\ f = [i \in 0..Top |-> 0]
Next == x' = 1 - x /\ f' = f
Inv == x = 0 \/ (\A s \in {"zeta", "alpha"} : s # "zeta" /\ \A k \in 0..Top : f[k] = 0)
====
