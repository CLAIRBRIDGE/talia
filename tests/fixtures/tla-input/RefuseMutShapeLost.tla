---- MODULE RefuseMutShapeLost ----
\* A shape of a variable that the domain proof must not give (rule g; the
\* mutation test of the importer's proof rules). In a state where Inv reads f[k]
\* outside DOMAIN f, TLC visits "zeta" first, where the \A is FALSE; native
\* visits "alpha" first and reads it. Refused at the \A.
\* Lost: Shrink writes f through its primed parameter g.
EXTENDS Naturals
VARIABLES x, f
Shrink(g) == g' = [i \in 1..1 |-> 0]
Init == x = 0 /\ f = [i \in 1..2 |-> 0]
Next == x' = 1 - x /\ Shrink(f)
Inv == x = 0 \/ (\A s \in {"zeta", "alpha"} : s # "zeta" /\ \A k \in 1..2 : f[k] = 0)
====
