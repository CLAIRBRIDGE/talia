---- MODULE RefuseMutShapeMeet ----
\* A shape of a variable that the domain proof must not give (rule g; the
\* mutation test of the importer's proof rules). In a state where Inv reads f[k]
\* outside DOMAIN f, TLC visits "zeta" first, where the \A is FALSE; native
\* visits "alpha" first and reads it. Refused at the \A.
\* Meet: y is an element of 1..2 or of 1..3; F[3] is outside.
EXTENDS Naturals
VARIABLE y
F == [i \in 1..2 |-> 0]
Init == y \in 1..2
Next == \/ \E a \in 1..2 : y' = a
        \/ \E b \in 1..3 : y' = b
Inv == y < 3 \/ (\A s \in {"zeta", "alpha"} : s # "zeta" /\ F[y] = 0)
====
