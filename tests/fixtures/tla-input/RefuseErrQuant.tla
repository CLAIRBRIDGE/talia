---- MODULE RefuseErrQuant ----
\* TLC visits "zeta" first and the \A is FALSE there; native visits "alpha" first
\* and would stop at Head of the empty sequence: refused.
EXTENDS Integers, Sequences
VARIABLES x, q
Init == x = 0 /\ q = Tail(<<1>>)
Next == x' = 1 - x /\ q' = q
All == x >= 0 /\ (\A s \in {"zeta", "alpha"} : s # "zeta" /\ Head(q) = 0)
====
