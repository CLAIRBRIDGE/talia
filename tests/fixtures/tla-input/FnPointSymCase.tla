---- MODULE FnPointSymCase ----
\* The points of a function.
\* The body stops at x = 0 (kind Case: a CASE with no true arm; Div: a division by zero);
\* Ok is the control, whose body cannot stop. TLC 1.7.4 computes a point only where the spec
\* applies the function and every point where it reads the function as a whole value.
EXTENDS Naturals, TLC
CONSTANT P
VARIABLES n, q
F == [x \in 0..2 |-> CASE x > 0 -> 10 * x]
Perms == Permutations(P)
Init == n = 1 /\ q \in P
Next == n' = 3 - n /\ q' \in P
Inv == F[n] >= 10
====
