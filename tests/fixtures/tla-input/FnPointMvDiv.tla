---- MODULE FnPointMvDiv ----
\* The points of a function.
\* The body stops at x = 0 (kind Case: a CASE with no true arm; Div: a division by zero);
\* Ok is the control, whose body cannot stop. TLC 1.7.4 computes a point only where the spec
\* applies the function and every point where it reads the function as a whole value.
EXTENDS Naturals, TLC
CONSTANTS P, Bad
VARIABLE q
Num(x) == IF x = Bad THEN 0 ELSE 1
F == [x \in P |-> (10 * Num(x) * Num(x)) \div Num(x)]
Init == q \in P \ {Bad}
Next == q' \in P \ {Bad}
Inv == F[q] >= 10
====
