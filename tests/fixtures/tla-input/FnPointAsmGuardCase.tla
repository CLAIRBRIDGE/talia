---- MODULE FnPointAsmGuardCase ----
\* The points of a function.
\* The body stops at x = 0 (kind Case: a CASE with no true arm; Div: a division by zero);
\* Ok is the control, whose body cannot stop. TLC 1.7.4 computes a point only where the spec
\* applies the function and every point where it reads the function as a whole value.
EXTENDS Naturals, TLC
VARIABLE n
F == [x \in 0..2 |-> CASE x > 0 -> 10 * x]
ASSUME 1 > 2 => F \in [0..2 -> 0..20]
Init == n = 1
Next == n' = 3 - n
Inv == F[n] >= 10
====
