---- MODULE FnPointInstCase ----
\* The points of a function.
\* The body stops at x = 0 (kind Case: a CASE with no true arm; Div: a division by zero);
\* Ok is the control, whose body cannot stop. TLC 1.7.4 computes a point only where the spec
\* applies the function and every point where it reads the function as a whole value.
EXTENDS Naturals
VARIABLE n
Bar == [p \in 0..2 |-> CASE p > 0 -> 10 * p]
I == INSTANCE FnPointInner WITH pc <- Bar
Init == n = 1
Next == n' = 3 - n
Inv == n \in 1..2
InstApply == I!Read(n) >= 10
Refines == I!ISpec
====
