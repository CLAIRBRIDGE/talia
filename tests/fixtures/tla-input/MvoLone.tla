---- MODULE MvoLone ----
\* A model value that the cfg names first as a lone constant (b = b), and later
\* in a set (S = {a, b}). TLC 1.7.4 orders model values by the place where the
\* cfg first names them: b, a. The CHOOSE gives b, and PicksB holds (1 state).
CONSTANTS b, S
VARIABLE x
Init == x = CHOOSE s \in S : TRUE
Next == x' = x
PicksB == x = b
====
