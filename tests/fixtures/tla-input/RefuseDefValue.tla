---- MODULE RefuseDefValue ----
\* A cfg value `D = v` for a definition with parameters (load.rs).
\* Refused (a refusal test).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Lim(n) == n + 1
Inv == x <= Lim(1)
====
