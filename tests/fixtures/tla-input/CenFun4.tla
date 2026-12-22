---- MODULE CenFun4 ----
\* Census FUN4: [S -> T] enumerated.
EXTENDS Naturals
VARIABLE f
Init == f \in [{1, 2} -> {0, 1}]
Next == f' \in [{1, 2} -> {0, 1}] /\ f' # f
Inv == f[1] + f[2] <= 2
====
