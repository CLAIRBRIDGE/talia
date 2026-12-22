---- MODULE CenPrimeAll ----
\* Census ACT8: x' \in [S -> T] and \A i : x'[i] = e.
EXTENDS Naturals
VARIABLE f
Init == f = [i \in {1, 2} |-> 0]
Next == f' \in [{1, 2} -> {0, 1}] /\ \A i \in {1, 2} : f'[i] # f[i]
Inv == f[1] = f[2]
====
