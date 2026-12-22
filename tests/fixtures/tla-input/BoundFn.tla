------------------------------ MODULE BoundFn ------------------------------
\* Key rule (k):
\* a name bound in [D -> T] (D a constant) has the DOMAIN D. TLC visits "zeta"
\* first, where each outer \A is FALSE; native visits "alpha" first. Direct,
\* Inner and Choose (the form of MCReachable, over integers): imported, judged.
\* Codomain and Union: the key is not in the DOMAIN of every element: refused
\* at the outer \A (a mutant of the rule imports each, and native stops).
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n' = (n + 1) % 3
Direct == \A g \in [{1, 2} -> {0, 1}] : g[1] + g[2] >= 0
Inner == \A s \in {"zeta", "alpha"} : s # "zeta" /\ \A g \in [{1, 2} -> {0}] : g[2] = 0
Choose == (CHOOSE k \in {1, 2} : \A g \in [{1, 2} -> {0, 1}] : g[k] >= 0) = 1
Codomain == \A s \in {"zeta", "alpha"} : s # "zeta" /\ \A g \in [{1, 2} -> {0, 3}] : g[3] = 0
Union == \A s \in {"zeta", "alpha"} : s # "zeta" /\ \A g \in [{1, 2} -> {0}] \cup [{1} -> {0}] : g[2] = 0
=============================================================================
