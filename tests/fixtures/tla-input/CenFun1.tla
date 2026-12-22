---- MODULE CenFun1 ----
\* Census FUN1, FUN2: [x \in S |-> e], f[x], DOMAIN, EXCEPT ![a] = e and ![a][b].
EXTENDS Naturals
VARIABLE f, g
Init == f = [k \in {1, 2} |-> 0] /\ g = [k \in {1, 2} |-> [j \in {1, 2} |-> 0]]
Next == \E k \in DOMAIN f : f' = [f EXCEPT ![k] = (f[k] + 1) % 2] /\ g' = [g EXCEPT ![k][k] = f[k]]
Inv == \A k \in DOMAIN f : f[k] <= 1 /\ g[k][k] <= 1
====
