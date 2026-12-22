---- MODULE RefuseFnDom ----
\* G[x + 5] is outside DOMAIN G. TLC visits "zeta" first and the \E holds there;
\* native visits "alpha" first and would stop at G[x + 5]: refused.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
G == [i \in 0..1 |-> i]
Inv == \E s \in {"zeta", "alpha"} : s = "zeta" \/ G[x + 5] = 0
====
