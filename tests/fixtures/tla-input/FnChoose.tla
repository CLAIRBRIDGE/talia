---- MODULE FnChoose ----
\* G and Gs: the only stop of the body is a key with no CHOOSE witness (x = 0); the import keeps a
\* constant map of the keys that have one and calls the function for any other key. Gd: the
\* set of the CHOOSE stops at x = 0 (a division by zero): no map, a call at each key (a map
\* would stop at x = 0, which the spec never applies). TLC 1.7.4 computes a point only where
\* the spec applies the function.
\*
\*
EXTENDS Naturals
VARIABLES n
Pairs == {<<1, 10>>, <<2, 20>>}
G == [x \in 0..2 |-> CHOOSE y \in 0..30 : <<x, y>> \in Pairs]
Gs == [x \in {"a", "b", "c"} |-> CHOOSE y \in 0..30 : <<IF x = "b" THEN 1 ELSE IF x = "c" THEN 2 ELSE 0, y>> \in Pairs]
Gd == [x \in 0..2 |-> CHOOSE y \in 1..(30 \div x) : y * x >= 30]
Init == n = 1
Next == n' = 3 - n
NextAll == n' = (n + 1) % 3
Good == G[n] = 10 * n /\ Gs[IF n = 1 THEN "b" ELSE "c"] = 10 * n
Bad == G[n] >= 10
Div == Gd[n] = 30 \div n
====
