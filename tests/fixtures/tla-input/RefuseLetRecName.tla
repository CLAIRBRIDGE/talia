---- MODULE RefuseLetRecName ----
\* RECURSIVE inside LET: F named without its
\* arguments (passed to an operator) is refused where the model reaches it
\* (a refusal test).
EXTENDS Naturals
VARIABLE x
Twice(G(_), a) == G(G(a))
Init == x = 0
Next == x' = 1 - x
Inv == LET RECURSIVE Down(_)
           Down(n) == IF n = 0 THEN 0 ELSE Down(n - 1)
       IN Twice(Down, x) = 0
====
