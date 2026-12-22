---- MODULE RefuseRecFunTop ----
\* Census OP8 (the module-level form): a recursive function definition at module level. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
fact[n \in 0..3] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
Init == x = 0
Next == x' = 1 - x
Inv == fact[3] = 6
====
