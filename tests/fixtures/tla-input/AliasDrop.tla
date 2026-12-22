---- MODULE AliasDrop ----
\* Census CFG7: ALIAS in the cfg of a model with variables. The import drops
\* it with a warning (TLC uses it only to print a trace).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x <= 2
Shown == [now |-> x, twice |-> 2 * x]
====
