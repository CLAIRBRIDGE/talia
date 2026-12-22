---- MODULE RegWrite ----
\* TLCSet(n, v) of a register that nothing checked reads, in an ASSUME, as a
\* line of an action and in an invariant: TRUE, with v evaluated. Unused is not
\* reached by the cfg.
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(2, 7)
Init == x = 0
Step == /\ x < 3
        /\ x' = x + 1
        /\ TLCSet(1, x)
Reset == x = 3 /\ x' = 0 /\ TLCSet(3, <<x, x'>>)
Next == Step \/ Reset
Inv == TLCSet(4, x) /\ x <= 3
Never == x # 3
Unused == TLCGet(2) = 7
====
