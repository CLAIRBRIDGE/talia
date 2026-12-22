---- MODULE RefuseInitWrite ----
\* Init: TLC computes the value of x in the second disjunct and stops at the CASE;
\* the import reads Init as a set of states and would test y > 2 first and never
\* compute x: refused.
EXTENDS Naturals
VARIABLES x, y
Init == \/ x = 0 /\ y = 0
        \/ x = (CASE 1 # 1 -> 0) /\ y = 0 /\ y > 2
Next == UNCHANGED <<x, y>>
Small == x < 2
====
