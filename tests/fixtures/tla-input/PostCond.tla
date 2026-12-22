---- MODULE PostCond ----
\* Census CFG9: a POSTCONDITION in the cfg. The import
\* accepts the cfg, does not check the postcondition, and warns. TLC 1.7.4 does not
\* know the keyword and stops on this cfg; the judge writes a cfg without it.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x <= 2
Done == FALSE
====
