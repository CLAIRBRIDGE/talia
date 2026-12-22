---- MODULE FnPointCfgBase ----
\* The base module of FnPointCfg (C <- MCC).
EXTENDS Naturals
CONSTANT C
VARIABLE n
Init == n = 1
Next == n' = 3 - n
Inv == C[n] >= 10
====
