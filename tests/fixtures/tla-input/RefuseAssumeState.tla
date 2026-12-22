---- MODULE RefuseAssumeState ----
\* An ASSUME that reads a variable (emit/decls.rs). Refused (a
\* refusal test).
EXTENDS Naturals
VARIABLE x
ASSUME x >= 0
Init == x = 0
Next == x' = 1 - x
Inv == x >= 0
====
