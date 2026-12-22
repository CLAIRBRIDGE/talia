---- MODULE CenAssumeRef ----
\* Census X:assume-ref, TMP17: ASSUME of the name of an ASSUME of an extended module.
EXTENDS Naturals, CenAssumeRefM
VARIABLE x
ASSUME PosLim
Init == x = 0
Next == x' = (x + 1) % Lim
Inv == x < Lim
====
