---- MODULE PrecSubsetX ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == SUBSET {1} \X {2}
ASSUME PrintT(<<"value", Use>>)
====
