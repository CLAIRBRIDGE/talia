---- MODULE PrecUnionX ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == UNION {{1}, {2}} \X {3}
ASSUME PrintT(<<"value", Use>>)
====
