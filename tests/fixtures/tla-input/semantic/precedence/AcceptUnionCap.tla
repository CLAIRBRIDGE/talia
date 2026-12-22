---- MODULE AcceptUnionCap ----
EXTENDS Naturals, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == UNION {{1, 2}} \cap {2}
ASSUME PrintT(<<"value", Use>>)
====
