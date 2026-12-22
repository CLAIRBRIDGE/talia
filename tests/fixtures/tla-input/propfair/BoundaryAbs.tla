---- MODULE BoundaryAbs ----
EXTENDS Naturals
VARIABLE a
Init == a = 0
Hit == a' = 1
BadHit == a' = 2
Stay == UNCHANGED a
P == Init /\ [][Hit]_a /\ WF_a(Hit)
Bad == Init /\ [][BadHit]_a /\ WF_a(Stay)
====
