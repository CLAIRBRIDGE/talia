---- MODULE EnabledInstAngleAbs ----
EXTENDS Naturals
VARIABLES a, b
A == a' = 1 - a /\ b' = b
Inv == ~ENABLED <<A>>_<<a, b>>
====
