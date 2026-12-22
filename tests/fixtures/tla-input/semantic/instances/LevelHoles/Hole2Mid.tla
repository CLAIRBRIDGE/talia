---- MODULE Hole2Mid ----
EXTENDS Naturals
VARIABLES a, b
Op(p) == a' = 1 - a /\ b' = b + p
L == INSTANCE HoleLib
Inv == L!Inv
====
