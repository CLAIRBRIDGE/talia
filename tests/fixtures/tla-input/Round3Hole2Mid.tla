---- MODULE Round3Hole2Mid ----
EXTENDS Naturals
VARIABLES a, b
Op(p) == a' = 1 - a /\ b' = b + p
L == INSTANCE Round3HoleLib
Inv == L!Inv
====
