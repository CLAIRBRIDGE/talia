---- MODULE EnabledInstWeakAbs ----
EXTENDS Naturals
VARIABLES a, b
A == a' = 1 - a /\ b' = b
Live == WF_<<a, b>>(A)
====
