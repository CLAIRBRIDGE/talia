---- MODULE EnabledInstStrongAbs ----
EXTENDS Naturals
VARIABLES a, b
A == a' = 1 - a /\ b' = b
Live == SF_<<a, b>>(A)
====
