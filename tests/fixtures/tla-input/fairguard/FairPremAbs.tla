---- MODULE FairPremAbs ----
EXTENDS Naturals
VARIABLE a
Go == a' = 1 - a
vars == <<a>>
AFair == WF_vars(Go)
====
