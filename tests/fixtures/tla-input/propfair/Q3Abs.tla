---- MODULE Q3Abs ----
EXTENDS Naturals
VARIABLE a
Go == 1 - a = a'
vars == <<a>>
AFair == WF_vars(Go)
====
