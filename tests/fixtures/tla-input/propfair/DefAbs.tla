---- MODULE DefAbs ----
VARIABLE d
Go == d' = TRUE
Vars == <<d>>
P == WF_Vars(Go)
====
