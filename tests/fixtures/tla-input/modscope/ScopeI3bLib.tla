---- MODULE ScopeI3bLib ----
EXTENDS Naturals
VARIABLE z
Helper(a) == a + z
Use == Helper(1)
====
