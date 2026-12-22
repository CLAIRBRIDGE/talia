---- MODULE LvFairArgBad ----
VARIABLE x
Always(p) == [](x = p)
Fair(A(_)) == WF_x(A(1))
Spec == Fair(Always)
====
