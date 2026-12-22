---- MODULE ScopeJ4M ----
EXTENDS Naturals
LOCAL INSTANCE ScopeJ4N
Len(s) == 99
F(s) == Len(s) + G(<<1>>)
====
