---- MODULE CenScopeTwice ----
\* Census (C <-[M] Def with M instanced twice): a scoped substitution of a module instanced twice.
EXTENDS Naturals
VARIABLE x
A == INSTANCE CenScopeM WITH v <- x
B == INSTANCE CenScopeM WITH v <- x + 1
New == 4
Init == x = 0
Next == x' = (x + 1) % 3
Inv == A!Low /\ B!Low
====
