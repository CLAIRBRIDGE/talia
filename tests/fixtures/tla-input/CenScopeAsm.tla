---- MODULE CenScopeAsm ----
\* Census (C <-[M] Def and the named ASSUMEs of M): the cfg replaces Lim in
\* the instanced module; its named ASSUME AOk is read through the instance (TLC does
\* not check an instanced ASSUME, the name still means its formula).
\*
EXTENDS Naturals
VARIABLE x
I == INSTANCE CenScopeAsmM
Big == 0
Init == x = 0
Next == x' = 1 - x
Inv == ~I!AOk /\ x <= 1
====
