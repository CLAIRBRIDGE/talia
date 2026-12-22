---- MODULE ChD2Scoped ----
\* Functions over an enum whose
\* member order is not TLC's. None = [MvoScopedM]b is written before S = {a, b}
\* (ChD2Scoped.cfg), so TLC orders b before a and picks (b :> b @@ a :> b):
\* Picked holds. Talia's enum is a, b, so the import does not write a plain
\* pick: the CHOOSE has several witnesses, and the import stops at run time.
EXTENDS Naturals
CONSTANT S
VARIABLE f
I == INSTANCE MvoScopedM
Init == f = CHOOSE g \in [S -> S] : TRUE
Next == UNCHANGED f
Picked == f[I!None] = I!None
====
