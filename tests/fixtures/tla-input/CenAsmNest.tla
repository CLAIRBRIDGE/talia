---- MODULE CenAsmNest ----
\* Census (an ASSUME of a module instanced inside an instanced module): TLC 1.7.4 does not check it.
EXTENDS Naturals
VARIABLE x
INSTANCE CenAsmNestM
Init == x = 0
Next == x' = 1 - x
Inv == x <= Top2
====
