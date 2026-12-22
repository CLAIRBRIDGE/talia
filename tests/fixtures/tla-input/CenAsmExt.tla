---- MODULE CenAsmExt ----
\* Census (an ASSUME of a module that an instanced module EXTENDS): TLC 1.7.4 does not check it.
EXTENDS Naturals
VARIABLE x
INSTANCE CenAsmExtM
Init == x = 0
Next == x' = 1 - x
Inv == x <= Top
====
