---- MODULE CenAsmLocal ----
\* Census (an ASSUME reached through LOCAL INSTANCE in an extended module): TLC 1.7.4 does not check it.
EXTENDS Naturals, CenAsmLocalL
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x <= Lim
====
