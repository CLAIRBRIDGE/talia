---- MODULE SeqInst ----
\* An operator of a standard module through a named INSTANCE (census INST4).
EXTENDS Naturals
VARIABLE x
S == INSTANCE Sequences
Init == x = 0
Next == x' = (x + S!Len(<<1>>)) % 3
====
