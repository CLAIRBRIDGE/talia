---- MODULE ChSum ----
\* A set of an integer and a model value. TLC puts the
\* model value first (probe PD). The import refuses the set at its typing (TY4),
\* so it writes no pick: the refused neighbour of the by-value form.
EXTENDS Integers
CONSTANT M
VARIABLE x
Init == x = CHOOSE y \in {-1, M} : y # -1
Next == UNCHANGED x
IsM == x = M
====
