---- MODULE ConstInv ----
\* An invariant that reads no variable and is FALSE. TLC 1.7.4 stops before the
\* search with "The invariant of Never is equal to FALSE"; native reports a
\* violation in the initial state. The judge reads both as a violation.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Never == 1 = 2
Small == x \in {0, 1}
====
