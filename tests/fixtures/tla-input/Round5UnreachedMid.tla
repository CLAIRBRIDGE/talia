---- MODULE Round5UnreachedMid ----
EXTENDS Naturals
VARIABLE x
---- MODULE Hidden ----
\* This nested module needs no substitutions.
Good == TRUE
====
UnusedLet == LET L == INSTANCE Hidden IN L!Good
Inv == x = 0
====
