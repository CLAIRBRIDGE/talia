---- MODULE Round5Unreached ----
EXTENDS ModNest
---- MODULE Hidden ----
\* This nested module needs no substitutions.
Good == TRUE
====
UnusedLet == LET L == INSTANCE Hidden IN L!Good
UnusedParamLet == LET L(y) == INSTANCE Hidden IN TRUE
====
