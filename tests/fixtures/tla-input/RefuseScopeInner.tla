---- MODULE RefuseScopeInner ----
\* `C <-[M] Def` for a module M that the spec reaches only through LOCAL
\* INSTANCE inside an extended module (LocalLib reaches LocalHelp). Refused
\* (a refusal test).
EXTENDS Naturals, LocalLib
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Other(y) == y + y
Inv == x >= 0
====
