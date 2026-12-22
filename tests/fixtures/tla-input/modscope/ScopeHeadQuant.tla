\* modscope C8, emit/fails.rs: Lib's Sequences Head under the root's own Head, in the form of
\* RefuseErrQuant: TLC visits "zeta" first and the \A is FALSE there; native visits "alpha" first
\* and would stop at Head of the empty sequence: refused.
---- MODULE ScopeHeadQuant ----
EXTENDS Integers
VARIABLES x, q
Head(s) == 0
L == INSTANCE ScopeHeadQuantLib
Init == x = 0 /\ q = <<>>
Next == x' = 1 - x /\ q' = q
All == x >= 0 /\ (\A s \in {"zeta", "alpha"} : s # "zeta" /\ L!H(q) = 0)
====
