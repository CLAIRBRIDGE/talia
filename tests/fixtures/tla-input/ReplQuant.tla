---- MODULE ReplQuant ----
\* The cfg replaces Chk by MCChk, a CASE with no true arm at x = 0. TLC visits "zeta"
\* first and stops the \A there; native would visit "alpha" first and reach the CASE.
EXTENDS Naturals
VARIABLE x
Chk == TRUE
MCChk == CASE x = 5 -> TRUE
Init == x = 0
Next == x' = 1 - x
Inv == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ Chk
====
