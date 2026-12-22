---- MODULE ReplRecAction ----
\* The cfg replaces the action Act by a recursive action: refused at the call.
EXTENDS Naturals
VARIABLE x
RECURSIVE MCAct(_)
Act(n) == x' = 1 - x
MCAct(n) == IF n = 0 THEN x' = 1 - x ELSE MCAct(n - 1)
Init == x = 0
Next == Act(2)
Small == x < 2
====
