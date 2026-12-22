---- MODULE ReplNames ----
\* The report names the place of the text that was checked: MCSmall.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Small == x < 5
MCSmall == x < 1
====
