---------------------------- MODULE ModNestInst ----------------------------
\* An INSTANCE of a module inside a module: refused.
EXTENDS Naturals
VARIABLE x
---------------------------- MODULE Inner ----------------------------
VARIABLE y
Two == y + 2
======================================================================
Init == x = 0
Next == x' = (x + 1) % 4
Inv == x < 4
J == INSTANCE Inner WITH y <- x
InvJ == J!Two < 9
========================================================================
