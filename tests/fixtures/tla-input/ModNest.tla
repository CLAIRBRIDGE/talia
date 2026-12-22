---------------------------- MODULE ModNest ----------------------------
\* A module inside a module that no INSTANCE of the model reaches.
EXTENDS Naturals
VARIABLE x
---------------------------- MODULE Inner ----------------------------
VARIABLE y
Two == y + 2
======================================================================
Init == x = 0
Next == x' = (x + 1) % 4
Inv == x < 4
I(y) == INSTANCE Inner
========================================================================
