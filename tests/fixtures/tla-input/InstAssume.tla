---------------------------- MODULE InstAssume ----------------------------
\* TLC 1.7.4 does not check the ASSUME of an instanced module; a named ASSUME
\* of it is still a definition.
VARIABLE x
I == INSTANCE InstAssumeM
INSTANCE InstAssumeM
Init == x = 0
Next == x' = x
Inv == I!Val = 1
InvName == ~Wrong
============================================================================
