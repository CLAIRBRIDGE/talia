---------------------------- MODULE ScopedValM ----------------------------
CONSTANT S
VARIABLE x
None == CHOOSE v : v \notin S
Init == x = None
Next == \E s \in S : x' = s
===========================================================================
