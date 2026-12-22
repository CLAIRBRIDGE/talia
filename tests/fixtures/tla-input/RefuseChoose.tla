----------------------------- MODULE RefuseChoose ----------------------------
CONSTANT Proc
VARIABLE x
Init == x = CHOOSE p \in {"b", "a"} : TRUE
Next == UNCHANGED x
==============================================================================
