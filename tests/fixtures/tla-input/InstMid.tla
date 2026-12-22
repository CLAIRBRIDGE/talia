-------------------------------- MODULE InstMid --------------------------------
(* Instanced by InstNest; it instances InstLeaf itself.                       *)
LOCAL INSTANCE Naturals
CONSTANT Max
VARIABLE n
L == INSTANCE InstLeaf WITH Limit <- Max, c <- n
MInit == L!LInit
MNext == L!LNext
Low == n <= Max
================================================================================
