-------------------------------- MODULE DupDef ---------------------------------
(* DupBase reached twice: by EXTENDS through DupA and by LOCAL INSTANCE in     *)
(* DupB (MCQuicksort reaches NaturalsInduction so). One definition of Double. *)
EXTENDS DupA, DupB
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Quad(x) = Twice(Twice(x))
================================================================================
