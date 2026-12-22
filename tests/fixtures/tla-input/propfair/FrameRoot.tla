---- MODULE FrameRoot ----
VARIABLES a, b
Init == a = FALSE /\ b = FALSE
Next == b' = ~b /\ UNCHANGED a
Abs == INSTANCE FrameAbs
Spec == Init /\ [][Next]_<<a,b>>
PSmall == Abs!Small
PPartial == Abs!Partial
====
