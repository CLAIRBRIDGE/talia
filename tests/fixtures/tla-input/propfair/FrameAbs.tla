---- MODULE FrameAbs ----
VARIABLES a, b
Init == a = FALSE /\ b = FALSE
Flip == a' = ~a /\ UNCHANGED b
Stay == UNCHANGED <<a,b>>
MoveB == b' = ~b /\ UNCHANGED a
Next == Flip \/ Stay
Small == Init /\ [][Next]_a /\ WF_b(Stay)
Partial == Init /\ [][MoveB]_<<a,b>> /\ WF_a(MoveB)
====
