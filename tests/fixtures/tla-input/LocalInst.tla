------------------------------ MODULE LocalInst ------------------------------
(* Instanced by LocalScope; its LOCAL INSTANCE stays inside it.               *)
LOCAL INSTANCE Naturals
LOCAL INSTANCE LocalHelp
Triple(x) == x + Twice(x)
=============================================================================
