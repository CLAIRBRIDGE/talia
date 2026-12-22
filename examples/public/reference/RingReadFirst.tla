-------------------------- MODULE RingReadFirst --------------------------
EXTENDS Simple
ReadFirst(self) == /\ pc[self] = "a"
                   /\ y' = [y EXCEPT ![self] = x[(self-1) % N]]
                   /\ pc' = [pc EXCEPT ![self] = "b"]
                   /\ UNCHANGED x
PublishLast(self) == /\ pc[self] = "b"
                     /\ x' = [x EXCEPT ![self] = 1]
                     /\ pc' = [pc EXCEPT ![self] = "Done"]
                     /\ UNCHANGED y
FaultyNext == (\E self \in ProcSet: ReadFirst(self) \/ PublishLast(self))
              \/ Terminating
FaultySpec == Init /\ [][FaultyNext]_vars
=========================================================================
