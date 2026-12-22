------------------------------- MODULE InstBase -------------------------------
(* Instanced by Inst.tla with Limit <- Max and count <- n.                      *)
EXTENDS Naturals
CONSTANT Limit
VARIABLE count
Step == 1
Init == count = 0
Inc == count < Limit /\ count' = count + Step
Reset == count = Limit /\ count' = 0
Next == Inc \/ Reset
InRange == count \in 0..Limit
================================================================================
