----------------------------- MODULE FairGuardInst --------------------------
(* The fair formula is written in an instanced module: refused. *)
EXTENDS Naturals
VARIABLE x
I == INSTANCE FairGuardInner
Spec == I!Spec
Live == <>(x = 3)
=============================================================================
