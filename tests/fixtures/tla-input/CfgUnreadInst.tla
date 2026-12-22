---- MODULE CfgUnreadInst ----
\* Census CON5: C <-[M] D for an instanced module M.
\* TLC 1.7.4 applies <-[M] only to a definition of M. For the CONSTANT K of M
\* (CfgUnreadInst.cfg) it stops on the cfg ("the identifier K does not appear in
\* the specification"); the import refuses it. For the definition Big of M,
\* replaced by a value that stops and read by nothing (CfgUnreadInstDef.cfg), TLC
\* does not compute it: both hold. Read through I!Big (CfgUnreadInstRead.cfg,
\* Big <-[CfgUnreadM] Two), the value is the replacement.
EXTENDS Naturals
VARIABLE n
I == INSTANCE CfgUnreadM WITH K <- 1
Init == n = 1
Next == n' = 3 - n
Inv == n \in 1..2 /\ I!Low
InvBig == I!Big = 1
Two == 2
StopFun == [x \in 0..2 |-> CASE x = 1 -> 10 [] x = 2 -> 20]
====
