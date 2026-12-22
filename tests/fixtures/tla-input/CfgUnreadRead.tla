---- MODULE CfgUnreadRead ----
\* Census CON5: a CONSTANT C that the cfg substitutes
\* and that the run never computes: read only by a definition that nothing reads
\* (CfgUnreadRead.cfg), or only in an IF branch that the run never takes
\* (CfgUnreadDead.cfg). TLC 1.7.4 computes C at the start and stops. The control
\* CfgUnreadDeadOk.cfg substitutes a value that does not stop.
EXTENDS Naturals
CONSTANT C
VARIABLE n
Init == n = 1
Next == n' = 3 - n
Inv == n \in 1..2
Unused == C[1] + 1
InvDead == IF n > 5 THEN C[1] = 10 ELSE n \in 1..2
StopFun == [x \in 0..2 |-> CASE x = 1 -> 10 [] x = 2 -> 20]
Fine == [x \in 0..2 |-> 10 * x]
====
