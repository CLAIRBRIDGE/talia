---- MODULE CfgUnreadDef ----
\* Census CON5: substitutions that TLC 1.7.4 does not
\* compute at the start, so a value that stops and that nothing reads stops
\* neither side: an operator constant with parameters F(_) <- StopOp
\* (CfgUnreadOp.cfg; TLC computes only a target without parameters), and a
\* DEFINITION D <- StopInt (CfgUnreadDef.cfg; TLC computes the definitions of
\* the spec at the start but drops each error).
EXTENDS Naturals
CONSTANT F(_)
VARIABLE n
Init == n = 1
Next == n' = 3 - n
Inv == n \in 1..2
D == 5
StopInt == 1 \div 0
StopOp(x) == x \div 0
====
