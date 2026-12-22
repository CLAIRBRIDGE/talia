---- MODULE CfgUnread ----
\* Census CON5: TLC 1.7.4 computes the value of each
\* CONSTANT that the cfg substitutes (C <- D) at the start, also when nothing reads
\* C, and stops when the value stops ("substitutes constant C with non-constant D").
\* One cfg per kind of value that stops: CfgUnreadFun (a function with a CASE
\* without OTHER), CfgUnreadApp (an application outside a DOMAIN), CfgUnreadSet (a
\* set with an element that stops), CfgUnreadInt (1 \div 0), CfgUnreadChoose (a
\* CHOOSE without a witness), CfgUnreadRec (a record). CfgUnreadOk is the control:
\* a value that does not stop. CfgUnreadScope (C <-[CfgUnread] StopFun): TLC
\* applies <-[M] only to a definition of M and stops on this cfg ("The constant
\* parameter C is not assigned a value"); the import refuses it.
EXTENDS Naturals
CONSTANT C
VARIABLE n
Init == n = 1
Next == n' = 3 - n
Inv == n \in 1..2
G == [y \in 1..2 |-> 10 * y]
StopFun == [x \in 0..2 |-> CASE x = 1 -> 10 [] x = 2 -> 20]
StopApp == [x \in 0..2 |-> G[x]]
StopSet == {1, 1 \div 0}
StopInt == 1 \div 0
StopChoose == CHOOSE w \in {1, 2} : w > 2
StopRec == [a |-> 1, b |-> 1 \div 0]
Fine == [x \in 0..2 |-> 10 * x]
====
