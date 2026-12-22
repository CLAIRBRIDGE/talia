---- MODULE CfgUnreadConst ----
\* Census CON5 and CFG11: a model with no VARIABLE whose cfg
\* substitutes a CONSTANT that nothing reads by a value that stops. TLC 1.7.4
\* computes the value at the start, before the ASSUME, and stops.
EXTENDS Naturals
CONSTANT C
StopFun == [x \in 0..2 |-> CASE x = 1 -> 10 [] x = 2 -> 20]
ASSUME 1 + 1 = 2
====
