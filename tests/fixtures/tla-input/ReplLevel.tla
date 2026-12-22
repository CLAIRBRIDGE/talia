---- MODULE ReplLevel ----
\* A cfg substitution that TLC 1.7.4 refuses: a CONSTANT replaced by a definition
\* that reads a variable (ReplLevelVar.cfg) or whose value stops (ReplLevelStop.cfg;
\* TLC evaluates it at start-up), and a chain A <- B, B <- Ok (ReplLevelChain.cfg).
\* ReplLevel.cfg is the control: a constant-level target, judged by TLC.
EXTENDS Naturals
CONSTANT C
VARIABLE x
Init == x = 0
Next == x' = 1 - x
ByVar == x + 1
ByCase == CASE 1 = 2 -> 3
Ok == 2
A == 1
B == 2
Inv == x + C >= 0 /\ A >= 0
====
