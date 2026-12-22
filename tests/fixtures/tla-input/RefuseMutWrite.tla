---- MODULE RefuseMutWrite ----
\* A write that can stop, followed by a condition that can disable the path (rule
\* e, the write rule; the mutation test of the importer's proof rules). TLC
\* computes x' first and stops at the CASE; native tests the condition first and
\* holds with 2 states. Refused at the write.
\* NextOr: a \/ of two conditions disables the path when each part can.
\* NextDef: a named definition that is a condition can disable the path.
EXTENDS Naturals
VARIABLES x, y
Cond == x > 5
Init == x = 0 /\ y = 0
NextOr == \/ x' = 1 - x /\ y' = y
          \/ x' = (CASE x # x -> 0) /\ (x > 5 \/ x > 6) /\ y' = y
NextDef == \/ x' = 1 - x /\ y' = y
           \/ x' = (CASE x # x -> 0) /\ Cond /\ y' = y
Small == x < 2
====
