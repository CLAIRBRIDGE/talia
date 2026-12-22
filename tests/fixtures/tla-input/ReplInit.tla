---- MODULE ReplInit ----
\* Init read as a set of states: the cfg replaces Keep by MCKeep, which tests y > 2
\* after the write of x that stops (TLC computes the CASE first).
EXTENDS Naturals
VARIABLES x, y
Keep == y = 0
MCKeep == y = 0 /\ y > 2
Init == \/ x = 0 /\ y = 0
        \/ x = (CASE 1 # 1 -> 0) /\ Keep
Next == UNCHANGED <<x, y>>
Small == x < 2
====
