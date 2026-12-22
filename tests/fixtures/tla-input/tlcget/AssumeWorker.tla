---- MODULE AssumeWorker ----
\* TLCGet("config").worker = 1 as an ASSUME conjunct: Talia's result does not
\* depend on the worker count; the judge runs TLC with one worker.
EXTENDS Naturals, TLC
CONSTANT N
ASSUME /\ TLCGet("config").mode = "bfs"
       /\ TLCGet("config").worker = 1
       /\ N > 2
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % N
Small == x < N
Tiny == x < 2
====
