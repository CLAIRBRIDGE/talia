---- MODULE AssumeMode ----
\* TLCGet("config").mode = "bfs" as an ASSUME conjunct:
\* native's search is breadth-first, so the conjunct holds. TLC 1.7.4 does not
\* know TLCGet("config"); the pinned 1.8 build judges the import.
EXTENDS Naturals, TLC
CONSTANT N
ASSUME TLCGet("config").mode = "bfs"
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % N
Small == x < N
Tiny == x < 2
====
