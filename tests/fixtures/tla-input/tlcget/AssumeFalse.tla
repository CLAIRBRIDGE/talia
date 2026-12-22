---- MODULE AssumeFalse ----
\* The dropped conjunct leaves the rest of the ASSUME: N > 5 is false with the
\* cfg's N, in TLC and in Talia.
EXTENDS Naturals, TLC
CONSTANT N
ASSUME /\ TLCGet("config").worker = 1
       /\ N > 5
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % N
Small == x < N
====
