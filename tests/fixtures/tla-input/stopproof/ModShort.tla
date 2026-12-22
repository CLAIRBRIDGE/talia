---- MODULE ModShort ----
(* Modulo key rule, neighbour: DOMAIN slot is 0..N-2, so slot[s % N] can stop.     *)
EXTENDS Integers
CONSTANT N
VARIABLES slot, seq
Init == slot = [i \in 0 .. N - 2 |-> 0] /\ seq = 0
Next == seq < N + 1 /\ seq' = seq + 1 /\ UNCHANGED slot
Low == (CHOOSE s \in 0 .. seq : slot[s % N] < 2) >= 0
====
