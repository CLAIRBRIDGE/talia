---- MODULE ModKey ----
(* Modulo key rule: a key `s % N` is in `0..N-1`, so the CHOOSE conditions *)
(* below cannot stop at slot[s % N] (TLC's % with a positive divisor).   *)
EXTENDS Integers
CONSTANT N
VARIABLES slot, seq
Init == slot = [i \in 0 .. N - 1 |-> 0] /\ seq = 0
Next == /\ seq < N + 1
        /\ seq' = seq + 1
        /\ slot' = [slot EXCEPT ![seq % N] = @ + 1]
Low == (CHOOSE s \in 0 .. seq : slot[s % N] < 2) >= 0
First == (CHOOSE s \in 0 .. seq : slot[s % N] < 2) = 0
====
