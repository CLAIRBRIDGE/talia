------------------------------- MODULE EmptyStep -------------------------------
(* A step over a constant set that the cfg makes empty:                       *)
(* TLC never takes it; the import writes a guard and prints a warning.        *)
EXTENDS Naturals
CONSTANTS Clients, Servers, N
VARIABLE x
Init == x = 0
Next == \/ \E c \in Clients : x' = c
        \/ \E s \in Servers : x < 2 /\ x' = x + 1
        \/ \E i \in 1..N : x < 2 /\ x' = x + 2
Inv == x <= 3
================================================================================
