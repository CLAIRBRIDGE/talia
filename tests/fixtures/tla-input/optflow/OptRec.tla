---- MODULE OptRec ----
(* A record with an Option field tested against a set of records [f: T]   *)
(* The import tests each part of the value.                               *)
EXTENDS Integers
CONSTANT NULL
VARIABLE buf
Init == buf = [val |-> NULL, n |-> 0]
Next == buf.n < 2 /\ \E v \in {1, -1} : buf' = [buf EXCEPT !.val = v, !.n = @ + 1]
RecOK == buf \in [val : Int \cup {NULL}, n : Nat]
RecNat == buf \in [val : Nat \cup {NULL}, n : Nat]
RecNull == buf \in [val : Nat, n : Nat]
====
