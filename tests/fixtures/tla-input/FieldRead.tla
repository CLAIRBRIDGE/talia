------------------------------ MODULE FieldRead ------------------------------
(* A read of a field that some records do not have. Written *)
(* reads val only on a write request; Valued reads it on each request, and   *)
(* TLC stops at the first read request. Next flips val with EXCEPT, which    *)
(* leaves a read request as it is in TLC: 6 states, not 8.                   *)
EXTENDS Naturals
VARIABLE req
Init == req \in [op : {"Rd"}, adr : 1..2] \cup [op : {"Wr"}, adr : 1..2, val : 0..1]
Next == req' = [req EXCEPT !.val = 1 - @]
Written == req.op = "Wr" => req.val \in 0..1
Valued == req.val \in 0..1
================================================================================
