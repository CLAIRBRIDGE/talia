----------------------------- MODULE ReservedName -----------------------------
(* A TLA+ name that is a reserved word of Talia (review item L7): the import  *)
(* renames `unreachable` to `unreachable_`.                                   *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
unreachable == x > 5
Inv == ~unreachable
================================================================================
