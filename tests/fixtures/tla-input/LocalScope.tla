------------------------------ MODULE LocalScope ------------------------------
(* The spec defines its own Min and Double; LocalLib and LocalInst reach      *)
(* LocalHelp's Min and their own Double only as LOCAL names (YoYo, Huang).    *)
EXTENDS Naturals, LocalLib
INSTANCE LocalInst
VARIABLE x
Min(S) == CHOOSE m \in S : \A y \in S : m <= y
Double == 7
Init == x = 0
Next == x < Quad(2) /\ x' = x + Min({1, 2})
Inv == x <= Quad(2) /\ Double = 7 /\ Triple(1) = 3 /\ Least(4, 3) = 3
=============================================================================
