------------------------------ MODULE EnumShare --------------------------------
(* Two cfg sets that share model values (Quorum holds sets of acceptors): one  *)
(* enum for both.                                                              *)
CONSTANTS Acceptor, Quorum
VARIABLE voted
Init == voted = {}
Next == \E a \in Acceptor : a \notin voted /\ voted' = voted \cup {a}
Chosen == \E q \in Quorum : q \subseteq voted
NotChosen == ~Chosen
Inv == voted \subseteq Acceptor
================================================================================
