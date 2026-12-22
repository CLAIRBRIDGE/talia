---- MODULE SetOutside ----
(* Set shape rule, neighbour: a record with sndr |-> 0, outside DOMAIN out: the   *)
(* read out[msg.sndr] can stop, and the \A over records is refused.       *)
EXTENDS Integers, FiniteSets
Nodes == 1 .. 2
VARIABLES box, out
Init == box = [n \in Nodes |-> {}] /\ out = [n \in Nodes |-> 0]
Next == \E m \in Nodes : /\ Cardinality(box[m]) < 1
                         /\ box' = [box EXCEPT ![m] = @ \cup {[sndr |-> 0, val |-> m]}]
                         /\ UNCHANGED out
Seen == \A n \in Nodes : \A msg \in box[n] : out[msg.sndr] >= 0
====
