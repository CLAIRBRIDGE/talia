---- MODULE SetFact ----
(* Set shape rule with a guard fact: the writes give box a set shape              *)
(* whose sndr field is unknown (Send is called with constants), and the    *)
(* TypeOK conjunct before the \A gives sndr \in Nodes; both are combined, *)
(* so out[m.sndr] cannot stop.                                             *)
EXTENDS Integers
Nodes == 1 .. 2
VARIABLES box, out
Mk(v, i) == [val |-> v, sndr |-> i]
TypeOK == /\ box \in SUBSET [val : 0 .. 3, sndr : Nodes]
          /\ out \in [Nodes -> 0 .. 3]
Init == box = {} /\ out = [n \in Nodes |-> 0]
Send(i) == /\ out[i] < 2
           /\ box' = box \cup {Mk(out[i], i)}
           /\ out' = [out EXCEPT ![i] = @ + 1]
Next == Send(1) \/ Send(2)
Seen == TypeOK /\ \A m \in box : out[m.sndr] > 0
Two == TypeOK /\ \A m \in box : out[m.sndr] > 1
====
