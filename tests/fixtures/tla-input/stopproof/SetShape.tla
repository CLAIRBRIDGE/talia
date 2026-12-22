---- MODULE SetShape ----
(* Set shape rule: every record in box[m] has sndr in Nodes (each write          *)
(* adds [sndr |-> n, ...] with n bound in Nodes), so out[msg.sndr] in the *)
(* \A over records cannot stop.                                           *)
EXTENDS Integers, FiniteSets
Nodes == 1 .. 2
VARIABLES box, out
Msg(n, v) == [sndr |-> n, val |-> v]
Init == box = [n \in Nodes |-> {}] /\ out = [n \in Nodes |-> 0]
Send(n, m) == /\ Cardinality(box[m]) < 2
              /\ out[n] < 2
              /\ box' = [box EXCEPT ![m] = @ \cup {Msg(n, n + m)}]
              /\ out' = [out EXCEPT ![n] = @ + 1]
Next == \E n, m \in Nodes : Send(n, m)
Seen == \A n \in Nodes : \A msg \in box[n] : out[msg.sndr] > 0
Small == \A n \in Nodes : \A msg \in box[n] : out[msg.sndr] < 2
====
