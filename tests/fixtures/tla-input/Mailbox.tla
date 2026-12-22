------------------------------- MODULE Mailbox -------------------------------
(* Records: a set of records, a record EXCEPT with @, a record set as a type, *)
(* \E over a state set, and UNCHANGED.                                        *)
EXTENDS Naturals, FiniteSets
CONSTANT Max
VARIABLES msgs, box
Init == msgs = {} /\ box = [count |-> 0, last |-> 0]
Send(n) == /\ msgs' = msgs \cup {[val |-> n, seen |-> FALSE]}
           /\ UNCHANGED box
Receive == /\ box.count < 2
           /\ \E m \in msgs :
                /\ ~m.seen
                /\ msgs' = (msgs \ {m}) \cup {[m EXCEPT !.seen = TRUE]}
                /\ box' = [box EXCEPT !.count = @ + 1, !.last = m.val]
Next == (\E n \in 1..Max : Send(n)) \/ Receive
TypeOK == /\ msgs \subseteq [val : 1..Max, seen : BOOLEAN]
          /\ box \in [count : Nat, last : 0..Max]
Bounded == box.count <= Cardinality(msgs)
==============================================================================
