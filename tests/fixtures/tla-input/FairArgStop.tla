------------------------------ MODULE FairArgStop ------------------------------
\* Fairness on Recv(p, Head(q[p])): the argument stops (Head of <<>>) where q[p]
\* is empty. TLC reads the argument only after Recv's test q[p] # <<>>, so it
\* does not stop: Drains holds. Talia evaluates the argument of a call first, in
\* every state where the step tries the group: the import refuses it.
\*
EXTENDS Naturals, Sequences
CONSTANTS Procs, Msgs
VARIABLE q
Init == q = [p \in Procs |-> <<>>]
Send(p, m) == Len(q[p]) < 1 /\ q' = [q EXCEPT ![p] = Append(@, m)]
Recv(p, m) == q[p] # <<>> /\ m = Head(q[p]) /\ q' = [q EXCEPT ![p] = Tail(@)]
Next == \E p \in Procs, m \in Msgs : Send(p, m) \/ Recv(p, m)
Spec == Init /\ [][Next]_q /\ \A p \in Procs : WF_q(Recv(p, Head(q[p])))
Drains == \A p \in Procs : q[p] # <<>> ~> q[p] = <<>>
=============================================================================
