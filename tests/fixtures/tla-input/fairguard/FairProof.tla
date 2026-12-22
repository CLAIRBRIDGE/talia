----------------------------- MODULE FairProof -----------------------------
(* Routes of the proof, one Spec each. Taken: A(i)                            *)
(* under a \E of Next over the set of the \A (Binder); C in a conjunction of  *)
(* one item (One). Refused: the \A over another set (Set); C as the first    *)
(* item of a conjunction of two (First); a binder of Next over a set that is *)
(* not shown non-empty (Empty: Next never takes A); B(i, j) where Next takes *)
(* only B(i, i) (Twice).                                                     *)
EXTENDS Naturals
VARIABLE x
S == 1..2
T == 1..1
None == {n \in S : n > 5}
Init == x = [i \in S |-> 0]
A(i) == x[i] < 2 /\ x' = [x EXCEPT ![i] = @ + 1]
B(i, j) == x[i] < j /\ x' = [x EXCEPT ![i] = @ + 1]
C == x[1] < 2 /\ x' = [x EXCEPT ![1] = @ + 1]
NextBinder == \E i \in S : A(i)
NextOne ==
  \/ /\ C
  \/ \E i \in S : A(i)
NextFirst == (C /\ x[2] > 0) \/ \E i \in S : A(i)
NextEmpty == \E i \in S, k \in None : A(i)
NextTwice == \E i \in S : B(i, i)
SpecBinder == Init /\ [][NextBinder]_x /\ \A i \in S : WF_x(A(i))
SpecSet == Init /\ [][NextBinder]_x /\ \A i \in T : WF_x(A(i))
SpecOne == Init /\ [][NextOne]_x /\ WF_x(C)
SpecFirst == Init /\ [][NextFirst]_x /\ WF_x(C)
SpecEmpty == Init /\ [][NextEmpty]_x /\ \A i \in S : WF_x(A(i))
SpecTwice == Init /\ [][NextTwice]_x /\ \A i \in S, j \in S : WF_x(B(i, j))
Live == <>(x[1] = 2)
=============================================================================
