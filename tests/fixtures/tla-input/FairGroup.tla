------------------------------ MODULE FairGroup ------------------------------
(* Fairness on a formula built from the actions of Next.                      *)
(* A(p) flips a[p] and is always enabled; B(p) sets b[p] once. Fair to the    *)
(* group A(p) \/ B(p) as a whole, a behavior may take A forever, so AllDone   *)
(* is violated; fair to each part (WF A /\ WF B) it would hold. SpecGuard is  *)
(* fair to B alone: AllDone holds.                                            *)
EXTENDS Naturals
Procs == {1, 2}
VARIABLES a, b
vars == <<a, b>>
Init == a = [p \in Procs |-> 0] /\ b = [p \in Procs |-> 0]
A(p) == a' = [a EXCEPT ![p] = 1 - @] /\ UNCHANGED b
B(p) == b[p] = 0 /\ b' = [b EXCEPT ![p] = 1] /\ UNCHANGED a
C(p, j) == IF j = 1 THEN A(p) ELSE B(p)
Next == \E p \in Procs : A(p) \/ B(p)
NextPairs == \E p, j \in Procs : C(p, j)
Progress == \E p \in Procs : A(p) \/ B(p)
SpecOr == Init /\ [][Next]_vars /\ WF_vars(\E p \in Procs : A(p) \/ B(p))
SpecEach == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(A(p) \/ B(p))
SpecStrong == Init /\ [][Next]_vars /\ \A p \in Procs : SF_vars(A(p) \/ B(p))
SpecNamed == Init /\ [][Next]_vars /\ WF_vars(Progress)
SpecGuard == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(b[p] = 0 /\ B(p))
SpecPairs ==
  Init /\ [][NextPairs]_vars /\ \A p \in Procs : WF_vars(\E j \in Procs : C(p, j))
AllDone == <>(\A p \in Procs : b[p] = 1)
=============================================================================
