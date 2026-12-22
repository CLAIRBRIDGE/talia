---- MODULE PCalCount ----
\* Census ACT10: a real PlusCal translation (pcal.trans of the judge's tla2tools
\* 1.7.4 jar wrote the part between BEGIN and END TRANSLATION): pc, ProcSet, self,
\* Terminating and the fairness of a fair process, judged by TLC.
EXTENDS Naturals
CONSTANT N

(* --algorithm PCalCount
variables total = 0;
fair process Worker \in 1..N
variables t = 0;
begin
  Read:
    t := total;
  Write:
    total := t + 1;
end process;
end algorithm; *)
\* BEGIN TRANSLATION
VARIABLES total, pc, t

vars == << total, pc, t >>

ProcSet == (1..N)

Init == (* Global variables *)
        /\ total = 0
        (* Process Worker *)
        /\ t = [self \in 1..N |-> 0]
        /\ pc = [self \in ProcSet |-> "Read"]

Read(self) == /\ pc[self] = "Read"
              /\ t' = [t EXCEPT ![self] = total]
              /\ pc' = [pc EXCEPT ![self] = "Write"]
              /\ total' = total

Write(self) == /\ pc[self] = "Write"
               /\ total' = t[self] + 1
               /\ pc' = [pc EXCEPT ![self] = "Done"]
               /\ t' = t

Worker(self) == Read(self) \/ Write(self)

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == (\E self \in 1..N: Worker(self))
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in 1..N : WF_vars(Worker(self))

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION

Inv == total <= N
AllDone == <>(total >= 1)
====
