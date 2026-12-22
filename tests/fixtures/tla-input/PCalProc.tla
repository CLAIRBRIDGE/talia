---- MODULE PCalProc ----
\* Census ACT11: a PlusCal procedure with its stack, a real translation (pcal.trans
\* of the judge's tla2tools 1.7.4 jar).
\*
EXTENDS Naturals, Sequences
CONSTANT N

(* --algorithm PCalProc
variables total = 0;
procedure Bump(by)
begin
  Add:
    total := total + by;
    return;
end procedure;
process Worker \in 1..N
begin
  Call:
    call Bump(1);
end process;
end algorithm; *)
\* BEGIN TRANSLATION
CONSTANT defaultInitValue
VARIABLES total, pc, stack, by

vars == << total, pc, stack, by >>

ProcSet == (1..N)

Init == (* Global variables *)
        /\ total = 0
        (* Procedure Bump *)
        /\ by = [ self \in ProcSet |-> defaultInitValue]
        /\ stack = [self \in ProcSet |-> << >>]
        /\ pc = [self \in ProcSet |-> "Call"]

Add(self) == /\ pc[self] = "Add"
             /\ total' = total + by[self]
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ by' = [by EXCEPT ![self] = Head(stack[self]).by]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]

Bump(self) == Add(self)

Call(self) == /\ pc[self] = "Call"
              /\ /\ by' = [by EXCEPT ![self] = 1]
                 /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Bump",
                                                          pc        |->  "Done",
                                                          by        |->  by[self] ] >>
                                                      \o stack[self]]
              /\ pc' = [pc EXCEPT ![self] = "Add"]
              /\ total' = total

Worker(self) == Call(self)

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == (\E self \in ProcSet: Bump(self))
           \/ (\E self \in 1..N: Worker(self))
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION

Inv == total <= N
====
