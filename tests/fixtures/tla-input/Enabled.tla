------------------------------- MODULE Enabled -------------------------------
(* ENABLED of the step, of an action with an argument, and in a guard. Each  *)
(* later x' in an action is a test on the value that x' was given.          *)
EXTENDS Naturals
CONSTANT N
VARIABLES x, done
Init == x = [i \in 1..N |-> 0] /\ done = FALSE
Bump(i) == /\ x[i] < 2
           /\ x' = [x EXCEPT ![i] = x[i] + 1]
           /\ x'[i] # 2 \/ i = 1
           /\ UNCHANGED done
BumpSome == \E i \in 1..N : Bump(i)
Finish == /\ ~ENABLED BumpSome
           /\ ~done
           /\ done' = TRUE
           /\ UNCHANGED x
Next == BumpSome \/ Finish
CanBump(i) == ENABLED Bump(i)
SomeMove == ENABLED Next
TwoWhenStuck == (\A i \in 1..N : ~CanBump(i)) => x[1] = 2
NotStuck == SomeMove
==============================================================================
