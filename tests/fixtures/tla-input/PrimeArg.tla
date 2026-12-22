------------------------------- MODULE PrimeArg -------------------------------
(* An operator applied to x' (census X:prime-through-param) is expanded in   *)
(* place; Print and PrintT keep their value; a theorem name in an ASSUME.    *)
EXTENDS Naturals, TLC
VARIABLES x, y
Step(old, new) == new = old + 1
Copy(a, b) == b = a
Init == x = 0 /\ y = 0
Next == /\ x < 3
        /\ Step(x, x')
        /\ Copy(x', y')
Inv == y = x
Logged == PrintT(<<"x", x>>) /\ Print(x, x <= 3)
Small == x < 3
THEOREM Bound == \A n \in 0..3 : n + 1 <= 4
ASSUME Bound
================================================================================
