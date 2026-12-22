-------------------------------- MODULE Stuck --------------------------------
(* A deadlock at n = 3. TLC checks deadlock by default, and so does Talia.    *)
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n < 3 /\ n' = n + 1
Small == n <= 3
==============================================================================
