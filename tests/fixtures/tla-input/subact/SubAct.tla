------------------------------- MODULE SubAct -------------------------------
(* [A]_v as a conjunct of the next-state relation, as in                     *)
(* SpecifyingSystems/RealTime/MCRealTimeHourClock.tla:23-24. On the Tick     *)
(* path hr' is set before [Hour]_hr, which is then a test.                   *)
EXTENDS Naturals
VARIABLES now, hr
Init == now = 0 /\ hr = 1
Tick == now' = now + 1 /\ now < 3 /\ UNCHANGED hr
Hour == hr' = IF hr = 2 THEN 1 ELSE hr + 1
Next == /\ [Tick]_now
        /\ [Hour]_hr
Inv == hr \in 1..2 /\ now \in 0..3
Low == now < 3
=============================================================================
