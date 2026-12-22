---------------------------- MODULE TupDomAssume ----------------------------
(* The ASSUME form of MisraReachability's MCReachabilityTest.                   *)
EXTENDS Naturals
CONSTANT N
T == <<\A k \in 1..N : k > 0, \A k \in 1..N : k < 4>>
ASSUME \A i \in DOMAIN T : T[i]
=============================================================================
