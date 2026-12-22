---------------------------- MODULE ConstAssumeFalse ---------------------------
(* The second ASSUME is false: TLC stops at it (exit 10), and so does the     *)
(* import; the judge compares the line of the false ASSUME.                   *)
EXTENDS Naturals
ASSUME 1 + 1 = 2
ASSUME 2 > 3
ASSUME 4 > 5
================================================================================
