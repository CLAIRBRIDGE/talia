-------------------------------- MODULE OptRead --------------------------------
(* The checked unwrap of an Option(Int) value read by an integer operator.   *)
(* Pos reads last + 1 only when last is a number; Bad reads it in the first  *)
(* state, where last is NoVal, and TLC stops there.                           *)
EXTENDS Naturals
CONSTANT
  \* @talia none
  NoVal
VARIABLES
  \* @talia: Option(Int)
  last
Init == last = NoVal
Next == last' = IF last = NoVal THEN 0 ELSE (last + 1) % 3
Pos == last = NoVal \/ last + 1 > 0
Bad == last + 1 > 0
================================================================================
