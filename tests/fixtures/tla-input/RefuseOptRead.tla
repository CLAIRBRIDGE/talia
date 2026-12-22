----------------------------- MODULE RefuseOptRead -----------------------------
(* A set of Option values read as a set of integers: no unwrap is written.   *)
EXTENDS Naturals
CONSTANT
  \* @talia none
  NoVal
VARIABLES
  \* @talia: Option(Int)
  last
Init == last = NoVal
Next == last' = 1
Pos == {last} \subseteq 0..5
================================================================================
