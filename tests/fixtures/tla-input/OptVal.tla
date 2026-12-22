-------------------------------- MODULE OptVal --------------------------------
(* Option(T) from an annotation: last holds no                                *)
(* value (the model value NoVal) or the last value of n. Member tests NoVal   *)
(* against 0..2: TLC answers FALSE for an untyped model value.                *)
EXTENDS Naturals
CONSTANT
  \* @talia none
  NoVal
VARIABLES
  \* @talia: Option(Int)
  last,
  n
Init == n = 0 /\ last = NoVal
Next == n < 3 /\ n' = n + 1 /\ last' = n
Seen == last = NoVal \/ last \in 0..2
Fresh == (n = 0) = (last = NoVal)
Member == (last \in 0..2) = (n > 0)
Behind == n > 0 => last # n
Small == last # 2
================================================================================
