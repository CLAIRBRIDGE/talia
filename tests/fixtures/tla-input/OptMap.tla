-------------------------------- MODULE OptMap --------------------------------
(* Option values inside a function and the checked read of an Option value as *)
(* a set, a function and a record. slot[k] holds no value (NoVal) or k + 1;    *)
(* seen holds no value or the keys that were set; r holds no value until the  *)
(* first Set (so it adds no state). g stays NoVal. The Stop cfgs read seen, g  *)
(* and r in the first state, where TLC stops.                                   *)
EXTENDS Naturals
CONSTANT
  \* @talia none
  NoVal
VARIABLES
  \* @talia: Map(Int, Option(Int))
  slot,
  \* @talia: Option(Set(Int))
  seen,
  \* @talia: Option(Map(Int, Int))
  g,
  \* @talia: Option([a: Int])
  r
Init == /\ slot = [k \in 0..1 |-> NoVal]
        /\ seen = NoVal
        /\ g = NoVal
        /\ r = NoVal
Set(k) == /\ slot[k] = NoVal
          /\ slot' = [slot EXCEPT ![k] = k + 1]
          /\ seen' = IF seen = NoVal THEN {k} ELSE seen \cup {k}
          /\ r' = [a |-> 1]
          /\ UNCHANGED g
Unset(k) == /\ slot[k] # NoVal
            /\ slot' = [slot EXCEPT ![k] = NoVal]
            /\ UNCHANGED <<seen, g, r>>
Next == \E k \in 0..1 : Set(k) \/ Unset(k)
Ok == \A k \in 0..1 : slot[k] = NoVal \/ slot[k] > 0
Grows == \A k \in 0..1 : slot[k] = NoVal \/ slot[k] - 1 = k
InSeen == seen = NoVal \/ 0 \in seen \/ 1 \in seen
Small == seen = NoVal \/ ~(1 \in seen)
BadSet == 0 \in seen
BadFn == g[0] = 0
BadRec == r.a = 0
================================================================================
