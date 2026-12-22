---------------------------------- MODULE Tr1 ----------------------------------
(* Rule TR1: no annotation; TypeOK says that last is *)
(* a number of 0..N or the model value NoVal, and that slot maps 0..1 to such  *)
(* values. The import reads both as Option types with NoVal as None, and       *)
(* prints the types it chose.                                                   *)
EXTENDS Naturals
CONSTANTS NoVal, N
VARIABLES last, slot
TypeOK == /\ last \in (0..N) \cup {NoVal}
          /\ slot \in [0..1 -> {NoVal} \cup (0..N)]
Init == /\ last = NoVal
        /\ slot = [k \in 0..1 |-> NoVal]
Next == \E k \in 0..1 :
          /\ slot' = [slot EXCEPT ![k] = IF @ = NoVal THEN k + 1 ELSE NoVal]
          /\ last' = IF slot[k] = NoVal THEN k ELSE NoVal
Inv == last = NoVal \/ last + 1 > 0
Set == \A k \in 0..1 : slot[k] # NoVal => slot[k] = k + 1
Never == slot[1] = NoVal
\* last as a key of slot: read with a check (TLC stops at slot[NoVal]), and an
\* EXCEPT that TLC leaves as it is when last is NoVal.
KeyRead == last = NoVal \/ slot[last] = last + 1
KeyExcept == [slot EXCEPT ![last] = 7][0] # 8
BadKey == slot[last] = 1
================================================================================
