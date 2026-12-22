--------------------------- MODULE SeqFirstRefuse ---------------------------
(* Refused: the read before the test, the test >= 0, the read in               *)
(* the ELSE branch, a test inside \/; for each spelling a near test that      *)
(* lets <<>> through (Gt, Neq, Lt, Le, Tuple). TLC stops on <<>> in each.     *)
EXTENDS Integers, Sequences
VARIABLE x
Paths == {<<>>, <<1>>, <<2, 1>>}
Init == x \in {1, 2}
Next == x' = 3 - x
InvLate == \E p \in Paths : p[1] = x /\ Len(p) > 0
InvZero == \E p \in Paths : Len(p) >= 0 /\ p[1] = x
InvElse == \E p \in Paths : IF Len(p) > 0 THEN p[1] = x ELSE p[1] = 0
InvOr == \E p \in Paths : (Len(p) > 0 \/ x = 1) /\ p[1] = x
InvGt == \E p \in Paths : Len(p) > -1 /\ p[1] = x
InvNeq == \E p \in Paths : Len(p) # 1 /\ p[1] = x
InvLt == \E p \in Paths : -1 < Len(p) /\ p[1] = x
InvLe == \E p \in Paths : 0 <= Len(p) /\ p[1] = x
InvTuple == \E p \in Paths : p # <<1>> /\ p[Len(p)] = x
=============================================================================
