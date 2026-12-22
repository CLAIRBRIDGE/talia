------------------------------- MODULE ParamDom -------------------------------
(* Key rule (g) of the domain proof: Sum reads f[k],                           *)
(* f and the set of k are its parameters. Every call passes a function whose   *)
(* DOMAIN is 1..2 and a set within 1..2 (Pairs, SUBSET (1..2), S \ {k}), so    *)
(* the reads under \E S, T (two bound names) are proved.                       *)
EXTENDS Naturals
CONSTANT N
VARIABLE x
RECURSIVE Sum(_, _)
Sum(f, S) == IF S = {} THEN 0
                       ELSE LET k == CHOOSE k \in S : TRUE
                            IN  f[k] + Sum(f, S \ {k})
Pairs == {B \in [1..2 -> 0..N] : Sum(B, 1..2) = N}
Rep(B, S, T) == S \cap T = {} /\ Sum(B, S) = Sum(B, T)
Init == x = 0
Next == x' = 1 - x
Bal == \A B \in Pairs : \E S, T \in SUBSET (1..2) : S # {} /\ Rep(B, S, T)
\* Both reads x: TLC stops with "The invariant of Both is equal to FALSE" on an
\* invariant that reads no variable and is false.
Both == x = 1 \/ \A B \in Pairs : \E S, T \in SUBSET (1..2) : S # {} /\ T # {} /\ Rep(B, S, T)
\* A set outside 1..2: TLC stops at B[3]. Named only by ParamDomStop.cfg; the
\* proof then fails for every read of Sum.
Wide == \A B \in Pairs : \E S, T \in SUBSET (1..3) : Rep(B, S, T)
================================================================================
