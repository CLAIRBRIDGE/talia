---- MODULE OptSub ----
(* An Option value against sets built with SUBSET.                        *)
(* TLC stops on the model value in SUBSET (SubsetValue.member);  *)
(* with a set literal of the model value in a \cup, TLC tests the literal *)
(* first (Tool.eval OPCODE_cup reduces with SetEnumValue.cup).            *)
EXTENDS Integers
CONSTANT NoSet
VARIABLES q, f
Init == q = NoSet /\ f = [d \in {0} |-> NoSet]
Next == q' \in {{1}, {2}} /\ f' = [f EXCEPT ![0] = q']
SubNat == q \in SUBSET Nat
SubFin == q \in SUBSET {1, 2}
SubNot == q \notin SUBSET Int
SubFn == f \in [{0} -> SUBSET Nat]
SubCup == q \in (SUBSET Nat) \cup {NoSet}
SubCupFin == q \in {NoSet} \cup SUBSET {1, 2}
SubCupOne == q \in (SUBSET {1}) \cup {NoSet}
SubTwo == q \in (SUBSET {1}) \cup (SUBSET {2})
====
