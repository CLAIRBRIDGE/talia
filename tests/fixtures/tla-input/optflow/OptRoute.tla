---- MODULE OptRoute ----
(* Routes into a SUBSET value for an Option value whose payload is a set  *)
(* TLC stops on the model value in a SUBSET                               *)
(* value; the import admits a closed list of forms (emit/opt_subset.rs)   *)
(* and refuses the rest.                                                  *)
EXTENDS Integers
CONSTANT NoSet
VARIABLES q, f, v
Fam == [i \in 1..2 |-> SUBSET {1, i}]
R == [g |-> SUBSET {1}]
Sub(i) == SUBSET {i}
Sets == SUBSET {1, 2}
OptSets == (SUBSET {1, 2}) \cup {NoSet}
Init == q = NoSet /\ f = [d \in {0} |-> NoSet] /\ v = SUBSET {1}
Next == UNCHANGED <<q, f, v>>
InFam == q \in Fam[1]
InRg == q \in R.g
InIf == q \in IF q = NoSet THEN SUBSET {1} ELSE {}
InCase == q \in CASE q = NoSet -> SUBSET {1} [] OTHER -> {}
InCall == q \in Sub(1)
InDef == q \in Sets
InBound == \A S \in {SUBSET {1}} : q \in S
InLet == LET T == SUBSET {1} IN q \in T
InLit == q \in {NoSet}
InLitMix == q \in {NoSet, {1}}
InFnCup == f \in [{0} -> (SUBSET {1, 2}) \cup {NoSet}]
InDefCup == q \in OptSets
InVar == q \in v
InSetMap == q \in {SUBSET {i} : i \in 1..2}
InFilter == q \in {t \in SUBSET {1} : TRUE}
InUnionSub == q \in UNION {SUBSET {1}}
InSubseteq == {q} \subseteq SUBSET {1}
====
