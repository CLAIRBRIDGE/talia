---- MODULE IonR2 ----
\* Fixture (intern.rs replay): TLC 1.7.4's order of records. The
\* field name fa is first written before fb, fb before fc (IonR2: fb is written first, in Pre).
\* Rule read from the source (RecordValue.compareTo, relayed): fields sorted by
\* the intern order of their names; fewer fields first; then position by
\* position the name, then the value (interleaved).
\* Written predictions:
\*   R1 (fb before fa): <<"R1", <<[fa |-> 1], [fb |-> 1, fa |-> 2], [fb |-> 2, fa |-> 1]>>,
\*        [fb |-> 1, fa |-> 2]>>
\*   R4 (fields sorted fb, fa and fa, fc; position 1: fb before fa):
\*      <<"R4", <<[fb |-> 0, fa |-> 2], [fa |-> 1, fc |-> 0]>>>>
\*   RS string field values, "v2" written before "v1":
\*      <<"RS", <<[fa |-> "v2"], [fa |-> "v1"]>>>>
EXTENDS TLC, Sequences
Pre == [fb |-> 0]
R1 == {[fa |-> 1, fb |-> 2], [fb |-> 1, fa |-> 2], [fa |-> 1]}
R3 == [fc |-> 0]
V2 == "v2"
V1 == "v1"
RECURSIVE Ord(_)
Ord(S) == IF S = {} THEN <<>>
          ELSE LET x == CHOOSE y \in S : TRUE IN <<x>> \o Ord(S \ {x})
ASSUME PrintT(<<"R1", Ord(R1), CHOOSE r \in R1 : DOMAIN r = {"fa", "fb"}>>)
ASSUME PrintT(<<"R4", Ord({[fa |-> 2, fb |-> 0], [fa |-> 1, fc |-> 0]})>>)
ASSUME PrintT(<<"RS", Ord({[fa |-> V1], [fa |-> V2]})>>)
====
