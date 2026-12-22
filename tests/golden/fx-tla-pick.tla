---------------- MODULE Model ----------------
EXTENDS Integers, TLC

VARIABLES
\* @type: Int;
v_value
\* @type: <<Int>>;
vars == <<v_value>>

\* tests/fixtures/repeated-work/pick.tal:1:1
\* @type: Int;
def_selected ==
  (LET local_generated_9 == {local_generated_6 \in {7, 2, 5, 1, 3} : (local_generated_6 > 1)}
  IN (IF (local_generated_9 # {})
    THEN (CHOOSE local_generated_6 \in local_generated_9: TRUE)
    ELSE Assert(FALSE,
    "Talia tests/fixtures/repeated-work/pick.tal:1:18: pick has no element to choose (empty set)")))

\* tests/fixtures/repeated-work/pick.tal:3:1
\* @type: Bool;
Init == ((v_value = def_selected))

\* tests/fixtures/repeated-work/pick.tal:4:1
\* @type: Bool;
Next == ((UNCHANGED v_value))

\* tests/fixtures/repeated-work/pick.tal:5:1
\* @type: Bool;
def_first == (v_value = 2)

\* tests/fixtures/repeated-work/pick.tal:6:1
\* @type: Bool;
spec_main == ((Init /\ ([][Next]_vars)))

\* @type: Bool;
TaliaTypeOK == TRUE

=================================================
