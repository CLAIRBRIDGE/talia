---------------- MODULE Model ----------------
EXTENDS Integers, TLC

VARIABLES
\* @type: Int;
v_n
TaliaConstant_0 ==
  (IF Assert((0 > 0),
    "Talia tests/fixtures/repeated-work/parameterized-guard.tal:6:9: division requires a positive divisor")
    THEN (1 \div 0)
    ELSE 0)

TaliaConstant_1 ==
  (IF Assert((0 > 0),
    "Talia tests/fixtures/repeated-work/parameterized-guard.tal:5:42: division requires a positive divisor")
    THEN (1 \div 0)
    ELSE 0)

\* @type: <<Int>>;
vars == <<v_n>>

\* tests/fixtures/repeated-work/parameterized-guard.tal:2:1
\* @type: Bool;
Init == ((v_n = 0))

\* tests/fixtures/repeated-work/parameterized-guard.tal:3:1
\* @type: (Int, Int) => Bool;
action_tail(local_generated_10, local_generated_11) ==
  (IF (v_n < local_generated_10) THEN ((UNCHANGED v_n)) ELSE FALSE)

\* tests/fixtures/repeated-work/parameterized-guard.tal:5:1
\* @type: (Int) => Bool;
action_shared(local_generated_12) ==
  (action_tail(local_generated_12, TaliaConstant_1) \/
  action_tail(local_generated_12, TaliaConstant_0))

\* tests/fixtures/repeated-work/parameterized-guard.tal:7:1
\* @type: Bool;
Next == ((UNCHANGED v_n))

\* tests/fixtures/repeated-work/parameterized-guard.tal:5:1
\* @type: (Int) => Bool;
TaliaEnabled_shared(local_generated_13) ==
  (LET local_generated_20 == (v_n < local_generated_13)
  IN (local_generated_20 \/ local_generated_20))

\* tests/fixtures/repeated-work/parameterized-guard.tal:8:1
\* @type: Bool;
def_guard ==
  (LET local_generated_21 == (v_n < 1)
  local_generated_22 == (v_n < 0)
  IN ((local_generated_21 \/ local_generated_21) /\ (~(local_generated_22 \/ local_generated_22))))

\* tests/fixtures/repeated-work/parameterized-guard.tal:9:1
\* @type: Bool;
spec_main == ((Init /\ ([][Next]_vars)))

\* tests/fixtures/repeated-work/parameterized-guard.tal:3:1
\* @type: (Int, Int) => Bool;
TaliaEnabled_tail(local_generated_14, local_generated_15) == (v_n < local_generated_14)

\* tests/fixtures/repeated-work/parameterized-guard.tal:7:1
TaliaEnabled_step == TRUE

\* @type: Bool;
TaliaTypeOK == TRUE

=================================================
