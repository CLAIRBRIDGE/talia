---------------- MODULE Model ----------------
EXTENDS Integers, TLC

CONSTANTS
\* @type: Int;
v_arbitrary
VARIABLES
\* @type: Int -> Bool;
v_fixed,
\* @type: Int -> Bool;
v_loose
\* @type: <<Int -> Bool, Int -> Bool>>;
vars == <<v_fixed, v_loose>>

\* tests/fixtures/fixed-keys.tal:2:1
\* @type: Set(Int);
def_nodes == (0 .. 2)

TaliaConstant_0 == [local_generated_11 \in def_nodes |-> FALSE]

TaliaConstant_1 ==
  (LET local_generated_20 == (def_nodes \ {0})
  IN (IF (local_generated_20 # {})
    THEN local_generated_20
    ELSE Assert(FALSE,
    "Talia tests/fixtures/fixed-keys.tal:15:22: choose has no candidates (empty choice)")))

\* tests/fixtures/fixed-keys.tal:5:1
\* @type: Bool;
Init ==
  ((v_fixed = TaliaConstant_0) /\
  Assert(((DOMAIN v_fixed) = def_nodes),
  "Talia tests/fixtures/fixed-keys.tal:6:3: fixed does not have its declared fixed key set") /\
  (v_loose = TaliaConstant_0))

\* tests/fixtures/fixed-keys.tal:9:1
\* @type: (Int) => Bool;
action_flip(local_generated_12) ==
  (((v_fixed' = [v_fixed EXCEPT ![local_generated_12] = (~(v_fixed)[local_generated_12])])) /\
  ((v_loose' =
  ((local_generated_12 :> (~(IF Assert((local_generated_12 \in (DOMAIN v_loose)),
    "Talia tests/fixtures/fixed-keys.tal:12:20: map lookup key is absent")
    THEN (v_loose)[local_generated_12]
    ELSE FALSE))) @@
  v_loose))))

\* tests/fixtures/fixed-keys.tal:15:1
\* @type: Bool;
Next == (\E local_generated_13 \in TaliaConstant_1: action_flip(local_generated_13))

\* tests/fixtures/fixed-keys.tal:16:1
\* @type: Bool;
def_checked ==
  (LET local_generated_21 == (IF Assert((v_arbitrary \in (DOMAIN v_fixed)),
    "Talia tests/fixtures/fixed-keys.tal:16:21: map lookup key is absent")
    THEN (v_fixed)[v_arbitrary]
    ELSE FALSE)
  local_generated_22 == (IF Assert((v_arbitrary \in (DOMAIN v_loose)),
    "Talia tests/fixtures/fixed-keys.tal:16:41: map lookup key is absent")
    THEN (v_loose)[v_arbitrary]
    ELSE FALSE)
  IN ((local_generated_21 /\ local_generated_22) \/
  ((~local_generated_21) /\ (~local_generated_22))))

\* tests/fixtures/fixed-keys.tal:18:1
\* @type: Bool;
spec_main == ((Init /\ ([][Next]_vars)))

\* @type: Bool;
TaliaTypeOK == TRUE

=================================================
