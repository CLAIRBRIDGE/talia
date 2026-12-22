---------------- MODULE Model ----------------
EXTENDS Integers, TLC

VARIABLES
\* @type: Int -> Int;
v_table,
\* @type: Bool;
v_flag
TaliaConstant_0 == (1 :> 7 @@ 2 :> 8)

\* @type: <<Int -> Int, Bool>>;
vars == <<v_table, v_flag>>

\* tests/fixtures/repeated-work/type-ok.tal:3:1
\* @type: Bool;
Init == ((v_table = TaliaConstant_0) /\ (v_flag = FALSE))

\* tests/fixtures/repeated-work/type-ok.tal:5:1
\* @type: Bool;
Next == ((UNCHANGED v_table) /\ (v_flag' = (~v_flag)))

\* tests/fixtures/repeated-work/type-ok.tal:6:1
\* @type: Bool;
def_okay ==
  ((IF Assert((1 \in (DOMAIN v_table)),
    "Talia tests/fixtures/repeated-work/type-ok.tal:6:18: map lookup key is absent")
    THEN (v_table)[1]
    ELSE 0) =
  7)

\* tests/fixtures/repeated-work/type-ok.tal:7:1
\* @type: Bool;
spec_main == ((Init /\ ([][Next]_vars)))

\* @type: Bool;
TaliaTypeOK == TRUE

=================================================
