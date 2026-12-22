---------------- MODULE Model ----------------
EXTENDS Integers, TLC

CONSTANTS
\* @type: Str;
v_p
VARIABLES
\* @type: { zq: Int, aq: Int };
v_r,
\* @type: Ping({ n: Int }) | Pong({ n: Int });
v_m,
\* @type: Str;
v_w
\* @type: <<{ zq: Int, aq: Int }, Ping({ n: Int }) | Pong({ n: Int }), Str>>;
vars == <<v_r, v_m, v_w>>

\* tests/fixtures/name_order/no_order.tal:10:1
\* @type: Set(Str);
def_words == {"aq", "spec_main", "IF"}

\* tests/fixtures/name_order/no_order.tal:11:1
\* @type: Set(Int);
def_numbers == {3, 1, 2}

\* tests/fixtures/name_order/no_order.tal:16:1
\* @type: Bool;
Init == ((v_r = [zq |-> 1, aq |-> 2]) /\ (v_m = [tag |-> "Ping", n |-> 1]) /\ (v_w = v_p))

\* tests/fixtures/name_order/no_order.tal:21:1
\* @type: Bool;
Next == ((UNCHANGED v_r) /\ (UNCHANGED v_m) /\ (v_w' = v_w))

\* tests/fixtures/name_order/no_order.tal:22:1
\* @type: Bool;
def_smallest ==
  ((IF (def_numbers # {})
    THEN (CHOOSE local_generated_15 \in def_numbers: TRUE)
    ELSE Assert(FALSE,
    "Talia tests/fixtures/name_order/no_order.tal:22:22: pick has no element to choose (empty set)")) =
  1)

\* tests/fixtures/name_order/no_order.tal:23:1
\* @type: Bool;
def_words_held == ((v_w \in def_words) \/ (v_w = v_p))

\* tests/fixtures/name_order/no_order.tal:27:1
\* @type: Bool;
spec_main == ((Init /\ ([][Next]_vars)))

\* @type: Bool;
TaliaTypeOK == TRUE

=================================================
