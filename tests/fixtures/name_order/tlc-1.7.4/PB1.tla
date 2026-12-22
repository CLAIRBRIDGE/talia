---- MODULE PB1 ----
\* Probe PB1 (name order unit, 2026-11-17): can a first definition that writes
\* each compared name as a FIELD NAME force TLC 1.7.4's order of strings and
\* record fields (design B: Talia defines the order, the emitted text forces it)?
\* The definition lists each name AGAINST the order TLC would give without it.
\* Written predictions (one line each, printed by the ASSUMEs):
\*   B1 "zq"       (aq and zq both strings only; definition: zq first)
\*   B2 "x"        (a, x: identifiers of TLC.tla/Naturals; definition: x first)
\*   B3 "PrintT"   (Init is defined later in this root; definition: PrintT first)
\*   B4 [fa |-> 2, fb |-> 1]  (definition: fb before fa, so fb is compared first)
\*   B5 "TLC"      (limit: TLC is an EXTENDS name, met before the definition)
\*   B6 "7"        (a number token written between zz and aa ranks there: zz, 7, aa;
\*                  B6 picks from {"aa", "7"})
\*   B7 "zp"       (limit: the cfg value K = "zp" is met before the module)
\*   B8 "z w"      (strings that are not names keep the order of string literals)
\*   B9 "BOOLEAN"  (limit: one of the 19 names TLC knows at start)
EXTENDS Integers, TLC
TaliaNameOrder == <<[zq |-> TRUE], [x |-> TRUE], [PrintT |-> TRUE], [fb |-> TRUE],
  [aq |-> TRUE], [zz |-> TRUE], 7, [aa |-> TRUE], [zp |-> TRUE], [a |-> TRUE],
  [Init |-> TRUE], [fa |-> TRUE], "z w", "a b">>
CONSTANT K
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT(<<"B1", CHOOSE s \in {"aq", "zq"} : TRUE>>)
ASSUME PrintT(<<"B2", CHOOSE s \in {"a", "x"} : TRUE>>)
ASSUME PrintT(<<"B3", CHOOSE s \in {"Init", "PrintT"} : TRUE>>)
ASSUME PrintT(<<"B4", CHOOSE r \in {[fa |-> 1, fb |-> 2], [fa |-> 2, fb |-> 1]} : TRUE>>)
ASSUME PrintT(<<"B5", CHOOSE s \in {"aq", "TLC"} : TRUE>>)
ASSUME PrintT(<<"B6", CHOOSE s \in {"aa", "7"} : TRUE>>)
ASSUME PrintT(<<"B7", CHOOSE s \in {"aq", K} : TRUE>>)
ASSUME PrintT(<<"B8", CHOOSE s \in {"a b", "z w"} : TRUE>>)
ASSUME PrintT(<<"B9", CHOOSE s \in {"aq", "BOOLEAN"} : TRUE>>)
====
