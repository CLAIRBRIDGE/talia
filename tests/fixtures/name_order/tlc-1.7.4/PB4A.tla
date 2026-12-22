---- MODULE PB4A ----
\* Probe PB4A (name order unit, 2026-11-17): where does TLC 1.7.4 rank strings
\* equal to keywords, operator symbols and other non-field tokens, with NO
\* forcing definition? The set is printed in TLC's normalized order.
\* Written prediction (computed before the run by the rule:
\* the 19 start names; the root's tokens; then Integers, TLC, Naturals,
\* Sequences, FiniteSets (assumed parse order) token by token; then SF_, WF_,
\* LAMBDA; then strings in text order).
EXTENDS Integers, TLC
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"/", "*", "NEW", "IF", "LET", "+", "\\in", "WF_x", "SF_", "LAMBDA", "CASE", "^", "<", "%", "\\div", "..", "_", "@", "THEN", "ELSE", "CONSTANTS", "<=", "\\leq", "=<", "zz", "aa", "", "a b", "007", "7", "-", "|->", "==", "<<", "TRUE", "BOOLEAN", "OTHER", "EXCEPT", "LOCAL", "INSTANCE", "Nat", "Int", "Seq", "Len", "Cardinality", "IsFiniteSet", "FiniteSets", "PB4A", "MODULE", "WF_", "RECURSIVE", "PROVE", "THEOREM"})
====
