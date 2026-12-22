---- MODULE SumTypedOdd ----
\* TLC's test of a typed model value is a name of 3 or more characters whose second
\* character is _, with any first character: __a and 1_b. Proc is the substitution Proc <- MCProc (SumTypedOdd.cfg) or the
\* cfg set {__a, 1_b} (SumTypedOddSet.cfg); s # {} compares a member with a set.
CONSTANTS Proc, __a, 1_b
MCProc == {__a, 1_b}
\* @talia type Temp = One(Proc) | Many(Set(Proc)) by kind
\* @talia: Temp
VARIABLE s
Init == s \in Proc
Next == UNCHANGED s
Inv == s # {}
====
