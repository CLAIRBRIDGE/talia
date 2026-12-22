---- MODULE SumTyped ----
\* TLC's typed model values (a_1): TLC stops when it compares one with a value of
\* another kind. Proc is the substitution Proc <- MCProc (SumTyped.cfg) or the
\* cfg set {a_1, a_2} (SumTypedSet.cfg); s # {} compares a member with a set.
CONSTANTS Proc, a_1, a_2
MCProc == {a_1, a_2}
\* @talia type Temp = One(Proc) | Many(Set(Proc)) by kind
\* @talia: Temp
VARIABLE s
Init == s \in Proc
Next == UNCHANGED s
Inv == s # {}
====
