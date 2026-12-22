---- MODULE SumLazyWrite ----
\* The left side of \ where TLC never uses the set: TLC
\* keeps s \ {p1} as an object and evaluates it only when a use needs it. With s
\* Unset, a successor that a CONSTRAINT or an ACTION_CONSTRAINT drops, a VIEW that
\* does not read x, a set of one such element compared by its size, and a record
\* field that no one reads: TLC does not stop.
EXTENDS Naturals
CONSTANTS Proc, defaultInitValue, p1, p2
MCProc == {p1, p2}
\* @talia type Temp = Unset as defaultInitValue | Many(Set(Proc)) by kind
\* @talia: Temp
VARIABLE s
\* @talia: Set(Proc)
VARIABLE x
VARIABLE c
Init == s = defaultInitValue /\ x = {} /\ c = 0
Next == c' = c + 1 /\ x' = s \ {p1} /\ UNCHANGED s
Same == UNCHANGED <<s, x, c>>
Bound == c < 1
Step == c' < 1
View == c
Inv == c < 5
InvSet == {s \ {p1}} # {}
InvRec == [a |-> s \ {p1}, b |-> 1].b = 1
====
