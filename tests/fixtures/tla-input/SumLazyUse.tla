---- MODULE SumLazyUse ----
\* Where TLC uses a set S \ T, with s and t Unset:
\* t # (s \ {p1}) answers TRUE from t alone (a model value on the left); D is
\* written by a disabled action and used in {D} # {}; ENABLED of an action that
\* writes D. The import refuses a checked read on the left of \ in every case.
CONSTANTS Proc, defaultInitValue, p1, p2
MCProc == {p1, p2}
\* @talia type Temp = Unset as defaultInitValue | Many(Set(Proc)) by kind
\* @talia: Temp
VARIABLE s
\* @talia: Temp
VARIABLE t
\* @talia: Set(Proc)
VARIABLE x
Init == s = defaultInitValue /\ t = defaultInitValue /\ x = {}
D == s \ {p1}
Write == /\ x # {}
         /\ x' = D
         /\ UNCHANGED <<s, t>>
Next == Write \/ UNCHANGED <<s, t, x>>
InvEq == t # (s \ {p1})
InvShared == {D} # {}
InvEnabled == ~ENABLED (x' = D /\ UNCHANGED <<s, t>> /\ FALSE)
====
