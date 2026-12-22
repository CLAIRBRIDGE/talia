---- MODULE CastEmptyInput ----
VARIABLE s
Init == s = {}
Next == UNCHANGED s
Inv == (* @talia: Set(Int) *) s = {}
====
