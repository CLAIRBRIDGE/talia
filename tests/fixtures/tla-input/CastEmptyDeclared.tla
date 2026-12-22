---- MODULE CastEmptyDeclared ----
\* @talia: Set(Int)
VARIABLE s
Init == s = {}
Next == UNCHANGED s
Inv == (* @talia: Set(Int) *) s = {}
====
