---- MODULE CastEmptyOrder ----
VARIABLE s
Init == s = {}
Next == UNCHANGED s
P(t) == (* @talia: Set(Int) *) t = {}
Q(q) == (* @talia: Int *) q = 0
InvA == P(s)
InvB == \A v \in s : Q(v)
====
