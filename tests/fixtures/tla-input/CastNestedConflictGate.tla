---- MODULE CastNestedConflictGate ----
VARIABLE x
Init == x = 0
Next == x' = x
Inv == (* @talia: Bool *) ((* @talia: Int *) 1) = 1
====
