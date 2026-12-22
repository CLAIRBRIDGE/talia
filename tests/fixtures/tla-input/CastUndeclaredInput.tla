---- MODULE CastUndeclaredInput ----
CONSTANT NoVal
\* @talia none NoVal
VARIABLE x
One == 1
Init == x = FALSE
Next == x' = ~x
Inv == ~((* @talia: Option(Int) *) One = NoVal)
====
