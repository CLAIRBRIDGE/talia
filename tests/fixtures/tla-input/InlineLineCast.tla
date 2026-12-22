---- MODULE InlineLineCast ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == x =
       \* @talia: Bool
       FALSE
====
