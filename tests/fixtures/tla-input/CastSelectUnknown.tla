---- MODULE CastSelectUnknown ----
EXTENDS Sequences
VARIABLE x
P(v) == TRUE
Init == x = 0
Next == x' = x
Inv == SelectSeq(<<1>>, (* @talia: Missing *) P) = <<1>>
====
