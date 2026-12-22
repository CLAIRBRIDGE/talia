---- MODULE Round8G5Expanded ----
EXTENDS Sequences
VARIABLE x
Id(n) == TRUE
F(P(_)) == SelectSeq(<<1>>, (* @talia: Bool *) (LAMBDA n : TRUE))
Init == x = 0
Next == UNCHANGED x
Inv == F(Id) = <<1>>
====
