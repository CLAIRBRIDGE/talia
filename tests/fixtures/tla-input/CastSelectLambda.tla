---- MODULE CastSelectLambda ----
EXTENDS Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == SelectSeq(<<1>>, (* @talia: Bool *) (LAMBDA n : TRUE)) = <<1>>
====
