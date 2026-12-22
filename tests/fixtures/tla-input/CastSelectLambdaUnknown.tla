---- MODULE CastSelectLambdaUnknown ----
EXTENDS Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == SelectSeq(<<1>>, (* @talia: Missing *) (LAMBDA n : TRUE)) = <<1>>
====
