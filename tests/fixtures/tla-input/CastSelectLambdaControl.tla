---- MODULE CastSelectLambdaControl ----
EXTENDS Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == SelectSeq(<<1>>, LAMBDA n : TRUE) = <<1>>
====
