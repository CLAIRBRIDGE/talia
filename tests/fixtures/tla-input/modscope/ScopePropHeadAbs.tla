---- MODULE ScopePropHeadAbs ----
EXTENDS Naturals, Sequences
VARIABLES a, b
HeadRead == a' = 1 /\ b' = Head(Tail(<<a'>>))
P == WF_<<a, b>>(HeadRead)
====
