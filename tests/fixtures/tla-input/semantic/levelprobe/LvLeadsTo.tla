---- MODULE LvLeadsTo ----
VARIABLE x
P == (x = 0) ~> (x = 1)
Q == [](x = 0) ~> <>(x = 1)
====
