---- MODULE RecursiveRoundsBad ----
RECURSIVE F(_)
LOCAL F(p) == IF TRUE THEN p' ELSE F(p)
====
