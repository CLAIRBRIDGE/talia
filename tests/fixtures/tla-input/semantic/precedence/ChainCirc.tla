---- MODULE ChainCirc ----
EXTENDS Sequences, TLC

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Use == <<1>> \o <<2>> \circ <<3>>
ASSUME PrintT(<<"value", Use>>)
====
