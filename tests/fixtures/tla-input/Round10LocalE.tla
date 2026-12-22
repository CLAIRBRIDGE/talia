---- MODULE Round10LocalE ----
EXTENDS Round10LocalBase
VARIABLE y
A == UNCHANGED <<x, y>>
LOCAL INSTANCE Round10WithL WITH p <- ENABLED A
Pub == Good
====
