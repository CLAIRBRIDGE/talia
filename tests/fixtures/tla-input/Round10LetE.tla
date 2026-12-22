---- MODULE Round10LetE ----
VARIABLE x
A == UNCHANGED x
Good == LET N == INSTANCE Round10WithL WITH p <- ENABLED A IN N!Good
====
