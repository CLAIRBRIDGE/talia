---- MODULE Round10NamedE ----
VARIABLE x
A == UNCHANGED x
N == INSTANCE Round10WithL WITH p <- ENABLED A
Good == N!Good
====
