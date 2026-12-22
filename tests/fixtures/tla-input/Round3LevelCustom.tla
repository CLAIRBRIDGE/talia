---- MODULE Round3LevelCustom ----
VARIABLE x
M == INSTANCE Round3LevelCustomLib WITH C <- x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
