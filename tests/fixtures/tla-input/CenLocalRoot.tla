---- MODULE CenLocalRoot ----
\* Census (LOCAL INSTANCE and LOCAL D in the root), INST5: LOCAL INSTANCE and a LOCAL definition in the root.
EXTENDS Naturals
VARIABLE x
LOCAL INSTANCE LocalHelp
LOCAL Lim == 3
Init == x = 0
Next == x' = (x + 1) % Lim
Inv == Twice(x) <= 4
====
