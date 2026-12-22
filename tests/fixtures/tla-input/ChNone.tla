---- MODULE ChNone ----
\* A CHOOSE over strings where no element meets
\* the condition: TLC stops with an error, and so does the import (pick).
VARIABLE s
Init == s = CHOOSE w \in {"a", "b"} : w = "c"
Next == UNCHANGED s
Any == TRUE
====
