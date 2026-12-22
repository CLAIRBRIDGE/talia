------------------------------ MODULE LocalLib ------------------------------
(* LOCAL INSTANCE and a LOCAL definition: visible only inside this module.    *)
LOCAL INSTANCE Naturals
LOCAL INSTANCE LocalHelp
LOCAL Double(x) == 2 * x
RECURSIVE Down(_)
LOCAL Down(n) == IF n = 0 THEN 0 ELSE Down(n - 1)
Quad(x) == Double(Twice(x)) + Down(3)
Least(a, b) == Min(a, b)
=============================================================================
