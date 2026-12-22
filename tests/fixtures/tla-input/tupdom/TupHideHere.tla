------------------------------ MODULE TupHideHere ------------------------------
(* A parameter, a function binder and a LET parameter named T, in the module *)
(* that defines the tuple T after them.                                      *)
EXTENDS Naturals
VARIABLE x
Small(T) == \A i \in DOMAIN T : i < 3
f[T \in {<<5, 6, 7>>}] == \A i \in DOMAIN T : i < 3
Init == x = 0
Next == x' = x
InvParam == Small(<<5, 6, 7>>)
InvFn == f[<<5, 6, 7>>]
InvLet == LET g(T) == \A i \in DOMAIN T : i < 3 IN g(<<5, 6, 7>>)
T == <<1, 2>>
InvRoot == \A i \in DOMAIN T : i < 3
=============================================================================
