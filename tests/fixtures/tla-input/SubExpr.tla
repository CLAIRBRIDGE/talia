-------------------------------- MODULE SubExpr --------------------------------
(* Subexpression references: Inv!k is the k-th item of the bulleted list that *)
(* is the body of Inv; Thm!: is the statement of a named THEOREM or ASSUME.   *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
Inv == /\ x \in 0..3
       /\ \/ x # 5
          \/ x = 7
       /\ x < 3
Inv1 == Inv!1
Inv2 == Inv!2
Inv3 == Inv!3
THEOREM Bounded == \A n \in 0..3 : n < 4
ASSUME Bounded!:
ASSUME Two == 1 + 1 = 2
ASSUME Two!:
================================================================================
