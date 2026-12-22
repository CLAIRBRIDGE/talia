---- MODULE BoxLater ----
(* <>[][A]_v: TLC 1.7.4 reads A first (Liveness.astToLive has no case    *)
(* for [A]_e, so Tool.eval OPCODE_sa reads A, then e), measured in s24:   *)
(* Later stops on 1 \div 0 although every step leaves x unchanged.       *)
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = FALSE
Next == y' = ~y /\ UNCHANGED x
Later == <>[][x' = 1 \/ x' = 1 \div x]_x
LaterY == <>[][x' = 1]_y
====
