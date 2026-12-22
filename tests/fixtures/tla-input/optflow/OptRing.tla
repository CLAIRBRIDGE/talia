---- MODULE OptRing ----
(* Instanced by OptRingRoot with Values <- Int; NULL is substituted by the *)
(* NULL of the root, the same model value. *)
EXTENDS Naturals
CONSTANTS Values, NULL
VARIABLE slots
TypeOk == slots \in UNION {[0 .. 1 -> Values \union {NULL}]}
Write(i, v) == slots' = [slots EXCEPT ![i] = v]
====
