----------------------------- MODULE LaterModsClash -----------------------------
(* A later module of the file and a file of the folder with the same name:   *)
(* the file of the folder wins, on TLC 1.7.4, on the pinned 1.8 build of TLC *)
(* and in the import (Limit = 5, so Inv holds).                              *)
EXTENDS Naturals, LaterModsClashLim
VARIABLE n
Init == n = 0
Next == n < 1 /\ n' = n + 1
Inv == Limit = 5
================================================================================
---------------------------- MODULE LaterModsClashLim ---------------------------
Limit == 3
================================================================================
