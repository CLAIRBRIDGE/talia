---- MODULE PB4D ----
\* Probe PB4D (cfg per job): which cfg words does TLC intern at cfg time?
\* cfg: N = 3 (integer), K <- KV, M = M (model value), S = {s1, s2} (model
\* values), T = "tq" (string), CONSTRAINT Cons, VIEW Vw, SYMMETRY Sym.
\* The forcing definition lists aa, zz before the root defines KV, Cons, Vw, Sym.
\* Written prediction: cfg time: M, s1, s2, tq (values) only; "3" is not
\* interned at cfg time (an integer value) and no root token writes 3, so "3"
\* ranks among the strings; KV, Cons, Vw, Sym, N, K, S, T, Init, Next rank at the
\* root (not at cfg time). Printed: M, s1, s2, tq, aa, zz, then N, K, S, T, KV,
\* Init, Next, Cons, Vw, Sym in root text order, then "3".
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [zz |-> TRUE]>>
CONSTANTS N, K, M, S, T
VARIABLES v
KV == 1
Init == v = 0
Next == v' = v
Cons == TRUE
Vw == v
Sym == Permutations(S)
ASSUME PrintT({"3", "Sym", "Vw", "Cons", "Next", "Init", "KV", "T", "S", "M", "K", "N", "zz", "aa", "tq", "s2", "s1", "M"})
====
