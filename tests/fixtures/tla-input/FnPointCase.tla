---- MODULE FnPointCase ----
\* The points of a function.
\* The body stops at x = 0 (kind Case: a CASE with no true arm; Div: a division by zero);
\* Ok is the control, whose body cannot stop. TLC 1.7.4 computes a point only where the spec
\* applies the function and every point where it reads the function as a whole value.
EXTENDS Naturals, TLC
VARIABLES n, v
F == [x \in 0..2 |-> CASE x > 0 -> 10 * x]
F3 == [x \in 0..3 |-> CASE x > 0 -> 10 * x]
H == [x \in 0..2 |-> 10 * x]
H2 == [x \in 1..2 |-> 10 * x]
Get(g, k) == g[k]
Ign(g, k) == k
Fd[x \in 0..2] == CASE x > 0 -> 10 * x
FF == [y \in 1..2 |-> [x \in 0..2 |-> CASE x > 0 -> 10 * x]]
F2 == [x \in 0..2, y \in 0..1 |-> CASE x > 0 -> 10 * x + y]
FT == [<<x, y>> \in (0..2) \X (0..1) |-> CASE x > 0 -> 10 * x + y]
Num(x) == IF x = "b" THEN 1 ELSE IF x = "c" THEN 2 ELSE 0
FS == [x \in {"a", "b", "c"} |-> CASE Num(x) > 0 -> 10 * Num(x)]
FB == [x \in 0..200 |-> CASE x > 0 -> 10 * x]
FL == [x \in 0..2 |-> CASE (2 - x) > 0 -> 10 * (2 - x)]
Init == n = 1 /\ v = H
Next == n' = 3 - n /\ v' = v
InitStoreFirst == v = F /\ n = 1
InitStoreLater == n = 1 /\ v = F
NextStoreFirst == v' = F /\ n' = 3 - n
NextStoreLater == n' = 3 - n /\ v' = IF n = 2 THEN F ELSE v
NextStore == n' = 3 - n /\ v' = [x \in 0..2 |-> CASE x > 0 -> 10 * x]
NextGuarded == (n' = 3 - n /\ v' = v) \/ (n > 5 /\ n' = n /\ v' = F)
InitDown == n = 3 /\ v = H
InitTwo == n = 2 /\ v = H
NextDown == n' = (IF n > 0 THEN n - 1 ELSE 0) /\ v' = v
TypeOK == n \in 0..3
ApplyGood == F[n] >= 10
OutKey == F[n + 2] >= 10
OutKeyState == LET f == [x \in 0..2 |-> CASE x > 0 -> 10 * x + 0 * n] IN f[n + 2] >= 10
OpApply == Get(F, n) >= 10
ExceptGood == [F EXCEPT ![1] = 5][n] >= 5
MakeFcn == (7 :> F)[7][n] >= 10
LetPlain == LET f == [x \in 0..2 |-> CASE x > 0 -> 10 * x] IN f[n] >= 10
LetAll == LET f == [x \in 0..2 |-> CASE x > 0 -> 10 * x] IN \A t \in 1..n : f[t] >= 10
LetEx == LET f == [x \in 0..2 |-> CASE x > 0 -> 10 * x] IN \E t \in 1..n : f[t] >= 10
LetFilter == LET f == [x \in 0..2 |-> CASE x > 0 -> 10 * x] IN {t \in 1..n : f[t] >= 10} = 1..n
LetMap == LET f == [x \in 0..2 |-> CASE x > 0 -> 10 * x] IN {f[t] : t \in 1..n} \subseteq {10, 20}
LetFnDef == LET f[x \in 0..2] == CASE x > 0 -> 10 * x IN f[n] >= 10
FnDef == Fd[n] >= 10
FnOfFn == FF[1][n] >= 10
IfApply == (IF n > 0 THEN F ELSE H)[n] >= 10
LetAlias == LET g == F IN g[n] >= 10
EqGuarded == F[n] >= 10 /\ (n > 5 => F = H)
View == <<n, F[n]>>
ViewWhole == <<n, F>>
Con == F[n] >= 10
ACon == F[n'] >= 10
Prop == [](F[n] >= 10)
Args2 == F2[n, 1] >= 10
TupleKey == FT[<<n, 1>>] >= 10
TupleTwo == FT[n, 1] >= 10
StrDom == FS[IF n = 1 THEN "b" ELSE "c"] >= 10
BigDom == FB[n] >= 10
LatePoint == FL[n - 1] >= 10
LaterState == F3[n] >= 10 /\ n # 1
OnlyOne == F[n] >= 10 /\ n = 1
MixInvFirst == F = H /\ F[n] >= 10
MixInvAfter == F[n] > 10 /\ F = H
Domain == n \in DOMAIN F
ExceptBad == [F EXCEPT ![0] = 5][n] >= 5
EqDiff == n \in 1..2 /\ (F = H2) \in BOOLEAN
StoreRead == v[n] >= 10
Combine == (F @@ (7 :> 70))[n] >= 10
OpIgnore == Ign(F, n) >= 1
TwoInvA == F[n] >= 10 /\ n = 2
TwoInvB == F = H
G0 == [y \in 0..2 |-> CASE y > 0 -> 10 * y]
FG == [x \in 1..2 |-> G0[x] + G0[3 - x]]
TwoLevel == FG[n] >= 30 /\ FG[3 - n] >= 30 /\ FG[1] + FG[2] >= 60
====
