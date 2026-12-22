----------------------------- MODULE RefuseLetFn -----------------------------
\* The body of a LET function definition g[s \in S] == e
\* (not recursive) that can stop, read by a check that starts inside the LET.
\* Before, the stop walk did not read the body; each form imported and gave
\* another verdict than TLC 1.7.4 (judged): TLC visits "a" first and decides
\* there, native computes the whole map g (also g["b"]) and stops. One cfg per
\* form; each is refused at its check. ArgPlain imports with the body of Twice
\* in place and agrees with TLC; AllSafe (a body that cannot stop) imports.
EXTENDS Naturals
VARIABLES n, m
RECURSIVE Sum(_, _)
\* @talia: decreases k
Sum(k, v) == IF k = 0 THEN 0 ELSE v + Sum(k - 1, v)
Twice(v) == IF n > 10 THEN v + v ELSE 0
Init == n = 0 /\ m = 0
Step == n' = (n + 1) % 3 /\ m' = m
AllCase == LET g[s \in {"b", "a"}] == CASE s = "a" -> 10 IN \A t \in {"b", "a"} : g[t] > 10
AllDiv == LET g[s \in {"b", "a"}] == 10 \div (IF s = "a" THEN 1 ELSE 0) IN \A t \in {"b", "a"} : g[t] > 10
AllChoose == LET g[s \in {"b", "a"}] == CHOOSE v \in {10} : s = "a" IN \A t \in {"b", "a"} : g[t] > 10
AllApply == LET g[s \in {"b", "a"}] == [u \in {"a"} |-> 10][s] IN \A t \in {"b", "a"} : g[t] > 10
ExCase == LET g[s \in {"b", "a"}] == CASE s = "a" -> 10 IN \E t \in {"b", "a"} : g[t] = 10
ChooseCase == LET g[k \in 1..2] == CASE k = 1 -> 10 IN (CHOOSE t \in 1..2 : g[t] = 10) = 1
ChooseDiv == LET g[k \in 1..2] == 10 \div (2 - k) IN (CHOOSE t \in 1..2 : g[t] = 10) = 1
ArgRec == LET g[s \in {"b", "a"}] == 10 \div (IF s = "b" THEN 1 ELSE 0) IN Sum(0, g["a"]) >= 0
ArgPlain == LET g[s \in {"b", "a"}] == 10 \div (IF s = "b" THEN 1 ELSE 0) IN Twice(g["a"]) >= 0
AllSafe == LET g[s \in {"b", "a"}] == IF s = "a" THEN 10 ELSE 11 IN \A t \in {"b", "a"} : g[t] > 10
NextWrite == LET g[s \in {"b", "a"}] == 10 \div (IF s = "b" THEN 1 ELSE 0) IN n' = g["a"] /\ n > 5 /\ m' = m
NextGuard == LET g[s \in {"b", "a"}] == 10 \div (IF s = "b" THEN 1 ELSE 0) IN (n < 5 \/ g["a"] > 0) /\ n' = (n + 1) % 3 /\ m' = m
InitWrite == LET g[s \in {"b", "a"}] == 10 \div (IF s = "b" THEN 1 ELSE 0) IN n = g["a"] /\ m = 0 /\ m > 5
Inv == n >= 0
================================================================================
