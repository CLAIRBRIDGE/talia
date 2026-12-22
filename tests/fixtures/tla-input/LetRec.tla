---------------------------- MODULE LetRec ----------------------------
\* RECURSIVE inside LET.
EXTENDS Naturals
VARIABLE x
Bits(n) == LET RECURSIVE B(_, _)
               B(m, acc) == IF m = 0 THEN acc ELSE B(m \div 2, acc + (m % 2))
           IN B(n, 0)
Pad(n, k) == LET base == k + 1
                 RECURSIVE P(_)
                 P(i) == IF i = 0 THEN base ELSE P(i - 1) + n
             IN P(n)
Mut(n) == LET RECURSIVE A(_), B(_)
              A(i) == IF i = 0 THEN 0 ELSE B(i - 1)
              B(i) == IF i = 0 THEN 1 ELSE A(i - 1)
          IN A(n)
Init == x = 0
Next == x' = (x + 1) % 6
Inv == Bits(x) <= 2 /\ Pad(x, 1) = 2 + x * x
InvMut == Mut(x) \in {0, 1}
========================================================================
