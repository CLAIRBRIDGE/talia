---- MODULE Folds ----
\* The shipped Folds module with one changed definition: the base comes twice.
MapThenFoldSet(op(_,_), base, f(_), choose(_), S) ==
  LET iter[s \in SUBSET S] ==
        IF s = {} THEN op(base, base) ELSE LET x == choose(s) IN op(f(x), iter[s \ {x}])
  IN  iter[S]
====
